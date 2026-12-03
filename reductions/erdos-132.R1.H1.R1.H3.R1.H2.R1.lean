import OMAReductions.R_erdos_132_R1_H1_R1_H3_R1

-- Reduction erdos-132.R1.H1.R1.H3.R1.H2.R1 of step erdos-132.R1.H1.R1.H3.R1.H2
-- Credit: @angelonger

/-!
This splits the even-polygon Fishburn step into its geometric classification
(Fishburn 1995, Theorem 2) and the two counting conclusions that the step draws
from it. H1 is the classification alone; H2 and H3 are the two conjuncts of the
step, each stated with the classification as an explicit hypothesis.
-/

namespace OMA.R_erdos_132_R1_H1_R1_H3_R1_H2_R1

open OMA.S_erdos_132 (rareDistances)

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def D (C : Finset Plane) : Finset ℝ :=
  C.offDiag.image (fun p => dist p.1 p.2)

/-- The hypothesis pattern of the step: strict convex position, even cardinality at least
eight, and exactly half as many distances as points. -/
private def Hyp (C : Finset Plane) : Prop :=
  (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Plane)) ∧
  Even C.card ∧ 8 ≤ C.card ∧ (D C).card = C.card / 2

/-- The vertices of a regular `n`-gon with centre `o`, radius `R > 0` and first angle `φ`. -/
private noncomputable def regSet (o : Plane) (R φ : ℝ) (n : ℕ) : Finset Plane :=
  (Finset.univ : Finset (Fin n)).image (fun (k : Fin n) =>
    o + R • WithLp.toLp 2 (fun i : Fin 2 =>
      if i = 0 then Real.cos (φ + 2 * Real.pi * ((k : ℕ) : ℝ) / n)
      else Real.sin (φ + 2 * Real.pi * ((k : ℕ) : ℝ) / n)))

/-- The vertices of a regular `n`-gon with the vertex `k0` deleted. -/
private noncomputable def regMinus (o : Plane) (R φ : ℝ) (n : ℕ) (k0 : Fin n) : Finset Plane :=
  ((Finset.univ : Finset (Fin n)).erase k0).image (fun (k : Fin n) =>
    o + R • WithLp.toLp 2 (fun i : Fin 2 =>
      if i = 0 then Real.cos (φ + 2 * Real.pi * ((k : ℕ) : ℝ) / n)
      else Real.sin (φ + 2 * Real.pi * ((k : ℕ) : ℝ) / n)))

/-- The set is similar to the regular `card`-gon or to the regular `card + 1`-gon with one
vertex removed. This is the conclusion of Fishburn's classification for the even case. -/
private def RegConfig (C : Finset Plane) : Prop :=
  ∃ (o : Plane) (R φ : ℝ), 0 < R ∧
    (C = regSet o R φ C.card ∨
     ∃ k0 : Fin (C.card + 1), C = regMinus o R φ (C.card + 1) k0)

/-- Fishburn 1995, Theorem 2, even case: a strictly convex set with an even number at
least eight of points and exactly half as many distinct distances is similar to a regular
polygon or to a regular polygon with one vertex removed. -/
def H1 : Prop :=
  ∀ C : Finset Plane, Hyp C → RegConfig C

/-- Under the classification, a point outside `C` whose distances to `C` are all distances
of `C` gives the enlarged set at least two rare distances. -/
def H2 : Prop :=
  ∀ C : Finset Plane, Hyp C → RegConfig C →
    ∀ x ∉ C, (∀ c ∈ C, dist x c ∈ D C) →
      2 ≤ (rareDistances (insert x C)).card

/-- Under the classification, every further point outside the enlarged set sees at least
two points of the enlarged set at distances not occurring in `C`. -/
def H3 : Prop :=
  ∀ C : Finset Plane, Hyp C → RegConfig C →
    ∀ x ∉ C, (∀ c ∈ C, dist x c ∈ D C) →
      ∀ y ∉ insert x C, 2 ≤ ((insert x C).filter (fun z => dist y z ∉ D C)).card

theorem main : H1 → H2 → H3 → OMA.R_erdos_132_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 C hconv heven h8 hcard x hx hxd
  exact ⟨h2 C ⟨hconv, heven, h8, hcard⟩ (h1 C ⟨hconv, heven, h8, hcard⟩) x hx hxd,
    fun y hy => h3 C ⟨hconv, heven, h8, hcard⟩ (h1 C ⟨hconv, heven, h8, hcard⟩) x hx hxd y hy⟩

end OMA.R_erdos_132_R1_H1_R1_H3_R1_H2_R1
