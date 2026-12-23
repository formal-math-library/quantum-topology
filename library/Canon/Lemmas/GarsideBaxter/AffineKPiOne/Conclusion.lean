import Canon.Lemmas.GarsideBaxter.AffineKPiOne.Retract

/-!
# The `K(π, 1)` property from the interval complex and the dual presentation

For irreducible affine type, let the Artin group be the dual Artin group of the product `c` of an
ordering of the generators and let some graded image of `[1, c]` have a finitely null flag
complex. Then the interval lifts to the Artin group with a finitely null flag
complex, this retracts onto the parabolic complex, and the covering space of the orbit space is
compactly null.

* `GarsideBaxter.isCompactlyNull_tubeCover_of_interval`: the conclusion.
-/

open Module CoxeterMatrix
open GarsideBaxter.Polyhedron

namespace GarsideBaxter

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}

/-- **The covering space from a graded image of the interval and the dual presentation**: it is
compactly null. -/
theorem isCompactlyNull_tubeCover_of_interval (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
    (hM : M.IsIrreducibleAffine)
    (hdual : ∃ hS : ∀ i, M.toCoxeterSystem.simple i ∈
        reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l),
      ∃ e : M.BraidGroup ≃* DualArtinGroup M.toCoxeterSystem (M.toCoxeterSystem.wordProd l),
        ∀ i, e (M.braidGenerator i) = DualArtinGroup.of M.toCoxeterSystem
          (M.toCoxeterSystem.wordProd l)
          ⟨M.toCoxeterSystem.simple i, M.toCoxeterSystem.isReflection_simple i, hS i⟩)
    {G : Type*} [Group G] {φ : M.Group → G} {deg : G → ℤ}
    (hφ : IsGradedMap M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) φ deg)
    (hprod : ∀ a ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l),
      ∀ b ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l),
        ∀ c ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l),
          φ a * φ b = φ c → a * b = c)
    (hnull : IsFinitelyNull
      (flag (φ '' reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)))) :
    IsCompactlyNull (Set.univ : Set M.TubeCover) := by
  obtain ⟨hS, e, he⟩ := hdual
  obtain ⟨L, hL, hLnull⟩ := exists_isArtinLift hS e he hφ hprod hnull
  exact isCompactlyNull_tubeCover_of_parabolicComplex hl hmem
    (finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM) hL.graded hL.apply_simple
    ((Retraction.isFinitelyNull_parabolicComplex_iff hl hmem hM hL).2 hLnull)

end GarsideBaxter
