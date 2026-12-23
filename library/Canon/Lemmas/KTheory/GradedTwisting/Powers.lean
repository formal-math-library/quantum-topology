/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistingPower.Power
import Canon.Lemmas.KTheory.FHT.PointSplitting
import Canon.Lemmas.KTheory.GradedTwisting.Basic
import Canon.Lemmas.KTheory.GradedTwisting.Inner
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.ProductSpinors

/-!
# Graded twistings of the powers of a simply connected group

A compact group `G` acts on itself by conjugation.  If `G` is simply connected, then so are its
powers, on which graded twistings are therefore ungraded up to a shift of the degree.

## Main results

* `KTheory.GradedTwisting.exists_degree_eq_and_isMoritaEquivalent`: graded twistings of the powers.
-/

noncomputable section

open Set Filter Topology

namespace KTheory

namespace CompactOperatorBundle.Grading

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}

/-- A bundle of algebras with a grading by conjugation with involutions is Morita equivalent to the
bundle without a grading. -/
theorem isMoritaEquivalent_even {α : τ.Grading} {ε : P → unitary (H →L[ℂ] H)}
    (hε : IsStrongOn ε univ) (h₁ : ∀ p, τ.act p (ε p) = α.map p) (h₂ : ∀ p, ε p * ε p = 1)
    (h₃ : ∀ p u, ε (τ.act p u) = star u * ε p * u) (h₄ : ∀ (g : G) p, ε (g • p) = ε p) :
    α.IsMoritaEquivalent (even τ) := by
  have h₂ p : (ε p : H →L[ℂ] H) * ε p = 1 := congrArg Subtype.val (h₂ p)
  obtain ⟨γ, hγ⟩ := exists_mul_sections hε h₃
  refine ⟨γ, fun m => ?_, fun a m b => ?_, fun g m => ?_⟩ <;>
    refine Subtype.ext (funext fun p => ?_)
  · rw [hγ, hγ, ← mul_assoc, h₂, one_mul]
  · have hs : star (ε p : H →L[ℂ] H) = ε p := by
      rw [← mul_one (star (ε p : H →L[ℂ] H)), ← h₂, ← mul_assoc,
        Unitary.star_mul_self_of_mem (ε p).2, one_mul]
    rw [hγ]
    change (ε p : H →L[ℂ] H) * (a.1 p * m.1 p * b.1 p) = a.1 (α.map p) * (γ m).1 p * b.1 p
    rw [hγ, ← h₁, a.2.2.2.1, hs, mul_assoc (_ * _) (ε p : H →L[ℂ] H),
      ← mul_assoc (ε p : H →L[ℂ] H) (ε p : H →L[ℂ] H), h₂, one_mul]
    simp only [mul_assoc]
  · rw [hγ]
    change _ = (γ m).1 (g⁻¹ • p)
    rw [hγ, h₄]
    rfl

end CompactOperatorBundle.Grading

open ConjugationTwisting QuantisationTheory.SurfaceCorrespondence in
/-- **Graded twistings of the powers of a simply connected compact group are ungraded.**  Let `G` be
a simply connected compact group of matrices, and let `t` be a graded twisting of `G^k`, on which
`G^k` acts by conjugation.  Then its degree is constant, and the bundle of graded algebras is Morita
equivalent to the same bundle without a grading. -/
theorem GradedTwisting.exists_degree_eq_and_isMoritaEquivalent {n : Type} [Fintype n]
    [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G]
    [SimplyConnectedSpace G] {k : ℕ} (t : GradedTwisting (Fin k → G) (Fin k → Conjugation G)) :
    (∃ d, ∀ x, t.degree x = d) ∧ t.grading.IsMoritaEquivalent (.even t.bundle) := by
  have : LocallyPathConnectedSpace (Conjugation G) := locallyPathConnectedSpace_group (G := G)
  have : SimplyConnectedSpace (Conjugation G) := inferInstanceAs (SimplyConnectedSpace G)
  have : SimplyConnectedSpace (Fin k → Conjugation G) := simplyConnectedSpace_pi
  obtain ⟨ε, h, h₁, h₂, h₃, h₄⟩ := t.grading.isBundleMap.exists_involution t.grading.map_map
  exact ⟨t.isLocallyConstant_degree.exists_eq_const.imp fun _ h x => congrFun h x,
    CompactOperatorBundle.Grading.isMoritaEquivalent_even h h₁ h₂ h₃ h₄⟩

end KTheory
