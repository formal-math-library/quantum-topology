import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.Filtered.LeftLifting

/-!
# Left fibrations over a reflective simplicial subset

If a homotopy deforms the base of a left fibration from the identity into a simplicial subset and
keeps that subset fixed, the restriction of the left fibration to the subset is weakly equivalent
to the whole: the lifted homotopy deforms the total space.

## Main results

* `SSet.leftFibrations.isWeakEquivalence_fst_of_reflection`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

/-- The restriction of a left fibration to a subset onto which its base deforms, keeping the subset
fixed, is weakly equivalent to it. -/
theorem leftFibrations.isWeakEquivalence_fst_of_reflection {P N M : SSet.{u}} {p : P ⟶ N}
    (hp : leftFibrations p) {i : M ⟶ N} {r : N ⟶ M} (hir : i ≫ r = 𝟙 M) (T : N ⊗ Δ[1] ⟶ N)
    (h₀ : ι₀ ≫ T = 𝟙 N) (h₁ : ι₁ ≫ T = r ≫ i) (hT : i ▷ Δ[1] ≫ T = fst _ _ ≫ i) :
    HigherCat.IsWeakEquivalence (pullback.fst p i) := by
  let z : pullback p i ⟶ P := pullback.fst p i
  have : Mono i := mono_of_mono_fac hir
  obtain ⟨Φ, hΦ, hΦz, hΦ₀⟩ := hp.exists_homotopy_lift z (p ▷ Δ[1] ≫ T) (fst _ _ ≫ z) (𝟙 P)
    (by rw [Category.assoc, pullback.condition, ← comp_whiskerRight_assoc, pullback.condition,
      comp_whiskerRight_assoc, hT, whiskerRight_fst_assoc])
    (by rw [Category.id_comp, ι₀_comp_assoc, h₀, Category.comp_id])
    (by rw [ι₀_fst_assoc, Category.comp_id])
  let back : P ⟶ pullback p i := pullback.lift (ι₁ ≫ Φ) (p ≫ r) (by
    rw [Category.assoc, hΦ, ι₁_comp_assoc, h₁, Category.assoc])
  have hz : z ≫ back = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ← ι₁_comp_assoc, hΦz, ι₁_fst_assoc,
        Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.condition, Category.assoc,
        hir, Category.comp_id, Category.id_comp]
  refine HigherCat.isWeakEquivalence_of_homotopyInverse z back (congrArg _ hz) ?_
  refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
    (RelativeMorphism.Homotopy.mk Φ ?_ ?_ (by ext n ⟨⟨x, hx⟩, _⟩; exact hx.elim))).symm
  · exact hΦ₀
  · exact (pullback.lift_fst _ _ _).symm

end SSet
