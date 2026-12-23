/-
Free involutions of identity functors give free superspaces.
-/
import Canon.CobordismLurie.Equivariant
import Canon.HigherFusion.FusionTwo.Classification.Superspace

/-!
# Free superspaces

## Main results

* `FurtherProofs.MultifusionClassification.isLevelwiseFree_superspace`: an involution that changes
  every morphism makes the nerve a free superspace.
-/

universe v w

open CategoryTheory HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {Q : Type w} [Category.{v} Q] {τ : IdInvolution Q}

/-- The powers of a free involution are different. -/
theorem comp_pow_injective (hτ : ∀ ⦃x y : Q⦄ (f : x ⟶ y), f ≫ τ.app y ≠ f) {x y : Q} (f : x ⟶ y) :
    Function.Injective fun z : Parity.{max w v} => f ≫ τ.pow z y := by
  have h2 (z z' : Parity.{max w v}) (hz : z ≠ 1) (hz' : z' ≠ 1) : z = z' := by
    obtain ⟨z⟩ := z
    obtain ⟨z'⟩ := z'
    have : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a = b := by
      unfold Multiplicative
      decide
    exact congrArg ULift.up (this z z' (fun h => hz (congrArg ULift.up h))
      fun h => hz' (congrArg ULift.up h))
  intro z z' h
  simp only [IdInvolution.pow] at h
  split_ifs at h with hz hz' hz'
  · rw [hz, hz']
  · exact absurd (h.symm.trans (Category.comp_id f)) (hτ f)
  · exact absurd (h.trans (Category.comp_id f)) (hτ f)
  · exact h2 z z' hz hz'

/-- A free involution gives a free superspace. -/
theorem isLevelwiseFree_superspace (hτ : ∀ ⦃x y : Q⦄ (f : x ⟶ y), f ≫ τ.app y ≠ f) :
    CobordismLurie.IsLevelwiseFree BZTwo.{max w v}.X τ.superspace.X := by
  intro c x z z' h
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact comp_pow_injective hτ ((x : ComposableArrows Q _).map f)
    ((Functor.congr_hom h f).trans ((Category.id_comp _).trans (Category.comp_id _)))

end FurtherProofs.MultifusionClassification
