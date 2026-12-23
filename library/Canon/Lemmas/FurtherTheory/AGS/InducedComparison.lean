import Canon.Lemmas.DefectTQFT.AGS.InducedAssignment
import Canon.Lemmas.FurtherTheory.AGS.CurveMonodromy

/-!
# Induced endomorphisms in both normalisations

An automorphism that fixes the element around the cilium keeps the weight of the ends, so carrying
the monodromies of the elements to those of their images is the same in the normalised matrices
and in those of the coend.

## Main results

* `FurtherTheory.AGS.isMonodromyEndomorphism_iff`: the two notions of an induced endomorphism agree.
-/

universe v u

open CategoryTheory MonoidalCategory
open DefectTQFT.AGS (endWeight)

namespace FurtherTheory.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]
  {F : BraidedCategory.CoendAlgebra C}

/-- **Induced endomorphisms in both normalisations.**  For an automorphism that fixes the element
around the cilium they are the same. -/
theorem isMonodromyEndomorphism_iff {g : ℕ} (θ : 𝟭 C ≅ 𝟭 C)
    (ρ : MulAut (FreeGroup (Fin (2 * g))))
    (hρ : ρ (DefectTQFT.AGS.boundaryWord g) = DefectTQFT.AGS.boundaryWord g)
    (φ : GluingPattern.algebra (DefectTQFT.AGS.standardPattern g) F ⟶
      GluingPattern.algebra (DefectTQFT.AGS.standardPattern g) F) :
    IsMonodromyEndomorphism θ (DefectTQFT.AGS.standardPattern g) F ρ.toMonoidHom φ ↔
      TensorCat.IsRibbon θ ∧ (∃ κ : 𝟭 C ≅ 𝟭 C, κ ≪≫ κ = θ.symm) ∧
        DefectTQFT.AGS.IsInducedEndomorphism θ (DefectTQFT.AGS.standardPattern g) F
          ρ.toMonoidHom φ := by
  constructor
  · rintro ⟨κ, hκ, M, hM, hρM⟩
    have hr : TensorCat.IsRibbon θ := by
      have := (hM 1).1
      rwa [hκ, Iso.symm_symm_eq] at this
    let N := fun w => _root_.AGS.Monodromy.scale κ
      (endWeight (DefectTQFT.AGS.standardPattern g) w) (M w)
    refine ⟨hr, ⟨κ, hκ⟩, N, fun w => isCurveMonodromy_scale hκ (hM w), fun w V => ?_⟩
    rw [show N w V ≫ φ.hom = _ from scale_comp κ _ (M w) φ.hom V]
    show _ = _root_.AGS.Monodromy.scale κ (endWeight _ (ρ w)) (M (ρ w)) V
    rw [endWeight_map ρ hρ w]
    exact congrFun (congrArg (_root_.AGS.Monodromy.scale κ _) (funext (hρM w))) V
  · rintro ⟨hr, ⟨κ, hκ⟩, N, hN, hρN⟩
    let M := fun w => _root_.AGS.Monodromy.scale κ
      (-endWeight (DefectTQFT.AGS.standardPattern g) w) (N w)
    have hM : ∀ w, IsPathMonodromy κ (DefectTQFT.AGS.standardPattern g) F w (M w) := fun w => by
      obtain ⟨x, hx, h⟩ := hN w
      refine (isPathMonodromy_iff κ w _).2 ⟨by rwa [hκ, Iso.symm_symm_eq], x, hx, ?_⟩
      show _root_.AGS.Monodromy.scale κ _ (N w) = _
      rw [show N w = _ from funext h, ← scale_circle hκ, _root_.AGS.Monodromy.scale_scale,
        neg_add_cancel_left]
    refine ⟨κ, hκ, M, hM, fun w V => ?_⟩
    rw [show M w V ≫ φ.hom = _ from scale_comp κ _ (N w) φ.hom V]
    show _ = _root_.AGS.Monodromy.scale κ (-endWeight _ (ρ w)) (N (ρ w)) V
    rw [endWeight_map ρ hρ w]
    exact congrFun (congrArg (_root_.AGS.Monodromy.scale κ _) (funext (hρN w))) V

end FurtherTheory.AGS
