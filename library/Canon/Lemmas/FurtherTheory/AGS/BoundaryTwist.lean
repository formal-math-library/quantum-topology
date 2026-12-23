import Canon.Lemmas.DefectTQFT.AGS.ModuliRepresentation
import Canon.Lemmas.DefectTQFT.AGS.StandardFraming

/-!
# The twist about the cilium acts trivially on the moduli algebra

Conjugation by the element around the cilium is implemented by the inverse twist of the object on
which the loop algebra acts, and the twist is the identity on invariant vectors.

## Main results

* `DefectTQFT.implements_conj_boundaryWord`: the implementer.
* `DefectTQFT.coordinateAut_twist`: it is the identity in coordinates.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory TensorCat _root_.AGS

universe w v u v'

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} {W : C} {g : ℕ}
  {φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W}
  (hφ : IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) g φ)

/-- **The twist about the cilium** is implemented by the inverse twist of `W`. -/
theorem implements_conj_boundaryWord (hθ : IsTwist θ) (hg : 1 ≤ g) :
    Implements (handleLoopHom hφ) (strandTwist θ W)
      (AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W)
      (MulAut.conj (AGS.boundaryWord g)) (show Aut W from θ.app W)⁻¹ := by
  intro w
  have hN : AGS.framingExponent (GluingPattern.puncturedTorus.rep g)
      (MulAut.conj (AGS.boundaryWord g) w) =
      AGS.framingExponent (GluingPattern.puncturedTorus.rep g) w := by
    rw [← framingExponent_conj_boundaryWord hg, MulAut.conj_apply]
    congr 1
    group
  rw [hN, sub_self, zpow_zero, one_mul, MulAut.conj_apply, map_mul, map_mul, map_inv, map_inv,
    inv_inv, handleLoopHom_boundaryWord]
  set Φ := handleLoopHom hφ w
  set t := strandTwist θ W
  set B := monodromyAut W
  set L := operatorLift W (show Aut W from θ.app W)
  let T : OperatorGroup W := fun V => θ.app (V ⊗ W)
  have hT : Commute T Φ := funext fun V => Iso.ext (θ.hom.naturality (Φ V).hom)
  have hB : T = L * t * B := funext fun V => Iso.ext ((hθ V W).trans (by
    rw [MonoidalCategory.tensorHom_def]
    exact (Category.assoc _ _ _).symm))
  have htΦ : Commute t Φ := commute_strandTwist_loopHom θ _ w
  have htL : Commute L t := commute_operatorLift_strandTwist θ _
  -- the twists of the strand drop out, and the twist of the product is central
  calc L⁻¹ * Φ * L = (L * t)⁻¹ * Φ * (L * t) := by
        rw [htL.eq, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc Φ, ← htΦ.eq, mul_assoc t,
          mul_assoc L⁻¹, inv_mul_cancel_left]
    _ = B * Φ * B⁻¹ := by
        rw [show B = (L * t)⁻¹ * T by rw [hB, inv_mul_cancel_left], mul_assoc _ T, hT.eq]
        group
    _ = B * t ^ (2 * g) * Φ * (B * t ^ (2 * g))⁻¹ := by
        rw [mul_inv_rev, mul_assoc B (t ^ _), (htΦ.pow_left _).eq]
        group

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] {𝕍 : Type v'} [AddCommGroup 𝕍]
  [Module k 𝕍] (ψ : (𝟙_ C ⟶ W) ≃ₗ[k] 𝕍)

omit [RightRigidCategory C] in
/-- On invariant vectors the twist is the identity. -/
theorem coordinateAut_twist (hθ : IsTwist θ) : coordinateAut ψ (show Aut W from θ.app W) = 1 := by
  refine LinearEquiv.ext fun u => ?_
  obtain ⟨v, rfl⟩ := ψ.surjective u
  rw [coordinateAut_apply]
  refine congrArg ψ ((θ.hom.naturality v).trans ?_)
  rw [IsTwist.app_unit hθ]
  exact Category.id_comp v

end DefectTQFT
