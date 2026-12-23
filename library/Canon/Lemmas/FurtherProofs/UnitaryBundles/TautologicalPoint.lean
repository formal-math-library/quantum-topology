/-
The tautological point of a twisted torsor.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Twist

/-!
# The tautological point of a twisted torsor

Functions on a group with values in a ring `M` have a value at the unit. So the torsor of the
functions on which operators `a γ` act as points `ρ γ` of the group has a point over `M`, and the
operators move it as the inverses of the points `ρ γ` do.

## Main definitions

* `UnitaryBundles.IsFramed.point`: the point.

## Main results

* `UnitaryBundles.IsFramed.act_point`: the operators move it as the group does.
-/

noncomputable section

open TensorProduct Coalgebra RightComodule HopfAlgebra WithConv

universe u

namespace UnitaryBundles

variable {k H B M T : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing M] [Algebra k M] [Algebra B M] [IsScalarTower k B M] [CommRing T] [Algebra k T]

/-- The value at `g` of functions on the group with values in a ring, at a point of the ring. -/
def valuePoint (s : M →ₐ[k] T) (g : WithConv (H →ₐ[k] T)) : M ⊗[k] H →ₐ[k] T :=
  Algebra.TensorProduct.lift s g.ofConv fun _ _ => .all _ _

/-- The action of the group on the values. -/
theorem act_valuePoint (s : M →ₐ[k] T) (g g' : WithConv (H →ₐ[k] T)) :
    (isAlgebraCoaction_cofree k H M).act (valuePoint s g) g' = valuePoint s (g * g') := by
  refine Algebra.TensorProduct.ext (AlgHom.ext fun m => ?_) (AlgHom.ext fun h => ?_)
  · change (isAlgebraCoaction_cofree k H M).act (valuePoint s g) g' (m ⊗ₜ 1) = _
    simp [IsAlgebraCoaction.act_apply, valuePoint]
  · change (isAlgebraCoaction_cofree k H M).act _ _ (1 ⊗ₜ h) = valuePoint _ _ (1 ⊗ₜ h)
    rw [IsAlgebraCoaction.act_apply, cofree_coact_one_tmul, valuePoint, valuePoint,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.convMul_apply]
    induction comul (R := k) h using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp

/-- The values of a translated function. -/
theorem valuePoint_translate (s : M →ₐ[k] T) (g : WithConv (H →ₐ[k] T)) (g₀ : H →ₐ[k] B)
    (x : M ⊗[k] H) : valuePoint s g (translate M g₀ x) =
      valuePoint s (toConv ((s.comp (IsScalarTower.toAlgHom k B M)).comp g₀) * g) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m h =>
    rw [translate_tmul, valuePoint, valuePoint, Algebra.TensorProduct.lift_tmul,
      AlgHom.convMul_apply]
    induction comul (R := k) h using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    | tmul x y => simp [mul_assoc]

/-- The values of a function after a map of the rings. -/
theorem valuePoint_map {M' : Type u} [CommRing M'] [Algebra k M'] (s : M' →ₐ[k] T)
    (g : WithConv (H →ₐ[k] T)) (F : M →ₐ[k] M') (x : M ⊗[k] H) :
    valuePoint s g (Algebra.TensorProduct.map F (AlgHom.id k H) x) = valuePoint (s.comp F) g x :=
  DFunLike.congr_fun (f := (valuePoint s g).comp (Algebra.TensorProduct.map F (AlgHom.id k H)))
    (Algebra.TensorProduct.ext' fun m h => by simp [valuePoint]) x

namespace IsFramed

variable {Γ : Type*} {a : Γ → M →ₐ[B] M} {ρ : Γ → H →ₐ[k] B} {μ : H →ₗ[k] k}

/-- The tautological point of the torsor: the value at the unit of the group. -/
def point (h : IsFramed a ρ) (hμ : IsNormalizedIntegral μ) : h.torsor hμ →ₐ[k] M :=
  (valuePoint (AlgHom.id k M) 1).comp ((h.value hμ).restrictScalars k)

/-- The point lies over the tautological point of the base. -/
theorem point_algebraMap (h : IsFramed a ρ) (hμ : IsNormalizedIntegral μ) (b : B) :
    h.point hμ (algebraMap B _ b) = algebraMap B M b := by
  change valuePoint (AlgHom.id k M) 1 (h.value hμ (algebraMap B _ b)) = _
  rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
  simp [valuePoint]

/-- The values of the point at a map of the rings. -/
theorem comp_point (h : IsFramed a ρ) (hμ : IsNormalizedIntegral μ) (s : M →ₐ[k] T)
    (x : h.torsor hμ) : s (h.point hμ x) = valuePoint s 1 (h.value hμ x) :=
  DFunLike.congr_fun (f := s.comp (valuePoint (AlgHom.id k M) 1)) (g := valuePoint s 1)
    (Algebra.TensorProduct.ext' fun m h => by simp [valuePoint]) (h.value hμ x)

/-- **The operators move the point as the group does.** -/
theorem act_point (h : IsFramed a ρ) (hμ : IsNormalizedIntegral μ) (γ : Γ) (s : M →ₐ[k] T)
    {g : WithConv (H →ₐ[k] T)}
    (hg : toConv ((s.comp (IsScalarTower.toAlgHom k B M)).comp (ρ γ)) * g = 1) :
    (h.torsor hμ).isAlgebraCoaction.act ((s.comp ((a γ).restrictScalars k)).comp (h.point hμ)) g =
      s.comp (h.point hμ) := by
  have h1 (s : M →ₐ[k] T) : s.comp (h.point hμ) =
      (valuePoint s 1).comp ((h.value hμ).restrictScalars k) := AlgHom.ext (h.comp_point hμ s)
  rw [h1, h1, ← (h.torsor hμ).isAlgebraCoaction.act_comp_of_isEquivariant
    (isAlgebraCoaction_cofree k H M) (LinearMap.ext (h.rTensor_value_coact hμ)), act_valuePoint,
    one_mul]
  refine AlgHom.ext fun x => ?_
  have h2 := congrArg (valuePoint s g) (mem_twisted.1 x.2 γ)
  rw [valuePoint_translate, hg] at h2
  exact (valuePoint_map s g ((a γ).restrictScalars k) x.1).symm.trans h2

end IsFramed

end UnitaryBundles
