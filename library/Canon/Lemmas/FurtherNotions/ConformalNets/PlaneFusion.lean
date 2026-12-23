/-
Connes fusion over the diagonal operators of the plane.
-/
import Canon.Lemmas.ConformalNet.ExchangeNet
import Canon.Lemmas.VonNeumann.DiagonalTensor

/-!
# Connes fusion over the diagonal operators of the plane

The plane `ℂ²` is the standard form of the algebra of its diagonal operators, so its fusion with
itself is itself. When the right action is read through the exchange of the two entries, it is no
longer the standard bimodule.

## Main definitions

* `FurtherNotions.PlaneFusion.product`: the fusion of the plane with itself.
* `FurtherNotions.PlaneFusion.turned`: the plane with the exchanged right action.
* `FurtherNotions.PlaneFusion.turnedProduct`: its fusion with the plane.

## Main results

* `FurtherNotions.PlaneFusion.exchange_rep`: the exchange of the coordinates carries the action of a
  diagonal operator to that of the exchanged one.
* `FurtherNotions.PlaneFusion.eq_zero_of_exchange`: it makes no diagonal operator but zero from one.
-/

open VonNeumannAlgebra VonNeumannAlgebra.Plane ConformalNet

noncomputable section

namespace FurtherNotions.PlaneFusion

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The exchange of the two entries as an automorphism of the diagonal operators. -/
def exchangeHom : NormalStarAlgHom Exchange.alg.alg Exchange.alg.alg where
  toStarAlgHom :=
    { toFun := diagPower true
      map_one' := diagPower_one _
      map_mul' := diagPower_mul _
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := fun c => Subtype.ext (AlgHomClass.commutes (power true) c)
      map_star' := diagPower_star _ }
  isNormal := isNormalMap_diagPower _

/-- It is an isomorphism. -/
theorem bijective_exchangeHom : Function.Bijective exchangeHom.toStarAlgHom :=
  Function.bijective_iff_has_inverse.2
    ⟨diagPower true, diagPower_diagPower true true, diagPower_diagPower true true⟩

/-- The exchange of the two coordinates of the plane. -/
def exchange : Space ≃ₗᵢ[ℂ] Space := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap 0 1)

/-- Its coordinates. -/
theorem exchange_apply (v : Space) (i : Fin 2) : exchange v i = v (Equiv.swap 0 1 i) := rfl

/-- The plane as the standard bimodule of its diagonal operators. -/
abbrev bimodule : Bimodule Exchange.alg.alg Exchange.alg.alg := diagStandard.toBimodule

/-- The plane fused with itself is the plane: `ξ ⊠ v = ξ v`. -/
def product : RelativeTensorProduct diagStandard bimodule bimodule where
  toBimodule := bimodule
  tmul ξ v := ξ.1 v
  inner_tmul ξ ξ' η η' := by
    refine Eq.trans ?_ (congrArg (fun T : Space →L[ℂ] Space => inner ℂ (show Space from η) (T η'))
      (StandardForm.rep_innerN ξ ξ').symm)
    exact (ContinuousLinearMap.adjoint_inner_right ξ.1 η (ξ'.1 η')).symm
  dense_span := dense_univ.mono fun v _ => Submodule.subset_span
    ⟨(⟨ContinuousLinearMap.id ℂ _, StandardForm.mem_boundedVectors.2 fun _ => rfl⟩, v), rfl⟩
  left_tmul x ξ ξ' η h := (DFunLike.congr_fun h η).symm
  tmul_right z ξ η := (DFunLike.congr_fun (StandardForm.mem_boundedVectors.1 ξ.2 z) η).symm

/-- The plane, where the right action is read through the exchange of the two entries. -/
def turned : Bimodule Exchange.alg.alg Exchange.alg.alg where
  space := Space
  left := bimodule.left
  right := bimodule.right.comp exchangeHom.toStarAlgHom
  left_normal := bimodule.left_normal
  right_normal := bimodule.right_normal.comp exchangeHom
  left_right_comm x y := bimodule.left_right_comm x (exchangeHom y)

/-- The plane fused with it is again the plane with the exchanged right action. -/
def turnedProduct : RelativeTensorProduct diagStandard bimodule turned where
  toBimodule := turned
  tmul := product.tmul
  inner_tmul := product.inner_tmul
  dense_span := product.dense_span
  left_tmul := product.left_tmul
  tmul_right z := product.tmul_right (exchangeHom z)

/-- The exchange of the coordinates carries the action of a diagonal operator to that of the
exchanged one. -/
theorem exchange_rep (n : Exchange.alg.Elements) (v : Space) :
    exchange (diagStandard.rep n v) = diagStandard.rep (exchangeHom n) (exchange v) := by
  ext i
  exact (diag_apply n.2 v _).trans ((congrArg (· * v (Equiv.swap 0 1 i))
    (mat_swap n.1 i i).symm).trans (diag_apply (exchangeHom n).2 (exchange v) i).symm)

/-- So it does not commute with the first projection. -/
theorem not_exchange_comm : ¬∀ v : Space,
    exchange (diagStandard.rep Exchange.firstElement v) =
      diagStandard.rep Exchange.firstElement (exchange v) := fun h => by
  refine swap_first_ne (ContinuousLinearMap.ext fun w => ?_)
  obtain ⟨v, rfl⟩ := exchange.surjective w
  exact (exchange_rep Exchange.firstElement v).symm.trans (h v)

/-- No diagonal operator but zero differs from another one by the exchange. -/
theorem eq_zero_of_exchange {n m : Exchange.alg.Elements}
    (h : ∀ v : Space, diagStandard.rep m v = exchange (diagStandard.rep n v)) : m = 0 := by
  refine bijective_entry.1 (funext fun i => ?_)
  have h1 := (diag_apply m.2 (basisVector i) i).symm.trans
    ((congrArg (fun v : Space => v i) (h (basisVector i))).trans
      (diag_apply n.2 (basisVector i) (Equiv.swap 0 1 i)))
  show entry i m = entry i 0
  rw [map_zero]
  fin_cases i <;> simpa [entry] using h1

end FurtherNotions.PlaneFusion

end
