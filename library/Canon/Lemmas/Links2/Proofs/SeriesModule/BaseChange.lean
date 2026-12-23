/-
Extension of scalars to formal power series as the module of formal series.
-/
import Canon.Lemmas.Links2.Proofs.SeriesModule.Action
import Canon.Other.Proofs.Lemmas.Algebra.SeriesEnd

/-!
# Extension of scalars to formal power series

For a finite free module `M` over `k` the proofs use `k⟦X⟧ ⊗ M`, with the coefficients of its
elements, instead of the module `M[[h]]` of formal series.

## Main definitions

* `Published2.Links.SeriesModule.baseChangeEquiv`: the two modules are the same.
* `Published2.Links.SeriesModule.congr`: an isomorphism of modules, coefficient by coefficient.

## Main statements

* `Published2.Links.SeriesModule.conj_seriesEnd`: a series of endomorphisms acts in the same way on
  both.
-/

noncomputable section

open PowerSeries Canon
open FormalHom (Series)
open scoped TensorProduct

namespace Published2.Links.SeriesModule

variable (k M : Type*) [CommRing k] [AddCommGroup M] [Module k M] [Module.Free k M]
  [Module.Finite k M]

/-- The extension of `M` to formal power series is the module of formal series in `M`. -/
def baseChangeEquiv : k⟦X⟧ ⊗[k] M ≃ₗ[k⟦X⟧] Series M where
  toFun x := .mk fun m => tensorCoeff k M m x
  invFun v := ofTensorCoeff k M v.coeff
  map_add' x y := Series.ext (funext fun m => map_add (tensorCoeff k M m) x y)
  map_smul' c x := Series.ext <| funext fun m =>
    (tensorCoeff_smul m c x).trans
      (Series.coeff_smul_apply c (.mk fun m => tensorCoeff k M m x) m).symm
  left_inv x := tensorCoeff_ext fun m => tensorCoeff_ofTensorCoeff _ m
  right_inv v := Series.ext (funext (tensorCoeff_ofTensorCoeff v.coeff))

variable {k M}

/-- The coefficients of the series. -/
theorem coeff_baseChangeEquiv (x : k⟦X⟧ ⊗[k] M) (m : ℕ) :
    (baseChangeEquiv k M x).coeff m = tensorCoeff k M m x :=
  rfl

/-- The action of a series of endomorphisms on the extension. -/
theorem conj_seriesEnd (u : PowerSeries (Module.End k M)) :
    (baseChangeEquiv k M).conjAlgEquiv k⟦X⟧ (seriesEnd k M u) = Series.endEquiv u := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨x, rfl⟩ := (baseChangeEquiv k M).surjective v
  refine (congrArg (fun y => baseChangeEquiv k M (seriesEnd k M u y))
    ((baseChangeEquiv k M).symm_apply_apply x)).trans (Series.ext (funext fun m => ?_))
  exact tensorCoeff_seriesEnd u x m

/-- The extension of a linear map acts coefficient by coefficient. -/
theorem baseChangeEquiv_baseChange {N : Type*} [AddCommGroup N] [Module k N] [Module.Free k N]
    [Module.Finite k N] (f : M →ₗ[k] N) (x : k⟦X⟧ ⊗[k] M) :
    baseChangeEquiv k N (f.baseChange k⟦X⟧ x) =
      Series.ofHom (FormalHom.const f) (baseChangeEquiv k M x) := by
  refine Series.ext (funext fun m => ?_)
  rw [Series.coeff_ofHom, FormalHom.applySeries_const]
  change tensorCoeff k N m _ = f (tensorCoeff k M m x)
  induction x with
  | zero => simp
  | tmul r v => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- An isomorphism of modules, coefficient by coefficient. -/
def congr {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V ≃ₗ[k] W) : Series V ≃ₗ[k⟦X⟧] Series W where
  toFun v := .mk fun n => f (v.coeff n)
  invFun w := .mk fun n => f.symm (w.coeff n)
  map_add' _ _ := Series.ext (funext fun _ => map_add f _ _)
  map_smul' c v := Series.ext <| funext fun n => by
    simp only [RingHom.id_apply, Series.coeff_mk, Series.coeff_smul_apply, map_sum, map_smul]
  left_inv _ := Series.ext (funext fun _ => f.symm_apply_apply _)
  right_inv _ := Series.ext (funext fun _ => f.apply_symm_apply _)

end Published2.Links.SeriesModule

end
