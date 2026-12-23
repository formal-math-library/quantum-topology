import Canon.Lemmas.Links.Proofs.LieBialgebra.DrinfeldYetter
import Canon.Lemmas.Quantization.DrinfeldYetter.Constraints
import Canon.Published.LieBialgebra.Constraints

/-!
# The associativity constraint of Drinfeld–Yetter modules

The associativity constraint of the Drinfeld category of an associator `Φ` is a series of linear
maps `(U ⊗ V) ⊗ W → U ⊗ (V ⊗ W)`: the usual constraint together with the series `Φ(ħ Ω₁₂, ħ Ω₂₃)`.
For the dimodules `LieBialgebra.Dimodule` the series consists of endomorphisms of `(U ⊗ V) ⊗ W`, and
it comes before the usual constraint. For the modules
`Published.LieBialgebra.DrinfeldYetterModule` it consists of endomorphisms of `U ⊗ (V ⊗ W)`, and it
comes after the usual constraint. The two constraints are equal, for the dimodules
`Published.Links.DrinfeldYetter.toDimodule` of Drinfeld–Yetter modules.

## Main results

* `Published.Links.DrinfeldConstraints.conj_coeff_assocEval`: the series `Φ(ħ Ω₁₂, ħ Ω₂₃)`.
* `Published.Links.DrinfeldConstraints.assocHom_eq`, `assocInv_eq`: the constraint and its inverse.
-/

open LieBialgebra TensorProduct FormalHom

noncomputable section

namespace Published.Links.DrinfeldConstraints

open Published.LieBialgebra Published.Links.DrinfeldYetter

universe u v w₁ w₂ w₃

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] {L : LieBialgebra k g}
  {U : Type w₁} [AddCommGroup U] [Module k U] [LieRingModule g U] [LieModule k g U]
  {V : Type w₂} [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]
  {W : Type w₃} [AddCommGroup W] [Module k W] [LieRingModule g W] [LieModule k g W]
  (K : DrinfeldYetterModule (opposite L) U) (M : DrinfeldYetterModule (opposite L) V)
  (N : DrinfeldYetterModule (opposite L) W)

omit [LieRingModule g W] [LieModule k g W] in
/-- The usual constraint takes the operator `Ω` of the first two of three dimodules to `Ω₁₂`. -/
theorem assoc_comp_casimir_left :
    (TensorProduct.assoc k U V W).toLinearMap ∘ₗ Dimodule.casimir
        (Dimodule.fst₃ (toDimodule K) V W) (Dimodule.snd₃ (toDimodule M) U W) =
      K.casimirOneTwo M W ∘ₗ (TensorProduct.assoc k U V W).toLinearMap := by
  have h : K.casimir M = Dimodule.casimir ((toDimodule K).rTensor V) ((toDimodule M).lTensor U) :=
    casimir_eq K M
  rw [Dimodule.casimir_rTensor, ← h]
  ext u v w
  simp [DrinfeldYetterModule.casimirOneTwo, LinearEquiv.conj_apply]

omit [LieRingModule g U] [LieModule k g U] in
/-- The usual constraint takes the operator `Ω` of the last two of three dimodules to `Ω₂₃`. -/
theorem assoc_comp_casimir_right :
    (TensorProduct.assoc k U V W).toLinearMap ∘ₗ Dimodule.casimir
        (Dimodule.snd₃ (toDimodule M) U W) (Dimodule.trd₃ (toDimodule N) U V) =
      M.casimirTwoThree N U ∘ₗ (TensorProduct.assoc k U V W).toLinearMap := by
  have h : M.casimir N = Dimodule.casimir ((toDimodule M).rTensor W) ((toDimodule N).lTensor V) :=
    casimir_eq M N
  rw [DrinfeldYetterModule.casimirTwoThree, h, ← Dimodule.casimir_lTensor]
  exact (Dimodule.isHom_assoc_snd _).casimir (Dimodule.isHom_assoc_trd _)

variable (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)))

/-- **The value of an associator.** The usual constraint `(U ⊗ V) ⊗ W ≃ U ⊗ (V ⊗ W)` takes the
coefficients of the series `LieBialgebra.Dimodule.assocEval` to those of
`Published.LieBialgebra.DrinfeldYetterModule.associatorSeries`. -/
theorem conj_coeff_assocEval (n : ℕ) :
    (TensorProduct.assoc k U V W).conj (PowerSeries.coeff n
        (Dimodule.assocEval Φ (toDimodule K) (toDimodule M) (toDimodule N))) =
      PowerSeries.coeff n (DrinfeldYetterModule.associatorSeries Φ K M N) := by
  have h : PowerSeries.coeff n (Dimodule.assocEval Φ (toDimodule K) (toDimodule M) (toDimodule N)) =
      FreeAlgebra.lift k ![_, _] (GradedCompletion.component _ n Φ) :=
    Associator.coeff_eval Φ _ _ n
  rw [h, DrinfeldYetterModule.associatorSeries, Associator.coeff_eval, LinearEquiv.conj_apply,
    comp_lift_pair (assoc_comp_casimir_left K M) (assoc_comp_casimir_right M N),
    LinearMap.comp_assoc, LinearEquiv.comp_symm, LinearMap.comp_id]

/-- **The associativity constraint.** The constraints `LieBialgebra.Dimodule.assocSeries` and
`Published.LieBialgebra.DrinfeldYetterModule.assocHom` are equal. -/
theorem assocHom_eq :
    DrinfeldYetterModule.assocHom Φ K M N =
      Dimodule.assocSeries Φ (toDimodule K) (toDimodule M) (toDimodule N) :=
  (const_comp_ofSeries_eval (assoc_comp_casimir_left K M) (assoc_comp_casimir_right M N) Φ).symm

/-- **The inverse of the associativity constraint.** The series
`LieBialgebra.Dimodule.assocInvSeries` and
`Published.LieBialgebra.DrinfeldYetterModule.assocInv` are equal. -/
theorem assocInv_eq :
    DrinfeldYetterModule.assocInv Φ K M N =
      Dimodule.assocInvSeries Φ (toDimodule K) (toDimodule M) (toDimodule N) := by
  have key {T : Module.End k ((U ⊗[k] V) ⊗[k] W)} {S : Module.End k (U ⊗[k] (V ⊗[k] W))}
      (h : (TensorProduct.assoc k U V W).toLinearMap ∘ₗ T =
        S ∘ₗ (TensorProduct.assoc k U V W).toLinearMap) :
      (TensorProduct.assoc k U V W).symm.toLinearMap ∘ₗ S =
        T ∘ₗ (TensorProduct.assoc k U V W).symm.toLinearMap := by
    rw [LinearEquiv.eq_comp_toLinearMap_symm, LinearMap.comp_assoc, ← h, ← LinearMap.comp_assoc,
      LinearEquiv.symm_comp, LinearMap.id_comp]
  exact const_comp_ofSeries_eval (key (assoc_comp_casimir_right M N))
    (key (assoc_comp_casimir_left K M)) Φ

end Published.Links.DrinfeldConstraints
