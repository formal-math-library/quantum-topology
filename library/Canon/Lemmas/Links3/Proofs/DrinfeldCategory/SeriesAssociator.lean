import Canon.Bridge.Proofs.DrinfeldCategory.Coherence
import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.Links3.Proofs.Associator.DrinfeldSeries

/-!
# The associativity constraint of a series on formal representations

`Canon.WeightRepresentation.IsSeriesAssociator B Φ U V W α` says that `α` is the value
`Φ(ℏ t₁₂, ℏ t₂₃)` of a series in two noncommuting variables, followed by the rebracketing of three
weight representations over formal power series, where the action of the Casimir tensor `t` is
characterised through the Casimir operators of the form `B`.  For the formal representations of a
complex reductive group this morphism is the official constraint
`TopologicallyFreeLieModule.associator` of the value of `Φ` at the Casimir tensor.

## Main results

* `Published3.Links.SeriesAssociator.isSeriesAssociator_iff`
-/

noncomputable section

open CategoryTheory LinearAlgebraicGroup TopologicallyFreeLieModule Bridge.FormalRep

open scoped TensorProduct Matrix.Norms.L2Operator
open TensorProduct.AlgebraTensorModule (distribBaseChange)

namespace Published3.Links.SeriesAssociator

open Canon (seriesEnd FreeSeries)
open Canon.WeightRepresentation (IsSeriesAssociator IsAdicSum seriesTerm tensorHom)
open UniversalEnvelopingAlgebra (legPair)

/-- The extension of operators to formal power series, in a given copy of the extended module. -/
def extendEnd {M E : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup E]
    [Module (PowerSeries ℂ) E] (e : PowerSeries ℂ ⊗[ℂ] M ≃ₗ[PowerSeries ℂ] E) :
    Module.End ℂ M →+* Module.End (PowerSeries ℂ) E :=
  e.conjRingEquiv.toRingHom.comp (Module.End.baseChangeHom ℂ (PowerSeries ℂ) M).toRingHom

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Canon.WeightRepresentation.endAlgebra

/-- A ring map that keeps scalars takes the value of a polynomial in two noncommuting variables to
the value at the images. -/
theorem lift_pair_map {A A' : Type*} [Ring A] [Algebra ℂ A] [Ring A'] [Algebra ℂ A'] (f : A →+* A')
    (hf : ∀ r : ℂ, f (algebraMap ℂ A r) = algebraMap ℂ A' r) {a b : A} {a' b' : A'} (ha : f a = a')
    (hb : f b = b') (x : FreeAlgebra ℂ (Fin 2)) :
    FreeAlgebra.lift ℂ ![a', b'] x = f (FreeAlgebra.lift ℂ ![a, b] x) :=
  AlgHom.congr_fun (φ₂ := (AlgHom.mk f hf).comp (FreeAlgebra.lift ℂ ![a, b]))
    (FreeAlgebra.hom_ext (funext fun i => by fin_cases i <;> simp [ha, hb])) x

/-- The value of a polynomial at two extended operators is the extension of its value. -/
theorem lift_conj_baseChange {M E : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup E]
    [Module (PowerSeries ℂ) E] (e : PowerSeries ℂ ⊗[ℂ] M ≃ₗ[PowerSeries ℂ] E)
    (a a' : Module.End ℂ M) (x : FreeAlgebra ℂ (Fin 2)) :
    FreeAlgebra.lift ℂ ![e.conj (a.baseChange (PowerSeries ℂ)),
        e.conj (a'.baseChange (PowerSeries ℂ))] x =
      e.conj ((FreeAlgebra.lift ℂ ![a, a'] x).baseChange (PowerSeries ℂ)) :=
  lift_pair_map (extendEnd e) (fun r => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Canon.WeightRepresentation.endAlgebra_smul, ← map_one (extendEnd e)]
    exact conj_baseChange_smul e r 1) rfl rfl x

section Distrib

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The identification of a triple tensor product, bracketed to the left, and its inverse. -/
theorem map_distrib_left (y : ((PowerSeries ℂ ⊗[ℂ] U) ⊗[PowerSeries ℂ] (PowerSeries ℂ ⊗[ℂ] V))
    ⊗[PowerSeries ℂ] (PowerSeries ℂ ⊗[ℂ] W)) :
    TensorProduct.map (distribBaseChange ℂ (PowerSeries ℂ) U V).toLinearMap LinearMap.id
        (distribBaseChange ℂ (PowerSeries ℂ) (U ⊗[ℂ] V) W
          ((distribBaseChange ℂ (PowerSeries ℂ) (U ⊗[ℂ] V) W).symm
            (TensorProduct.map (distribBaseChange ℂ (PowerSeries ℂ) U V).symm.toLinearMap
              LinearMap.id y))) = y := by
  rw [LinearEquiv.apply_symm_apply]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul p q => simp

/-- The identification of a triple tensor product, bracketed to the right, and its inverse. -/
theorem map_distrib_right (y : (PowerSeries ℂ ⊗[ℂ] U) ⊗[PowerSeries ℂ]
    ((PowerSeries ℂ ⊗[ℂ] V) ⊗[PowerSeries ℂ] (PowerSeries ℂ ⊗[ℂ] W))) :
    TensorProduct.map LinearMap.id (distribBaseChange ℂ (PowerSeries ℂ) V W).toLinearMap
        (distribBaseChange ℂ (PowerSeries ℂ) U (V ⊗[ℂ] W)
          ((distribBaseChange ℂ (PowerSeries ℂ) U (V ⊗[ℂ] W)).symm
            (TensorProduct.map LinearMap.id
              (distribBaseChange ℂ (PowerSeries ℂ) V W).symm.toLinearMap y))) = y := by
  rw [LinearEquiv.apply_symm_apply]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul p q => simp

end Distrib

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

/-- The value `Φ(ℏ t₁₂, ℏ t₂₃)` of a series in two variables at a tensor `t`. -/
abbrev valueAt (t : lieAlgebra G ⊗[ℂ] lieAlgebra G) (Φ : FreeSeries ℂ (Fin 2)) :
    PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ (lieAlgebra G)) :=
  Associator.eval (freeSeriesEquiv ℂ (Fin 2) Φ) (legPair ℂ (lieAlgebra G) 3 0 1 t)
    (legPair ℂ (lieAlgebra G) 3 1 2 t)

/-- The parts of a series do not depend on the notation for it. -/
theorem component_freeSeriesEquiv (Φ : FreeSeries ℂ (Fin 2)) (d : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d (freeSeriesEquiv ℂ (Fin 2) Φ) =
      Canon.GradedCompletion.component d Φ :=
  rfl

section Action

variable {X Y Z : TopologicallyFreeLieModule ℂ (lieAlgebra G)}

/-- On formal representations the value of a series acts by the series in the two constant
operators that `t` gives on the first two and on the last two factors. -/
theorem coeff_actSeries₃_valueAt (hX : IsFormalRep G X) (hY : IsFormalRep G Y)
    (hZ : IsFormalRep G Z) (t : lieAlgebra G ⊗[ℂ] lieAlgebra G) (Φ : FreeSeries ℂ (Fin 2)) (m : ℕ) :
    PowerSeries.coeff m (actSeries₃ X Y Z (valueAt t Φ)) =
      FreeAlgebra.lift ℂ ![(TensorProduct.assoc ℂ X.V Y.V Z.V).conj
          ((pairOp (classicalAction X) (classicalAction Y) t).rTensor Z.V),
        (pairOp (classicalAction Y) (classicalAction Z) t).lTensor X.V]
          (Canon.GradedCompletion.component m Φ) := by
  set A := (TensorProduct.assoc ℂ X.V Y.V Z.V).conj
    ((pairOp (classicalAction X) (classicalAction Y) t).rTensor Z.V)
  set A' := (pairOp (classicalAction Y) (classicalAction Z) t).lTensor X.V
  have hterm : ∀ i, act₃ X Y Z (PowerSeries.coeff i (valueAt t Φ)) =
      PowerSeries.C (FreeAlgebra.lift ℂ ![A, A'] (Canon.GradedCompletion.component i Φ)) := by
    intro i
    rw [valueAt, Associator.coeff_eval, component_freeSeriesEquiv]
    generalize Canon.GradedCompletion.component i Φ = x
    have h1 := lift_pair_map (a := legPair ℂ (lieAlgebra G) 3 0 1 t)
      (b := legPair ℂ (lieAlgebra G) 3 1 2 t) (act₃ X Y Z).toRingHom (act₃ X Y Z).commutes
      (act₃_legPair_zero_one hX hY t) (act₃_legPair_one_two hY hZ t) x
    have h2 := lift_pair_map (a := A) (b := A') PowerSeries.C
      (fun r => PowerSeries.algebraMap_apply.symm) rfl rfl x
    exact h1.symm.trans h2
  rw [actSeries₃, PowerSeries.coeff_extend, Finset.sum_eq_single (m, 0)]
  · exact (congrArg (PowerSeries.coeff 0) (hterm m)).trans (PowerSeries.coeff_zero_C _)
  · rintro ⟨i, j⟩ hij hne
    have hj : j ≠ 0 := by
      rintro rfl
      exact hne (Prod.ext ((add_zero i).symm.trans
        (Finset.HasAntidiagonal.mem_antidiagonal.1 hij)) rfl)
    exact (congrArg (PowerSeries.coeff j) (hterm i)).trans
      ((PowerSeries.coeff_C _ _).trans (if_neg hj))
  · exact fun hm => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero m)) hm

/-- **The action of the value of a series.** Extended to formal power series, the action of
`Φ(ℏ t₁₂, ℏ t₂₃)` is the sum of the series `Φ` at the two extended operators. -/
theorem isAdicSum_seriesTerm_valueAt (hX : IsFormalRep G X) (hY : IsFormalRep G Y)
    (hZ : IsFormalRep G Z) [Module.Finite ℂ X.V] [Module.Finite ℂ Y.V] [Module.Finite ℂ Z.V]
    {E : Type} [AddCommGroup E] [Module (PowerSeries ℂ) E]
    (e : PowerSeries ℂ ⊗[ℂ] (X.V ⊗[ℂ] (Y.V ⊗[ℂ] Z.V)) ≃ₗ[PowerSeries ℂ] E)
    {A A' : Module.End (PowerSeries ℂ) E} {t : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    (hA : A = e.conj (((TensorProduct.assoc ℂ X.V Y.V Z.V).conj
      ((pairOp (classicalAction X) (classicalAction Y) t).rTensor Z.V)).baseChange (PowerSeries ℂ)))
    (hA' : A' = e.conj (((pairOp (classicalAction Y) (classicalAction Z) t).lTensor
      X.V).baseChange (PowerSeries ℂ))) (Φ : FreeSeries ℂ (Fin 2)) :
    IsAdicSum (seriesTerm Φ A A') (e.conj (seriesEnd ℂ _ (actSeries₃ X Y Z (valueAt t Φ)))) := by
  subst hA hA'
  convert isAdicSum_seriesEnd e (actSeries₃ X Y Z (valueAt t Φ)) using 1
  funext m
  rw [coeff_actSeries₃_valueAt hX hY hZ, Canon.WeightRepresentation.seriesTerm_eq_lift,
    lift_conj_baseChange]

/-- The value of a series with constant term `1` at an invariant tensor gives a constraint. -/
theorem assocUnit_valueAt {t : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    (ht : ∀ x : lieAlgebra G, ⁅x, t⁆ = 0) {Φ : FreeSeries ℂ (Fin 2)}
    (hΦ : Canon.GradedCompletion.component 0 Φ = 1) :
    (assocUnit (valueAt t Φ) : PowerSeries _) = valueAt t Φ := by
  refine assocUnit_of_isUnit ?_ (Associator.coeff_eval_mem _ _
    (UniversalEnvelopingAlgebra.legPair_mem_invariants ℂ (lieAlgebra G) 3 0 1 ht)
    (UniversalEnvelopingAlgebra.legPair_mem_invariants ℂ (lieAlgebra G) 3 1 2 ht))
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Associator.coeff_eval, component_freeSeriesEquiv, hΦ, map_one]
  exact isUnit_one

/-- The linear map of the official constraint. -/
theorem seriesHom_assocSeries_valueAt {t : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    (ht : ∀ x : lieAlgebra G, ⁅x, t⁆ = 0) {Φ : FreeSeries ℂ (Fin 2)}
    (hΦ : Canon.GradedCompletion.component 0 Φ = 1) [Module.Finite ℂ X.V] [Module.Finite ℂ Y.V]
    [Module.Finite ℂ Z.V] :
    seriesHom (assocSeries (valueAt t Φ) X Y Z) =
      seriesEnd ℂ _ (actSeries₃ X Y Z (valueAt t Φ)) ∘ₗ
        (TensorProduct.assoc ℂ X.V Y.V Z.V).toLinearMap.baseChange (PowerSeries ℂ) :=
  (congrArg seriesHom (congrArg (fun u => FormalHom.comp (FormalHom.ofSeries
      (actSeries₃ X Y Z u)) (FormalHom.const (TensorProduct.assoc ℂ X.V Y.V Z.V).toLinearMap))
    (assocUnit_valueAt ht hΦ))).trans (seriesHom_ofSeries_comp_const _ _)

end Action

variable {I : Type} [DecidableEq I] {D : Canon.CartanDatum I} {Y : Type} [AddCommGroup Y]
  {T : Subgroup (GL n ℂ)} {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {R : Canon.RootDatum D Y}
  {B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℂ} {φ : Y →+ Module.Dual ℂ (lieSubalgebra G T)}
  {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}

/-- The official constraint of `Φ(ℏ t₁₂, ℏ t₂₃)`, as a linear map between tensor products of the
extended modules. -/
theorem toLinearMap_constraint (h : IsGroupMatch G T κ R B φ Ψ)
    (hw : ∀ X, IsFormalRep G X → IsWeightDiagonal φ (classicalAction X))
    {t : lieAlgebra G ⊗[ℂ] lieAlgebra G} (ht : ∀ x : lieAlgebra G, ⁅x, t⁆ = 0)
    {Φ : FreeSeries ℂ (Fin 2)} (hΦ : Canon.GradedCompletion.component 0 Φ = 1)
    (U V W : (IsFormalRep G).FullSubcategory) :
    ((tensorHom (h.tensorIso hw U V).hom (𝟙 ((h.toWeightFunctor hw).obj W)) ≫
          (h.tensorIso hw (Bridge.FormalRep.tensorObj U V) W).hom) ≫
        (h.toWeightFunctor hw).map (ObjectProperty.homMk (TopologicallyFreeLieModule.associator
          (valueAt t Φ) U.obj V.obj W.obj).hom :
            Bridge.FormalRep.tensorObj (Bridge.FormalRep.tensorObj U V) W ⟶
              Bridge.FormalRep.tensorObj U (Bridge.FormalRep.tensorObj V W)) ≫
        (h.tensorIso hw U (Bridge.FormalRep.tensorObj V W)).inv ≫
          tensorHom (𝟙 ((h.toWeightFunctor hw).obj U)) (h.tensorIso hw V W).inv).toLinearMap =
      (TensorProduct.assoc (PowerSeries ℂ) _ _ _).toLinearMap ∘ₗ
        (tripleDistrib U.obj.V V.obj.V W.obj.V).conj
          (seriesEnd ℂ _ (actSeries₃ U.obj V.obj W.obj (valueAt t Φ))) := by
  have h1 := (seriesHom_assocSeries_valueAt (X := U.obj) (Y := V.obj) (Z := W.obj) ht hΦ).trans
    (comp_assoc_coherence (U := U.obj.V) (V := V.obj.V) (W := W.obj.V) _)
  refine LinearMap.ext fun y => ?_
  have e1 := map_distrib_left (U := U.obj.V) (V := V.obj.V) (W := W.obj.V) y
  refine (congrArg (fun q => TensorProduct.map LinearMap.id
    (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V).toLinearMap
      (distribBaseChange ℂ (PowerSeries ℂ) U.obj.V (V.obj.V ⊗[ℂ] W.obj.V) q))
        (LinearMap.congr_fun h1 _)).trans ((map_distrib_right (U := U.obj.V) (V := V.obj.V)
          (W := W.obj.V) _).trans (congrArg _ e1))

/-- The action of `Φ(ℏ t₁₂, ℏ t₂₃)` is the sum of the series `Φ` at the two actions of `t`. -/
theorem isAdicSum_seriesTerm_conj (h : IsGroupMatch G T κ R B φ Ψ)
    (hw : ∀ X, IsFormalRep G X → IsWeightDiagonal φ (classicalAction X))
    (t : lieAlgebra G ⊗[ℂ] lieAlgebra G) (Φ : FreeSeries ℂ (Fin 2))
    (U V W : (IsFormalRep G).FullSubcategory) :
    IsAdicSum (M := (((h.toWeightFunctor hw).obj U).space ⊗[PowerSeries ℂ]
        ((h.toWeightFunctor hw).obj V).space) ⊗[PowerSeries ℂ] ((h.toWeightFunctor hw).obj W).space)
      (seriesTerm Φ
        (((distribBaseChange ℂ (PowerSeries ℂ) U.obj.V V.obj.V).conj
          ((pairOp (classicalAction U.obj) (classicalAction V.obj) t).baseChange
            (PowerSeries ℂ))).rTensor (PowerSeries ℂ ⊗[ℂ] W.obj.V))
        ((TensorProduct.assoc (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] U.obj.V)
          (PowerSeries ℂ ⊗[ℂ] V.obj.V) (PowerSeries ℂ ⊗[ℂ] W.obj.V)).symm.conj
            (((distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V).conj
              ((pairOp (classicalAction V.obj) (classicalAction W.obj) t).baseChange
                (PowerSeries ℂ))).lTensor (PowerSeries ℂ ⊗[ℂ] U.obj.V))))
      ((tripleDistrib U.obj.V V.obj.V W.obj.V).conj
        (seriesEnd ℂ _ (actSeries₃ U.obj V.obj W.obj (valueAt t Φ)))) :=
  isAdicSum_seriesTerm_valueAt U.property V.property W.property
    (E := (((h.toWeightFunctor hw).obj U).space ⊗[PowerSeries ℂ]
      ((h.toWeightFunctor hw).obj V).space) ⊗[PowerSeries ℂ] ((h.toWeightFunctor hw).obj W).space)
    (tripleDistrib U.obj.V V.obj.V W.obj.V) (conj_tripleDistrib_rTensor _)
    (conj_tripleDistrib_lTensor _) Φ

/-- **The associativity constraint.** For a reductive group `G` with its root datum `R` and an
invariant form, let `U`, `V`, `W` be formal representations of `G`, and let `Φ` be a series in two
noncommuting variables with constant term `1`.  A morphism `(U ⊗ V) ⊗ W ⟶ U ⊗ (V ⊗ W)` of the weight
representations that belong to them is the constraint of `Φ` for the multiple `s • B` of the form on
the weights if and only if it is the official constraint of `Φ(ℏ t₁₂, ℏ t₂₃)` for the multiple
`t` of the Casimir tensor by `s`. -/
theorem isSeriesAssociator_iff (h : IsGroupMatch G T κ R B φ Ψ)
    (hw : ∀ X, IsFormalRep G X → IsWeightDiagonal φ (classicalAction X)) {s : ℂ} (hs0 : s ≠ 0)
    (ht : ∀ x : lieAlgebra G, ⁅x, s • LieAlgebra.casimirTensor κ⁆ = 0)
    {Φ : FreeSeries ℂ (Fin 2)} (hΦ : Canon.GradedCompletion.component 0 Φ = 1)
    (U V W : (IsFormalRep G).FullSubcategory)
    (α : Canon.WeightRepresentation.tensor
        (Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj U)
          ((h.toWeightFunctor hw).obj V)) ((h.toWeightFunctor hw).obj W) ⟶
      Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj U)
        (Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj V)
          ((h.toWeightFunctor hw).obj W))) :
    IsSeriesAssociator (s • B) Φ ((h.toWeightFunctor hw).obj U) ((h.toWeightFunctor hw).obj V)
        ((h.toWeightFunctor hw).obj W) α ↔
      α = (tensorHom (h.tensorIso hw U V).hom (𝟙 ((h.toWeightFunctor hw).obj W)) ≫
          (h.tensorIso hw (Bridge.FormalRep.tensorObj U V) W).hom) ≫
        (h.toWeightFunctor hw).map (ObjectProperty.homMk (TopologicallyFreeLieModule.associator
          (valueAt (s • LieAlgebra.casimirTensor κ) Φ) U.obj V.obj W.obj).hom :
            Bridge.FormalRep.tensorObj (Bridge.FormalRep.tensorObj U V) W ⟶
              Bridge.FormalRep.tensorObj U (Bridge.FormalRep.tensorObj V W)) ≫
        (h.tensorIso hw U (Bridge.FormalRep.tensorObj V W)).inv ≫
          tensorHom (𝟙 ((h.toWeightFunctor hw).obj U)) (h.tensorIso hw V W).inv := by
  constructor
  · rintro ⟨Ω, Ω', P, hΩ, hΩ', hP, hα⟩
    rw [h.casimirTensorAction_eq hw hs0 hΩ, h.casimirTensorAction_eq hw hs0 hΩ'] at hP
    refine Canon.WeightRepresentation.hom_ext (hα.trans ?_)
    rw [toLinearMap_constraint h hw ht hΦ]
    have := hP.unique (isAdicSum_seriesTerm_conj h hw (s • LieAlgebra.casimirTensor κ) Φ U V W)
    exact congrArg _ this
  · rintro rfl
    exact ⟨_, _, _, h.isCasimirTensorAction_pairOp (hw _ U.property) (hw _ V.property) hs0,
      h.isCasimirTensorAction_pairOp (hw _ V.property) (hw _ W.property) hs0,
      isAdicSum_seriesTerm_conj h hw _ Φ U V W, toLinearMap_constraint h hw ht hΦ U V W⟩

end Published3.Links.SeriesAssociator
