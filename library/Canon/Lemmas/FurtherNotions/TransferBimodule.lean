/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.PullbackOperator
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.BimoduleIso
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.FlatPullback
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjectionLift
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionMap
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorSectionAction
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftFibreChart

/-!
# The transfer bimodule is the pullback of the differential operators

For a map `f : X ⟶ Y` the transfer bimodule is the sheaf of differential operators
`f⁻¹O_Y → O_X`. When `Y` is smooth in characteristic zero it is `O_X ⊗_{f⁻¹O_Y} f⁻¹D_Y`, with
`O_X` acting on the first factor and `D_Y` from the right on the second: `a ⊗ P` is the operator
`P` followed by the pullback of functions and multiplication by `a`. Vector fields on `X` act on
these operators from the left by the Leibniz rule and the chain rule.

## Main definitions

* `FurtherNotions.extendRight`: the bimodule `T ⊗_{f⁻¹A} f⁻¹R` for a map `A → R` of sheaves of rings.
* `FurtherNotions.pullbackOperators`: the bimodule `O_X ⊗_{f⁻¹O_Y} f⁻¹D_Y`.

## Main results

* `FurtherNotions.transferIsoOn`: the transfer bimodule is this bimodule.
* `FurtherNotions.nonempty_iso_pullback`: as an `O_X`-module it is the inverse image of `D_Y`.
* `FurtherNotions.transferLeftAction_operatorPairing`: the left action of vector fields.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  MvPolynomial
open ClassicalLanglands.RelativeBimodule (Nhds nhdsMap)

namespace FurtherNotions

section Presheaf

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S S' : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}

/-- A relative bimodule with its left scalars restricted along a map of presheaves of rings. -/
def restrictLeft (σ : S' ⟶ S) (T : RelativeBimodule f S R) : RelativeBimodule f S' R where
  carrier := (PresheafOfModules.restrictScalars σ).obj T.carrier
  act {U _} h :=
    { toFun := fun r =>
        { toFun := fun t : T.carrier.obj (op U) => T.act h r t
          map_add' := fun t t' => map_add (T.act h r) t t'
          map_smul' := fun s t => (T.act h r).map_smul ((σ.app (op U)).hom s) t }
      map_one' := LinearMap.ext fun t => LinearMap.congr_fun (map_one (T.act h)) t
      map_mul' := fun r r' => LinearMap.ext fun t => LinearMap.congr_fun (map_mul (T.act h) r r') t
      map_zero' := LinearMap.ext fun t => LinearMap.congr_fun (map_zero (T.act h)) t
      map_add' := fun r r' =>
        LinearMap.ext fun t => LinearMap.congr_fun (map_add (T.act h) r r') t }
  act_map_left i h r t := T.act_map_left i h r t
  act_map_right j h r t := T.act_map_right j h r t

variable (T : RelativeBimodule f S R) {M : PresheafOfModules.{u} R} {U : Opens X}

attribute [local instance] Classical.decEq in
/-- A property of the sections of a tensor product holds if it does for elementary ones and for
sums. -/
theorem tensorObj_induction {p : T.TensorObj M U → Prop}
    (tmul : ∀ (V : Nhds f U) t (m : M.obj (op V.1)), p (T.tmul V t m))
    (zero : p 0) (add : ∀ y z, p y → p z → p (y + z)) (z : T.TensorObj M U) : p z := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction z using DirectSum.induction_on with
  | zero => exact zero
  | of V z =>
    induction z using TensorProduct.induction_on with
    | zero => rwa [map_zero]
    | tmul t m => exact tmul V t m
    | add a b ha hb =>
      rw [map_add]
      exact add _ _ ha hb
  | add a b ha hb => exact add _ _ ha hb

end Presheaf

section Sheaf

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {A R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj A.obj)
  (σ : A ⟶ R)

/-- The functor `M ↦ T ⊗_{f⁻¹A} f⁻¹M` on modules over a sheaf of rings `R` over `A`. -/
abbrev scalarTensor : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S :=
  SheafOfModules.restrictScalars σ ⋙ T.sheafTensorOnSheaves

/-- The sections of `T ⊗_{f⁻¹A} f⁻¹M` inside `f⁻¹V` depend on those of `M` inside `V`. -/
theorem isLocalAlong_scalarTensor : IsLocalAlong f (scalarTensor T σ) := fun _ _ φ V h U hU =>
  T.isLocalAlong_sheafTensorOnSheaves_along ((SheafOfModules.restrictScalars σ).map φ) V h U hU

instance : (scalarTensor T σ).Additive where
  map_add {_ _ φ ψ} := T.sheafTensorOnSheaves.map_add
    (f := (SheafOfModules.restrictScalars σ).map φ) (g := (SheafOfModules.restrictScalars σ).map ψ)

/-- The bimodule `T ⊗_{f⁻¹A} f⁻¹R`, on which `R` acts from the right through its right
multiplication on the module `R`. -/
def extendRight : RelativeBimodule f S.obj R.obj :=
  (isLocalAlong_scalarTensor T σ).bimodule

/-- The ring `R` as a sheaf of modules over `A`. -/
abbrev ringModule : SheafOfModules.{u} A :=
  (SheafOfModules.restrictScalars σ).obj (SheafOfModules.unit R)

/-- The section `t ⊗ s` of `T ⊗_{f⁻¹A} f⁻¹R`. -/
def extendTmul {U : Opens X} (W : Nhds f U) (t : T.carrier.obj (op U)) (s : R.obj.obj (op W.1)) :
    (T.sheafTensorOnSheaves.obj (ringModule σ)).val.obj (op U) :=
  T.tensorSection (ringModule σ) U (T.tmul (M := (ringModule σ).val) W t s)

/-- The right action is multiplication on the second factor. -/
theorem extendRight_act_tmul {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (r : R.obj.obj (op V)) (W : Nhds f U) (t : T.carrier.obj (op U)) (s : R.obj.obj (op W.1)) :
    (extendRight T σ).act h (MulOpposite.op r) (extendTmul T σ W t s) =
      extendTmul T σ ⟨W.1 ⊓ V, fun _ hx => ⟨W.2 hx, h hx⟩⟩ t
        (R.obj.map (homOfLE inf_le_left).op s * R.obj.map (homOfLE inf_le_right).op r) := by
  let hΘ := isLocalAlong_scalarTensor T σ
  let F := SheafOfModules.restrictScalars σ
  let N := SheafOfModules.unit R
  let E := F.obj ((extendFromOpen V R).obj N)
  let W' : Nhds f U := ⟨W.1 ⊓ V, fun _ hx => ⟨W.2 hx, h hx⟩⟩
  let η : ringModule σ ⟶ E := F.map ((extendFromOpenUnit V R).app N)
  let μ : E ⟶ E := F.map (sectionMul (M := N) r)
  have hη : ∀ (V' : Nhds f U) (s' : (ringModule σ).val.obj (op V'.1)),
      T.tensorMapApp η.val U (T.tmul V' t s') = T.tmul V' t (η.val.app (op V'.1) s') :=
    fun V' s' => T.tensorMapApp_tmul η.val V' t s'
  have hμ : ∀ (V' : Nhds f U) (s' : E.val.obj (op V'.1)),
      T.tensorMapApp μ.val U (T.tmul V' t s') = T.tmul V' t (μ.val.app (op V'.1) s') :=
    fun V' s' => T.tensorMapApp_tmul μ.val V' t s'
  have hmap : ∀ {D D' D'' : Opens Y} (i : D' ≤ D) (j : D'' ≤ D') (q : R.obj.obj (op D)),
      R.obj.map (homOfLE j).op (R.obj.map (homOfLE i).op q) =
        R.obj.map (homOfLE (j.trans i)).op q := fun i j q =>
    (ConcreteCategory.congr_hom (R.obj.map_comp (homOfLE i).op (homOfLE j).op) q).symm
  refine (hΘ.unitEquiv h N).injective ?_
  refine (hΘ.unitEquiv_sectionEval h (M := N) r _).trans ?_
  change (T.sheafTensorOnSheaves.map μ).val.app (op U)
      ((T.sheafTensorOnSheaves.map η).val.app (op U) (T.tensorSection _ U _)) =
    (T.sheafTensorOnSheaves.map η).val.app (op U) (T.tensorSection _ U _)
  refine ((congrArg _ (T.sheafTensor_map_tensorSection η _)).trans
    (T.sheafTensor_map_tensorSection μ _)).trans ?_
  refine Eq.trans ?_ (T.sheafTensor_map_tensorSection η _).symm
  refine congrArg (T.tensorSection _ U) ?_
  refine (congrArg (T.tensorMapApp μ.val U) (hη W s)).trans ((hμ W _).trans ?_)
  refine Eq.trans ?_ (hη W' _).symm
  refine (T.tmul_map (M := E.val) W (V' := W') (homOfLE inf_le_left) t _).symm.trans ?_
  refine congrArg (T.tmul (M := E.val) W' t) ?_
  change R.obj.map (homOfLE (inf_le_inf_left V inf_le_left : V ⊓ (W.1 ⊓ V) ≤ V ⊓ W.1)).op
      (R.obj.map (homOfLE inf_le_right).op s * R.obj.map (homOfLE inf_le_left).op r) =
    R.obj.map (homOfLE inf_le_right).op
      (R.obj.map (homOfLE inf_le_left).op s * R.obj.map (homOfLE inf_le_right).op r)
  rw [map_mul, map_mul, hmap, hmap, hmap, hmap]

end Sheaf

attribute [local instance] sectionsAlgebra

section Field

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

/-- The pullback `O_X ⊗_{f⁻¹O_Y} f⁻¹D_Y`, on which `O_X` acts from the left on the first factor and
`D_Y` from the right on the second. -/
abbrev pullbackOperators :
    RelativeBimodule f.left.base X.left.ringCatSheaf.obj (differentialOperatorSheaf Y).obj :=
  extendRight (structureBimodule f) (structureToDifferentialOperatorSheaf Y)

/-- The transfer bimodule with the functions on `X` acting from the left. -/
abbrev transferOverFunctions :
    RelativeBimodule f.left.base X.left.ringCatSheaf.obj (differentialOperatorSheaf Y).obj :=
  restrictLeft (structureToDifferentialOperatorSheaf X).hom (transferBimodule f)

/-- The transfer bimodule as a sheaf of modules over the functions on `X`. -/
abbrev transferSheaf : SheafOfModules.{u} X.left.ringCatSheaf :=
  ⟨(transferOverFunctions f).carrier, functionSetting_isSheaf f⟩

/-- The operators on `Y` as a sheaf of modules over the functions on `Y`. -/
abbrev operatorModule (Y : Over (Spec (CommRingCat.of k))) :
    SheafOfModules.{u} Y.left.ringCatSheaf :=
  ringModule (structureToDifferentialOperatorSheaf Y)

/-- An operator on `Y` followed by the pullback of functions and multiplication by a function. -/
def operatorPairing {U : X.left.Opens} (W : Nhds f.left.base U) :
    Γ(X.left, U) →+ differentialOperatorsOn Y W.1 →+ (functionSetting f).operators U :=
  AddMonoidHom.mk' (fun a => (transferLeftAction f U (mulOn X U a)).comp
      (AddMonoidHom.mk' (fun P => transferPrecompose f W.2 P (pullbackOperator f U)) fun P Q =>
        transferPrecompose_add W.2 P Q _))
    fun a b => AddMonoidHom.ext fun P =>
      DFunLike.congr_fun (((transferLeftAction f U).comp (mulOn X U)).map_add a b)
        (transferPrecompose f W.2 P (pullbackOperator f U))

variable {U : X.left.Opens} (W W' : Nhds f.left.base U)

/-- The pairing is linear over the functions on `X`. -/
theorem operatorPairing_mul (s a : Γ(X.left, U)) (P : differentialOperatorsOn Y W.1) :
    operatorPairing f W (s * a) P =
      transferLeftAction f U (mulOn X U s) (operatorPairing f W a P) :=
  (congrArg (fun Q => transferLeftAction f U Q (transferPrecompose f W.2 P (pullbackOperator f U)))
    (map_mul (mulOn X U) s a)).trans (transferLeftAction_mul _ _ _)

/-- The pairing is balanced over the functions on `Y`. -/
theorem operatorPairing_pullback (r : Γ(Y.left, W.1)) (a : Γ(X.left, U))
    (P : differentialOperatorsOn Y W.1) :
    operatorPairing f W (pullbackSections f W.2 r * a) P =
      operatorPairing f W a (mulOn Y W.1 r * P) := by
  have h : transferPrecompose f W.2 (mulOn Y W.1 r * P) (pullbackOperator f U) =
      transferLeftAction f U (mulOn X U (pullbackSections f W.2 r))
        (transferPrecompose f W.2 P (pullbackOperator f U)) :=
    (transferPrecompose_mul f W.2 _ P _).trans
      ((congrArg (transferPrecompose f W.2 P)
        (transferPrecompose_mulOn_pullbackOperator f W.2 r)).trans
          (transferPrecompose_transferLeftAction W.2 P _ _))
  refine (congrArg (fun b => operatorPairing f W b P) (mul_comm _ a)).trans ?_
  exact (operatorPairing_mul f W a _ P).trans
    (congrArg (transferLeftAction f U (mulOn X U a)) h.symm)

/-- The pairing with an operator is that with its restriction. -/
theorem operatorPairing_restrictOperators (j : W'.1 ⟶ W.1) (a : Γ(X.left, U))
    (P : differentialOperatorsOn Y W.1) :
    operatorPairing f W a P = operatorPairing f W' a (restrictOperators Y j.le P) :=
  congrArg (transferLeftAction f U (mulOn X U a))
    ((transferBimodule f).act_map_right j W'.2 P (pullbackOperator f U)).symm

/-- The pairing commutes with restriction on `X`. -/
theorem restrict_operatorPairing {U' : X.left.Opens} (i : U' ⟶ U) (a : Γ(X.left, U))
    (P : differentialOperatorsOn Y W.1) :
    (functionSetting f).restrict i.le (operatorPairing f W a P) =
      operatorPairing f (nhdsMap i W) (restrictSections X i.le a) P :=
  OperatorSetting.operators_ext fun p _ => congrArg (fun b : Γ(X.left, p.1.2) => b * _)
    (restrictSections_restrictSections X i.le p.2.1 a).symm

/-- The pairing is linear over the operators on `Y`. -/
theorem operatorPairing_mul_right {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V) (a : Γ(X.left, U))
    (P : differentialOperatorsOn Y W.1) (Q : differentialOperatorsOn Y V) :
    operatorPairing f ⟨W.1 ⊓ V, fun _ hx => ⟨W.2 hx, h hx⟩⟩ a
        (restrictOperators Y inf_le_left P * restrictOperators Y inf_le_right Q) =
      transferPrecompose f h Q (operatorPairing f W a P) := by
  have h' : U ≤ f.left ⁻¹ᵁ (W.1 ⊓ V) := fun _ hx => ⟨W.2 hx, h hx⟩
  refine Eq.trans (congrArg (transferLeftAction f U (mulOn X U a)) ?_)
    (transferPrecompose_transferLeftAction h Q _ _).symm
  refine (transferPrecompose_mul f h' _ _ _).trans ?_
  refine ((transferBimodule f).act_map_right (homOfLE inf_le_right) h' Q _).trans ?_
  exact congrArg (transferPrecompose f h Q)
    ((transferBimodule f).act_map_right (homOfLE inf_le_left) h' P (pullbackOperator f U))

/-- The map from `O_X ⊗_{f⁻¹O_Y} f⁻¹D_Y` to the transfer bimodule given by the pairing. -/
def pullbackToTransfer :
    (structureBimodule f).sheafTensorOnSheaves.obj (operatorModule Y) ⟶ transferSheaf f :=
  (structureBimodule f).sheafTensorDesc (operatorModule Y) (N := transferSheaf f)
    (fun _ W => operatorPairing f W)
    (fun _ W s a P => operatorPairing_mul f W s a P)
    (fun _ W r a P => operatorPairing_pullback f W r a P)
    (fun _ W W' j a P => operatorPairing_restrictOperators f W W' j a P)
    (fun _ _ i W a P => restrict_operatorPairing f W i a P)

/-- Its value on `a ⊗ P`. -/
theorem pullbackToTransfer_extendTmul (a : Γ(X.left, U)) (P : differentialOperatorsOn Y W.1) :
    (pullbackToTransfer f).val.app (op U) (extendTmul (structureBimodule f)
        (structureToDifferentialOperatorSheaf Y) W a P) = operatorPairing f W a P := by
  exact (structureBimodule f).sheafTensorDesc_tmul _ _ _ _ _ _ _ _ _

/-- The map is linear over the operators on `Y`. -/
theorem pullbackToTransfer_act {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (Q : differentialOperatorsOn Y V) (t : (pullbackOperators f).carrier.obj (op U)) :
    (pullbackToTransfer f).val.app (op U) ((pullbackOperators f).act h (MulOpposite.op Q) t) =
      (transferOverFunctions f).act h (MulOpposite.op Q)
        ((pullbackToTransfer f).val.app (op U) t) := by
  let G := pullbackToTransfer f
  let T := structureBimodule f
  refine T.sheafTensor_hom_ext_sections (M := operatorModule Y) (N := transferSheaf f) (U := U)
    (fun U' i => (G.val.app (op U')).hom.toAddMonoidHom.comp
      ((pullbackOperators f).act (i.trans h) (MulOpposite.op Q)).toAddMonoidHom)
    (fun U' i => ((transferOverFunctions f).act (i.trans h) (MulOpposite.op Q)).toAddMonoidHom.comp
      (G.val.app (op U')).hom.toAddMonoidHom) (fun U' U'' i j y => ?_) (fun U' U'' i j y => ?_)
    (fun U' i W a P => ?_) t
  · refine (PresheafOfModules.naturality_apply G.val (homOfLE j).op _).symm.trans ?_
    exact congrArg (G.val.app (op U''))
      ((pullbackOperators f).act_map_left (homOfLE j) (i.trans h) Q y)
  · refine ((transferOverFunctions f).act_map_left (homOfLE j) (i.trans h) Q _).trans ?_
    exact congrArg ((transferOverFunctions f).act ((j.trans i).trans h) (MulOpposite.op Q))
      (PresheafOfModules.naturality_apply G.val (homOfLE j).op y).symm
  · refine (congrArg (G.val.app (op U')) (extendRight_act_tmul T
      (structureToDifferentialOperatorSheaf Y) (i.trans h) Q W a P)).trans ?_
    refine (pullbackToTransfer_extendTmul f _ a _).trans
      ((operatorPairing_mul_right f W (i.trans h) a P Q).trans ?_)
    exact congrArg ((transferOverFunctions f).act (i.trans h) (MulOpposite.op Q))
      (pullbackToTransfer_extendTmul f W a P).symm

end Field

section Coordinates

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  {V : Y.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
  (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) {W : X.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V)

/-- **Vector fields on `X` act on the operators `a ⊗ P` by the Leibniz rule and the chain rule.** -/
theorem transferLeftAction_operatorPairing {v : differentialOperatorsOn X W}
    (hv : IsVectorField v) (a : Γ(X.left, W)) (P : differentialOperatorsOn Y V) :
    transferLeftAction f W v (operatorPairing f ⟨V, h⟩ a P) =
      operatorPairing f ⟨V, h⟩ (v.1 ⟨W, le_rfl⟩ a) P +
        ∑ l, operatorPairing f ⟨V, h⟩ (a * v.1 ⟨W, le_rfl⟩ (pullbackSections f h (c.coord l)))
          ((differentialFrameOn Y hV c).op l * P) := by
  let θ := pullbackOperator f W
  have e : transferLeftAction f W v (transferPrecompose f h P θ) =
      ∑ l, transferLeftAction f W
        (mulOn X W (v.1 ⟨W, le_rfl⟩ (pullbackSections f h (c.coord l))))
        (transferPrecompose f h ((differentialFrameOn Y hV c).op l * P) θ) := by
    refine (transferPrecompose_transferLeftAction h P v θ).symm.trans ?_
    rw [transferLeftAction_pullbackOperator_eq_sum f hV c h hv, map_sum]
    refine Finset.sum_congr rfl fun l _ => (transferPrecompose_transferLeftAction h P _ _).trans ?_
    exact congrArg _ (transferPrecompose_mul f h _ P θ).symm
  refine (transferLeftAction_mul v (mulOn X W a) _).symm.trans ?_
  refine (congrArg (fun Q => transferLeftAction f W Q (transferPrecompose f h P θ))
    (hv.mul_mulOn a)).trans ?_
  refine (DFunLike.congr_fun (map_add (transferLeftAction f W) _ _) _).trans ?_
  refine congrArg (operatorPairing f ⟨V, h⟩ (v.1 ⟨W, le_rfl⟩ a) P + ·)
    ((transferLeftAction_mul (mulOn X W a) v (transferPrecompose f h P θ)).trans ?_)
  refine (congrArg (transferLeftAction f W (mulOn X W a)) e).trans ?_
  refine (map_sum (transferLeftAction f W (mulOn X W a)) _ _).trans ?_
  exact Finset.sum_congr rfl fun l _ => (operatorPairing_mul f ⟨V, h⟩ a _ _).symm

/-- The section `∑ bₘ ⊗ ∂ᵐ` of a polynomial with coefficients on `W`. -/
def coordinateTensor : MvPolynomial (Fin n) Γ(X.left, W) →+
    (structureBimodule f).TensorObj (operatorModule Y).val W :=
  (Finsupp.liftAddHom fun m => AddMonoidHom.mk'
    (fun b => (structureBimodule f).tmul (M := (operatorModule Y).val) ⟨V, h⟩ b
      ((differentialFrameOn Y hV c).opMonomial m))
    fun b b' => (structureBimodule f).add_tmul (M := (operatorModule Y).val) ⟨V, h⟩ b b' _).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- The section of a monomial `b xᵐ` is `b ⊗ ∂ᵐ`. -/
theorem coordinateTensor_monomial (m : Fin n →₀ ℕ) (b : Γ(X.left, W)) :
    coordinateTensor f hV c h (monomial m b) =
      (structureBimodule f).tmul (M := (operatorModule Y).val) ⟨V, h⟩ b
        ((differentialFrameOn Y hV c).opMonomial m) :=
  Finsupp.liftAddHom_apply_single _ m b

/-- Every `b ⊗ P` over the chart is of this form. -/
theorem exists_coordinateTensor_eq_tmul (b : Γ(X.left, W)) (P : differentialOperatorsOn Y V) :
    ∃ p, coordinateTensor f hV c h p =
      (structureBimodule f).tmul (M := (operatorModule Y).val) ⟨V, h⟩ b P := by
  obtain ⟨q, rfl⟩ := (differentialFrameOn Y hV c).nf.surjective P
  induction q using MvPolynomial.induction_on' with
  | monomial m g =>
    refine ⟨monomial m (pullSection f h g * b), (coordinateTensor_monomial f hV c h _ _).trans ?_⟩
    rw [DifferentialFrame.nf_monomial, coe_differentialFrameOn_coeff]
    exact (structureBimodule f).act_tmul (M := (operatorModule Y).val) ⟨V, h⟩ g b _
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', (map_add _ p' q').trans ((congrArg₂ (· + ·) hp' hq').trans ?_)⟩
    rw [map_add]
    exact ((structureBimodule f).tmul_add (M := (operatorModule Y).val) ⟨V, h⟩ b _ _).symm

/-- The map to the transfer bimodule takes these sections to those of the same coordinates. -/
theorem pullbackToTransfer_coordinateTensor (p : MvPolynomial (Fin n) Γ(X.left, W)) :
    (pullbackToTransfer f).val.app (op W)
        ((structureBimodule f).tensorSection (operatorModule Y) W (coordinateTensor f hV c h p)) =
      transferSection f hV c W h p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m b =>
    rw [coordinateTensor_monomial, transferSection_monomial]
    exact (structureBimodule f).sheafTensorDesc_tmul _ _ _ _ _ _ _ _ _
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hp hq

end Coordinates

section Smooth

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

/-- Over small charts around a point the sections of the presheaf `O_X ⊗ f⁻¹D_Y` are the sections
`∑ bₘ ⊗ ∂ᵐ`. -/
theorem exists_coordinateTensor_eq_restrict {U : X.left.Opens} {x : X.left} (hx : x ∈ U)
    (z : (structureBimodule f).TensorObj (operatorModule Y).val U) :
    ∃ V₀ : Y.left.Opens, f.left x ∈ V₀ ∧ ∀ ⦃V : Y.left.Opens⦄ (hV : IsAffineOpen V) (n : ℕ)
      (c : CoordinateSystem k Γ(Y.left, V) (Fin n)), V ≤ V₀ → ∀ ⦃W : X.left.Opens⦄ (i : W ⟶ U)
        (h : W ≤ f.left ⁻¹ᵁ V), ∃ p, coordinateTensor f hV c h p =
          (structureBimodule f).restrict i z := by
  induction z using tensorObj_induction with
  | tmul V₀ b P =>
    refine ⟨V₀.1, V₀.2 hx, fun V hV n c hle W i h => ?_⟩
    obtain ⟨p, hp⟩ := exists_coordinateTensor_eq_tmul f hV c h (restrictSections X i.le b)
      (restrictOperators Y hle P)
    refine ⟨p, hp.trans (Eq.trans ?_
      ((structureBimodule f).restrict_tmul (M := (operatorModule Y).val) i V₀ b P).symm)⟩
    exact (structureBimodule f).tmul_map (M := (operatorModule Y).val) (nhdsMap i V₀)
      (V' := ⟨V, h⟩) (homOfLE hle) _ P
  | zero => exact ⟨⊤, trivial, fun V hV n c _ W i h => ⟨0, by rw [map_zero, map_zero]⟩⟩
  | add y z hy hz =>
    obtain ⟨V₁, hV₁, h₁⟩ := hy
    obtain ⟨V₂, hV₂, h₂⟩ := hz
    refine ⟨V₁ ⊓ V₂, ⟨hV₁, hV₂⟩, fun V hV n c hle W i h => ?_⟩
    obtain ⟨p, hp⟩ := h₁ hV n c (hle.trans inf_le_left) i h
    obtain ⟨q, hq⟩ := h₂ hV n c (hle.trans inf_le_right) i h
    exact ⟨p + q, by rw [map_add, map_add, hp, hq]⟩

variable [Smooth Y.hom]

/-- The map from `O_X ⊗_{f⁻¹O_Y} f⁻¹D_Y` to the transfer bimodule is bijective on stalks. -/
theorem isIso_pullbackToTransfer : IsIso (pullbackToTransfer f) := by
  let T := structureBimodule f
  let M := operatorModule Y
  let P := T.sheafTensorOnSheaves.obj M
  let G : P ⟶ transferSheaf f := pullbackToTransfer f
  refine SheafOfModules.isIso_of_stalkAb G fun x => (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun t => ?_⟩
  · obtain ⟨U, hxU, y, rfl⟩ := SheafOfModules.exists_stalkGerm_eq t
    rw [SheafOfModules.stalkAb_map_stalkGerm] at ht
    obtain ⟨U₁, hxU₁, i₁, j₁, e⟩ := TopCat.Presheaf.germ_eq (transferSheaf f).val.presheaf x hxU hxU
      (G.val.app (op U) y) 0 (ht.trans (map_zero _).symm)
    rw [map_zero] at e
    obtain ⟨U₂, i₂, ⟨z, hz⟩, hxU₂⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X.left)
      (toSheafify (Opens.grothendieckTopology X.left) (T.tensorObj M.val).presheaf) (U := op U) y x
      hxU
    obtain ⟨V₀, hxV₀, hV₀⟩ := exists_coordinateTensor_eq_restrict f hxU₂ z
    obtain ⟨V, hxV, hle, hV, n, ⟨c⟩⟩ := exists_coordinateSystem_le hxV₀
    obtain ⟨W, hW, hxW, hWle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
      (U := U₁ ⊓ U₂ ⊓ f.left ⁻¹ᵁ V) (x := x) ⟨⟨hxU₁, hxU₂⟩, hxV⟩
    have h₁ : W ≤ U₁ := hWle.trans (inf_le_left.trans inf_le_left)
    have h₂ : W ≤ U₂ := hWle.trans (inf_le_left.trans inf_le_right)
    obtain ⟨p, hp⟩ := hV₀ hV n c hle (homOfLE h₂) (hWle.trans inf_le_right)
    let i : W ⟶ U := homOfLE (h₂.trans i₂.le)
    have hy : P.val.map i.op y =
        T.tensorSection M W (coordinateTensor f hV c (hWle.trans inf_le_right) p) := by
      refine (P.val.map_comp_apply i₂.op (homOfLE h₂).op y).trans ?_
      refine (congrArg (P.val.map (homOfLE h₂).op) hz.symm).trans ?_
      exact (T.map_tensorSection M (homOfLE h₂) z).trans (congrArg (T.tensorSection M W) hp.symm)
    have hp₀ : transferSection f hV c W (hWle.trans inf_le_right) p = 0 := by
      refine (pullbackToTransfer_coordinateTensor f hV c _ p).symm.trans ?_
      refine (congrArg (G.val.app (op W)) hy.symm).trans
        ((PresheafOfModules.naturality_apply G.val i.op y).trans ?_)
      refine ((transferSheaf f).val.map_comp_apply i₁.op (homOfLE h₁).op _).trans ?_
      exact (congrArg ((transferSheaf f).val.map (homOfLE h₁).op) e).trans (map_zero _)
    rw [(transferSection_bijective f hV c _ hW.isCompact).1 (hp₀.trans (map_zero _).symm),
      map_zero, map_zero] at hy
    refine (TopCat.Presheaf.germ_res_apply P.val.presheaf i x hxW y).symm.trans ?_
    exact (congrArg (SheafOfModules.stalkGerm P W x hxW) hy).trans (map_zero _)
  · obtain ⟨U, hxU, φ, rfl⟩ := SheafOfModules.exists_stalkGerm_eq t
    obtain ⟨V, hxV, hV, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Y) (f.left x)
    obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
      (U := U ⊓ f.left ⁻¹ᵁ V) (x := x) ⟨hxU, hxV⟩
    obtain ⟨p, hp⟩ := (transferSection_bijective f hV c (hle.trans inf_le_right) hW.isCompact).2
      ((functionSetting f).restrict (hle.trans inf_le_left) φ)
    refine ⟨SheafOfModules.stalkGerm P W x hxW (T.tensorSection M W
      (coordinateTensor f hV c (hle.trans inf_le_right) p)), ?_⟩
    refine (SheafOfModules.stalkAb_map_stalkGerm G W x hxW _).trans ?_
    refine (congrArg (SheafOfModules.stalkGerm (transferSheaf f) W x hxW)
      ((pullbackToTransfer_coordinateTensor f hV c _ p).trans hp)).trans ?_
    exact TopCat.Presheaf.germ_res_apply (transferSheaf f).val.presheaf
      (homOfLE (hle.trans inf_le_left)) x hxW φ

/-- **The transfer bimodule is `O_X ⊗_{f⁻¹O_Y} f⁻¹D_Y`** for smooth `Y`, as a bimodule over the
functions on `X` and the operators on `Y`. -/
def transferIsoOn : RelativeBimodule.IsoOn (pullbackOperators f) (transferOverFunctions f) ⊤ :=
  let G := pullbackToTransfer f
  have := isIso_pullbackToTransfer f
  { app := fun U _ => AddEquiv.ofBijective (G.val.app (op U)).hom.toAddMonoidHom
      (ConcreteCategory.bijective_of_isIso ((SheafOfModules.evaluation _ (op U)).map G))
    app_res := fun i _ t => PresheafOfModules.naturality_apply G.val i.op t
    app_smul := fun {U} _ s t => (G.val.app (op U)).hom.map_smul s t
    app_act := fun _ _ h Q t => pullbackToTransfer_act f h Q t }

/-- The isomorphism takes `a ⊗ P` to the operator `P` followed by the pullback of functions and
multiplication by `a`. -/
theorem transferIsoOn_app_extendTmul {U : X.left.Opens} (W : Nhds f.left.base U) (a : Γ(X.left, U))
    (P : differentialOperatorsOn Y W.1) :
    (transferIsoOn f).app U le_top (extendTmul (structureBimodule f)
        (structureToDifferentialOperatorSheaf Y) W a P) =
      transferLeftAction f U (mulOn X U a)
        (transferPrecompose f W.2 P (pullbackOperator f U)) :=
  pullbackToTransfer_extendTmul f W a P

/-- As a module over the functions on `X` the transfer bimodule is the inverse image of the module
of operators on `Y`. -/
theorem nonempty_iso_pullback :
    Nonempty ((Scheme.Modules.pullback f.left).obj
      ((forgetAction Y).obj (SheafOfModules.unit (differentialOperatorSheaf Y))) ≅
        transferSheaf f) :=
  ⟨((pullbackSheafTensorIso f).app (operatorModule Y)).symm ≪≫
    @asIso _ _ _ _ (pullbackToTransfer f) (isIso_pullbackToTransfer f)⟩

end Smooth

end FurtherNotions

end
