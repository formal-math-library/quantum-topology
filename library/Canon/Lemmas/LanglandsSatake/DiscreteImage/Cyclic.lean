import Canon.ClassicalLanglands.DModule.Transfer
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.PushforwardModules
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.CyclicBimodule
import Canon.Lemmas.LanglandsSatake.DiscreteImage.Germs

/-!
# The transfer bimodule of a map of discrete sets of rational points

For a map `f : ∐_A Spec k ⟶ ∐_B Spec k` the transfer bimodule `D_{B←A}` is free of rank one on
the pullback of forms over `f⁻¹D = D_A`, so tensoring with it only changes the name of the ring.

## Main results

* `LanglandsSatake.DiscreteImage.isCyclicOn_transferBimoduleLeft`
* `LanglandsSatake.DiscreteImage.discreteSheafTensorIso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry ClassicalLanglands

namespace LanglandsSatake.DiscreteImage

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {A B : Type u}
  (f : discretePoints k A ⟶ discretePoints k B)
  [Smooth (discretePoints k A).hom] [Smooth (discretePoints k B).hom]

omit [CharZero k] in
/-- The scalar of the value of a multiple of a form. -/
theorem pointScalar_formValue_smul {Y : Type u} (y : Y) (c : k)
    (η : TopForm (discretePoints k Y) (component k y)) :
    pointScalar y (formValue (c • η)) = c * pointScalar y (formValue η) := by
  rw [formValue_base_smul, ← algebraMap_pointScalar y (formValue η), Algebra.smul_def, ← map_mul,
    pointScalar_algebraMap, pointScalar_algebraMap]

/-- The transpose of a constant is the constant. -/
theorem transpose_algebraMap {Y : Type u} [Smooth (discretePoints k Y).hom]
    {V : (discretePoints k Y).left.Opens} (c : k) (W : {W : (discretePoints k Y).left.Opens // W ≤ V})
    (η : TopForm (discretePoints k Y) W.1) :
    (transpose (discretePoints k Y) V (algebraMap k _ c)).unop.1 W η = c • η := by
  rw [AlgHom.commutes]
  rfl

/-- The transpose of an operator multiplies by its scalar on each point. -/
theorem transpose_component {Y : Type u} [Smooth (discretePoints k Y).hom]
    {V : (discretePoints k Y).left.Opens} (P : differentialOperatorsOn (discretePoints k Y) V)
    (a : PointsIn k V) (η : TopForm (discretePoints k Y) (component k a.1)) :
    (transpose (discretePoints k Y) V P).unop.1 ⟨component k a.1, a.2⟩ η =
      scalarsOn k V P a • η := by
  refine (LinearMap.congr_fun (transpose_restrict_apply a.2 P
    ⟨component k a.1, le_rfl⟩).symm η).trans ?_
  rw [restrictOperators_eq_algebraMap P a]
  exact transpose_algebraMap _ ⟨component k a.1, le_rfl⟩ η

omit [Smooth (discretePoints k B).hom] in
/-- Composing with the transpose of an operator afterwards multiplies the scalars by its own. -/
theorem formScalar_formPostcompose {U W : (discretePoints k A).left.Opens} (h : U ≤ W)
    (r : differentialOperatorsOn (discretePoints k A) W) (φ : (formSetting f).operators U)
    (a : PointsIn k U) :
    formScalar f (formPostcompose f (transposeOn h r) φ) a =
      scalarsOn k W r ⟨a.1, a.2.trans h⟩ * formScalar f φ a := by
  unfold formScalar
  refine (congrArg (fun η => pointScalar a.1 (formValue η))
    (transpose_component r ⟨a.1, a.2.trans h⟩ (φ.1 (pointIndex f a) (oneForm _)))).trans ?_
  exact pointScalar_formValue_smul a.1 _ _

omit [Smooth (discretePoints k A).hom] in
/-- Composing with the transpose of a constant first multiplies the scalars by it. -/
theorem formScalar_formPrecompose {U : (discretePoints k A).left.Opens}
    {V : (discretePoints k B).left.Opens} (h : U ≤ f.left ⁻¹ᵁ V) (c : k)
    (φ : (formSetting f).operators U) (a : PointsIn k U) :
    formScalar f (formPrecompose f h (algebraMap k _ c) φ) a = c * formScalar f φ a := by
  unfold formScalar
  let p := OperatorSetting.shrink h (pointIndex f a)
  refine (congrArg (fun η => pointScalar a.1 (formValue η))
    ((congrArg (φ.1 p) (transpose_algebraMap c ⟨component k (pointMap f a.1) ⊓ V, inf_le_right⟩
      (TopForm.restrict inf_le_left (oneForm _)))).trans
      (((φ.1 p).map_smul c _).trans (congrArg (c • ·)
        (OperatorSetting.apply_shrink φ h (pointIndex f a) (oneForm _) fun _ => rfl))))).trans ?_
  exact pointScalar_formValue_smul a.1 c _

/-- The germs of an operator act on an operator between forms through its scalars. -/
theorem formScalar_smul_discreteGerms {U : (discretePoints k A).left.Opens}
    (P : differentialOperatorsOn (discretePoints k A) U) (φ : (formSetting f).operators U)
    (a : PointsIn k U) :
    formScalar f ((formRelativeAction f).smul (U := U) (discreteGerms f U P) φ) a =
      scalarsOn k U P a * formScalar f φ a := by
  let c := scalarsOn k U P a
  have hV : component k a.1 ≤ f.left ⁻¹ᵁ (⊤ : (discretePoints k B).left.Opens) := fun _ _ => trivial
  have hgiven : IsGivenBy f.left.base (differentialOperatorSheaf (discretePoints k B)).obj
      (discreteGerms f U P).1 (component k a.1) (V := ⊤)
      (algebraMap k (differentialOperatorsOn (discretePoints k B) ⊤) c) :=
    ⟨a.2, hV, fun y hy => by
      obtain ⟨b, hb⟩ := exists_pointsIn hy
      rw [discreteGerms_apply, pointOf_eq (x := (⟨y, a.2 hy⟩ : U)) (a := a)
        (hb.trans (congrArg pointAt ((component_le_component_iff k).1 b.2)))]
      rfl⟩
  have hr := (formRelativeAction f).res_smul (discreteGerms f U P) φ
    (algebraMap k (differentialOperatorsOn (discretePoints k B) ⊤) c) (homOfLE a.2) hV hgiven
  exact (congrArg (fun ψ => formScalar f ψ ⟨a.1, le_rfl⟩) hr).trans
    (formScalar_formPrecompose f hV c _ ⟨a.1, le_rfl⟩)

/-- **`D_{B←A}` is free of rank one on the pullback of forms.** -/
theorem isCyclicOn_transferBimoduleLeft :
    (transferBimoduleLeft f).IsCyclicOn (discreteGermsHom f) (formPullback f) where
  res _ := OperatorSetting.operators_ext fun _ _ => rfl
  bijective U := by
    have hb : Function.Bijective fun P : differentialOperatorsOn (discretePoints k A) U =>
        (formRelativeAction f).smul (U := U) (discreteGerms f U P) (formPullback f U) := by
      have hs : ∀ P a, formScalar f ((formRelativeAction f).smul (U := U) (discreteGerms f U P)
          (formPullback f U)) a = scalarsOn k U P a := fun P a => by
        rw [formScalar_smul_discreteGerms, formScalar_formPullback, mul_one]
      refine ⟨fun P Q h => (scalarsOn_bijective U).1 (funext fun a => ?_), fun φ => ?_⟩
      · exact (hs P a).symm.trans ((congrArg (fun ψ => formScalar f ψ a) h).trans (hs Q a))
      · obtain ⟨P, hP⟩ := (scalarsOn_bijective U).2 (formScalar f φ)
        exact ⟨P, formOperators_ext f (funext fun a => (hs P a).trans (congrFun hP a))⟩
    exact (Function.Bijective.of_comp_iff _ (discreteGerms_bijective f U)).1 hb
  act {U W} h r := by
    refine formOperators_ext f (funext fun a => ?_)
    refine (formScalar_formPostcompose f h r (formPullback f U) a).trans ?_
    refine Eq.trans ?_ (congrArg (fun s => formScalar f ((formRelativeAction f).smul (U := U) s
      (formPullback f U)) a) (discreteGerms_restrict f h r))
    rw [formScalar_smul_discreteGerms]
    rfl

/-- `D_A`-modules as modules over `f⁻¹D_B`. -/
def toDiscreteGermModules : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k A)) ⥤
    SheafOfModules.{u} (inverseImageRing f.left.base
      (differentialOperatorSheaf (discretePoints k B)).obj) :=
  SheafOfModules.pushforward.{u} (F := 𝟭 _) (discreteGermsIso f).inv

/-- The two descriptions are inverse. -/
def toDiscreteGermModulesAdjunction : toDiscreteGermModules f ⊣
    SheafOfModules.pushforward.{u} (F := Opens.map (𝟙 (discretePoints k A).left.toTopCat))
      (J := Opens.grothendieckTopology (discretePoints k A).left.toTopCat)
      (K := Opens.grothendieckTopology (discretePoints k A).left.toTopCat) (discreteGermsHom f) :=
  pushforwardIsoAdjunction (discreteGermsIso f).symm

/-- **Tensoring with `D_{B←A}` reads a `D_A`-module as a module over `f⁻¹D_B`.** -/
def discreteSheafTensorIso :
    (transferBimoduleLeft f).sheafTensorOnSheaves ≅ toDiscreteGermModules f :=
  (isCyclicOn_transferBimoduleLeft f).sheafTensorIso (toDiscreteGermModulesAdjunction f)

end LanglandsSatake.DiscreteImage
