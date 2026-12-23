import Canon.ClassicalLanglands.DModule.OperatorSettings
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame
import Canon.Lemmas.LanglandsSatake.DiscreteImage.Points

/-!
# Operators between top forms of discrete sets of rational points

For a map `f : ∐_A Spec k ⟶ ∐_B Spec k` a differential operator `f⁻¹ω → ω` on an open is a family
of scalars indexed by the points of the open; the pullback of functions gives the family of ones.

## Main results

* `LanglandsSatake.DiscreteImage.formOperators_ext`
* `LanglandsSatake.DiscreteImage.formPullback`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake.DiscreteImage

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k]

section Forms

variable {Y : Type u}

/-- The value of a form of dimension zero, a function. -/
def formValue {U : (discretePoints k Y).left.Opens} (η : TopForm (discretePoints k Y) U) :
    Γ((discretePoints k Y).left, U) :=
  η.eval 0 ⟨U, le_inf le_rfl (le_top.trans dimensionLocus_zero_discretePoints.ge)⟩ Fin.elim0

/-- The form of dimension zero with value one. -/
def oneForm (U : (discretePoints k Y).left.Opens) : TopForm (discretePoints k Y) U :=
  ⟨fun i => match i with
    | ⟨0, _⟩ => AlternatingMap.constLinearEquivOfIsEmpty 1
    | ⟨_ + 1, _⟩ => 0,
  fun n W W' h v => by
    cases n with
    | zero => exact map_one _
    | succ n => exact map_zero _⟩

theorem formValue_oneForm (U : (discretePoints k Y).left.Opens) :
    formValue (oneForm (k := k) U) = 1 :=
  rfl

theorem formValue_restrict {U U' : (discretePoints k Y).left.Opens} (h : U' ≤ U)
    (η : TopForm (discretePoints k Y) U) :
    formValue (TopForm.restrict h η) = restrictSections _ h (formValue η) := by
  have hd : (⊤ : (discretePoints k Y).left.Opens) ≤ dimensionLocus (discretePoints k Y) 0 :=
    dimensionLocus_zero_discretePoints.ge
  refine Eq.trans ?_ (η.restrict_eval (W := ⟨U, le_inf le_rfl (le_top.trans hd)⟩)
    (W' := ⟨U', le_inf h (le_top.trans hd)⟩) h Fin.elim0).symm
  exact congrArg (η.eval 0 ⟨U', le_inf h (le_top.trans hd)⟩) (funext fun i => i.elim0)

theorem formValue_smul {U : (discretePoints k Y).left.Opens} (c : Γ((discretePoints k Y).left, U))
    (η : TopForm (discretePoints k Y) U) : formValue (c • η) = c * formValue η :=
  (eval_formSMul c η 0 ⟨U, le_inf le_rfl (le_top.trans dimensionLocus_zero_discretePoints.ge)⟩
    Fin.elim0).trans (congrArg (· * formValue η) (restrictSections_self _ U c))

/-- A form is determined by its value. -/
theorem formValue_injective [Smooth (discretePoints k Y).hom]
    (U : (discretePoints k Y).left.Opens) :
    Function.Injective (formValue (k := k) (Y := Y) (U := U)) := fun η θ h => by
  refine TopForm.ext fun n W v => ?_
  have hd : (⊤ : (discretePoints k Y).left.Opens) ≤ dimensionLocus (discretePoints k Y) 0 :=
    dimensionLocus_zero_discretePoints.ge
  have hW : W.1 ≤ U := W.2.trans inf_le_left
  by_cases hn : n = 0
  · subst hn
    have key : ∀ ζ : TopForm (discretePoints k Y) U, ζ.eval 0 W v =
        restrictSections (discretePoints k Y) hW (formValue ζ) := fun ζ =>
      ((ζ.restrict_eval (W := ⟨U, le_inf le_rfl (le_top.trans hd)⟩) (W' := W) hW Fin.elim0).trans
        (congrArg (ζ.eval 0 W) (funext fun i => i.elim0))).symm
    rw [key, key, h]
  · refine sections_ext fun y hy => ?_
    have h₁ : pointAt (k := k) y ∈ dimensionLocus (discretePoints k Y) n :=
      (W.2 (component_le_iff_mem.1 hy)).2
    exact absurd (dimensionLocus_unique h₁ (hd trivial)) hn

/-- A form is the multiple of the form one by its value. -/
theorem eq_smul_oneForm [Smooth (discretePoints k Y).hom] {U : (discretePoints k Y).left.Opens}
    (η : TopForm (discretePoints k Y) U) : η = formValue η • oneForm U :=
  formValue_injective U (by rw [formValue_smul, formValue_oneForm, mul_one])

theorem formValue_add {U : (discretePoints k Y).left.Opens}
    (η θ : TopForm (discretePoints k Y) U) : formValue (η + θ) = formValue η + formValue θ :=
  eval_add η θ _ _ _

theorem formValue_base_smul {U : (discretePoints k Y).left.Opens} (c : k)
    (η : TopForm (discretePoints k Y) U) : formValue (c • η) = c • formValue η := by
  rw [Algebra.smul_def c (formValue η), smul_eq_algebraMap_smul]
  exact formValue_smul _ η

end Forms

section Map

variable {A B : Type u} (f : discretePoints k A ⟶ discretePoints k B)

/-- The map of index sets of a map of discrete sets of rational points. -/
def pointMap (a : A) : B :=
  (exists_eq_pointAt (f.left.base (pointAt a))).choose

theorem base_pointAt (a : A) : f.left.base (pointAt a) = pointAt (pointMap f a) :=
  (exists_eq_pointAt (f.left.base (pointAt a))).choose_spec

theorem pointAt_injective {Y : Type u} : Function.Injective (pointAt (k := k) (Y := Y)) :=
  fun _ y' h => (component_le_component_iff k).1
    (component_le_iff_mem.2 (h ▸ pointAt_mem y'))

theorem pointMap_eq {a : A} {b : B} (h : f.left.base (pointAt a) = pointAt b) : pointMap f a = b :=
  pointAt_injective ((base_pointAt f a).symm.trans h)

/-- The point of the target of a point in a preimage lies in the open. -/
theorem component_pointMap_le {V : (discretePoints k B).left.Opens} {a : A}
    (h : component k a ≤ f.left ⁻¹ᵁ V) : component k (pointMap f a) ≤ V :=
  component_le_iff_mem.2 (base_pointAt f a ▸ h (pointAt_mem a))

/-- A point lies in the preimage of the open of its image. -/
theorem component_le_preimage (a : A) :
    component k a ≤ f.left ⁻¹ᵁ component k (pointMap f a) :=
  component_le_iff_mem.2 <| show f.left.base (pointAt a) ∈ component k (pointMap f a) from
    (base_pointAt f a).symm ▸ pointAt_mem _

/-- The index of the pair of a point and its image. -/
abbrev pointIndex {U : (discretePoints k A).left.Opens} (a : PointsIn k U) :
    OperatorIndex f.left.base U :=
  ⟨(component k (pointMap f a.1), component k a.1), a.2, component_le_preimage f a.1⟩

/-- The scalar of a function on a point. -/
def pointScalar {Y : Type u} (y : Y) :
    Γ((discretePoints k Y).left, component k y) ≃ k :=
  (Equiv.ofBijective _ (algebraMap_component_bijective k y)).symm

theorem algebraMap_pointScalar {Y : Type u} (y : Y)
    (s : Γ((discretePoints k Y).left, component k y)) :
    algebraMap k _ (pointScalar y s) = s :=
  (Equiv.ofBijective _ (algebraMap_component_bijective k y)).apply_symm_apply s

theorem pointScalar_algebraMap {Y : Type u} (y : Y) (c : k) :
    pointScalar y (algebraMap k Γ((discretePoints k Y).left, component k y) c) = c :=
  (Equiv.ofBijective _ (algebraMap_component_bijective k y)).symm_apply_apply c

/-- The scalar of an operator `f⁻¹ω → ω` at a point: the value of the image of the form one. -/
def formScalar {U : (discretePoints k A).left.Opens} (φ : (formSetting f).operators U)
    (a : PointsIn k U) : k :=
  pointScalar a.1 (formValue (φ.1 (pointIndex f a) (oneForm _)))

variable [Smooth (discretePoints k A).hom] [Smooth (discretePoints k B).hom]

/-- **An operator `f⁻¹ω → ω` is the family of its scalars at the points.** -/
theorem formOperators_ext {U : (discretePoints k A).left.Opens}
    {φ ψ : (formSetting f).operators U} (h : formScalar f φ = formScalar f ψ) : φ = ψ := by
  refine OperatorSetting.operators_ext fun p η => formValue_injective _ (sections_ext fun a ha => ?_)
  have hb : component k (pointMap f a) ≤ p.1.1 := component_pointMap_le f (ha.trans p.2.2)
  have key : ∀ χ : (formSetting f).operators U,
      restrictSections _ ha (formValue (χ.1 p η)) =
        algebraMap k _ (formScalar f χ ⟨a, ha.trans p.2.1⟩ *
          pointScalar _ (formValue (TopForm.restrict hb η))) := fun χ => by
    refine (formValue_restrict ha (χ.1 p η)).symm.trans ?_
    refine (congrArg (formValue (k := k) (Y := A) (U := component k a))
      ((χ.2.1 p (pointIndex f ⟨a, ha.trans p.2.1⟩) hb ha η).trans
      (congrArg (χ.1 (pointIndex f ⟨a, ha.trans p.2.1⟩)) (a₂ := pointScalar _
        (formValue (TopForm.restrict hb η)) • oneForm (component k (pointMap f a))) ?_))).trans ?_
    · exact (eq_smul_oneForm (TopForm.restrict hb η)).trans
        ((congrArg (· • oneForm _) (algebraMap_pointScalar _ _).symm).trans
          (smul_eq_algebraMap_smul _ _ _).symm)
    · refine (congrArg (formValue (k := k) (Y := A) (U := component k a))
        ((χ.1 (pointIndex f ⟨a, ha.trans p.2.1⟩)).map_smul _ _)).trans ?_
      refine (formValue_base_smul _ _).trans ?_
      rw [Algebra.smul_def, map_mul, mul_comm]
      exact congrArg (· * _) (algebraMap_pointScalar _ _).symm
  rw [key, key, h]

/-- The pullback of forms of dimension zero, as pullback of their values. -/
def formPullback (U : (discretePoints k A).left.Opens) : (formSetting f).operators U :=
  ⟨fun p =>
    { toFun := fun η => pullbackSections f p.2.2 (formValue η) • oneForm p.1.2
      map_add' := fun (η θ : TopForm _ p.1.1) =>
        (congrArg (fun s => pullbackSections f p.2.2 s • oneForm p.1.2) (formValue_add η θ)).trans
          ((congrArg (· • oneForm p.1.2) (map_add _ _ _)).trans (add_smul _ _ _))
      map_smul' := fun c (η : TopForm _ p.1.1) =>
        (congrArg (fun s => pullbackSections f p.2.2 s • oneForm p.1.2)
          (formValue_base_smul c η)).trans
          ((congrArg (· • oneForm p.1.2) ((map_smul _ c _).trans (Algebra.smul_def c _))).trans
            ((mul_smul _ _ _).trans (smul_eq_algebraMap_smul _ _ _).symm)) },
    fun p q hV hU (η : TopForm _ p.1.1) => formValue_injective _ <| by
      change formValue (TopForm.restrict hU (pullbackSections f p.2.2 (formValue η) • oneForm _)) =
        formValue (pullbackSections f q.2.2 (formValue (TopForm.restrict hV η)) • oneForm _)
      rw [formValue_restrict, formValue_smul, formValue_smul, formValue_oneForm, formValue_oneForm,
        mul_one, mul_one, restrict_pullbackSections]
      exact (pullbackSections_restrict f q.2.2 hV (formValue η)).trans
        (congrArg _ (formValue_restrict hV η).symm),
    fun _ _ => ⟨⊤, trivial, 0, fun p _ => isOrderLE_zero_iff.2
      fun (c : Γ((discretePoints k B).left, p.1.1)) (η : TopForm _ p.1.1) =>
      formValue_injective _ <| by
      change formValue (pullbackSections f p.2.2 (formValue (c • η)) • oneForm p.1.2) =
        formValue (pullbackSections f p.2.2 c • pullbackSections f p.2.2 (formValue η) • oneForm p.1.2)
      simp only [formValue_smul, formValue_oneForm, map_mul, mul_one]⟩⟩

omit [Smooth (discretePoints k B).hom] in
/-- The scalars of the pullback are ones. -/
theorem formScalar_formPullback {U : (discretePoints k A).left.Opens} (a : PointsIn k U) :
    formScalar f (formPullback f U) a = 1 := by
  refine (congrArg (pointScalar a.1) (formValue_smul _ _)).trans ?_
  rw [formValue_oneForm, formValue_oneForm, mul_one, map_one,
    ← map_one (algebraMap k Γ((discretePoints k A).left, component k a.1)), pointScalar_algebraMap]

end Map

end LanglandsSatake.DiscreteImage
