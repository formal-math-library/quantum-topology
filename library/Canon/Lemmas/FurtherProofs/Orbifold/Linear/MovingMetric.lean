/-
The linearised equation of anti-self-duality for the metrics of a smooth family on an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovingMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Change
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.FamilyDeformation

/-!
# The linearised equation for a family of metrics on an orbifold

Let the metrics of a smooth family be equal to the given one off a compact set, and let the
connections of a smooth family be equal to each other there.  Then the linearised equations with
gauge fixing differ by operators of first order whose coefficients are smooth families of fields
with compact support.  The symbols depend on the matrices of the metrics only.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isSmoothFamily_deformation`: the linearised equations
  carry smooth families to smooth families.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isFieldFamily_deformation`: the coefficients.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_contDiff_deformation`: the operators on forms of
  class `L²_1`.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (ImaginaryForm changeForm changeTerm changeTerm_eq_zero fieldMulL_eq_add
  imaginary imaginaryBracket imaginaryPart imaginarySymbol memLp_top_of_sub_const metricSymbol
  metricSymbol_one symbolMap toForm toForm_changeForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The components of a smooth family of one-forms for the metrics of a smooth family. -/
theorem MetricFrame.IsSmoothFamily.isSmoothFamily_components {n : ℕ} {T : MetricFrame I X n}
    {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {a : Λ → X → PiLp 2 fun _ : Fin n => V} (ha : F.forms.IsSmoothFamily univ a) :
    F.forms.IsSmoothFamily univ fun l => (G l).components (a l) :=
  InstantonKnot.MetricFrame.IsSmoothFamily.isSmoothFamily_components hG ha

section FieldFamily

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ Λ] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {K : Set X}

/-- The operators of a smooth family of fields are multiplications. -/
theorem MetricBundle.IsFieldFamily.exists_lpMap_eq {A : Λ → X → V →L[ℝ] W}
    (hA : F.IsFieldFamily F' K A) (l : Λ) :
    ∃ h : MemLp (A l) ∞ T.volume, hA.lpMap l = fieldMulL T.volume (A l) h := by
  obtain ⟨a, -, ha⟩ := hA.exists_contDiff_lpTop T.volume
  have h : MemLp (A l) ∞ T.volume := (memLp_congr_ae (ha l)).1 (Lp.memLp (a l))
  exact ⟨h, ContinuousLinearMap.ext fun f =>
    Lp.ext ((hA.coeFn_lpMap l f).trans (coeFn_fieldMulL h f).symm)⟩

/-- Operators whose symbols move in a smooth family. -/
private theorem exists_isCompactOperator [I.Boundaryless] [T2Space X] {γ : Fin n → V →L[ℝ] W}
    {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume} {β : Λ → X → V →L[ℝ] W}
    {σ : Λ → X → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} (hβ : F.IsFieldFamily F' K β)
    (hσ : F.forms.IsFieldFamily F' K fun l x => σ l x - symbolMap γ) (l : Λ) :
    ∃ h : MemLp (σ l) ∞ T.volume, IsCompactOperator (F.diracOperator γ B +
      (hβ.lpMap l ∘L F.jetValue + hσ.lpMap l ∘L F.jetGradient) -
        (fieldMulL T.volume _ h ∘L F.jetGradient + B ∘L F.jetValue)) := by
  obtain ⟨h1, e1⟩ := hβ.exists_lpMap_eq l
  obtain ⟨h2, e2⟩ := hσ.exists_lpMap_eq l
  have h := memLp_top_of_sub_const h2
  refine ⟨h, ?_⟩
  have e3 := fieldMulL_eq_add h h2
  have e4 : F.diracOperator γ B + (hβ.lpMap l ∘L F.jetValue + hσ.lpMap l ∘L F.jetGradient) -
      (fieldMulL T.volume _ h ∘L F.jetGradient + B ∘L F.jetValue) =
        fieldMulL T.volume _ h1 ∘L F.jetValue := by
    rw [e3, e2, e1, MetricBundle.diracOperator, ContinuousLinearMap.add_comp]
    abel
  rw [e4]
  have := FiniteDimensional.complete ℝ W
  exact F.isCompactOperator_fieldMulL h1 hβ.isCompact fun x hx => hβ.eq_zero l hx

end FieldFamily

variable [I.Boundaryless] {T : MetricFrame I X 4} {F : QuaternionBundle T} {G : Λ → T.Stretch}

namespace QuaternionBundle

/-- The deformation operator on smooth forms on the manifold over the orbifold. -/
theorem deformation_comp_proj {A a : X → FormSpace} (ha : F.forms.IsSmooth a) :
    F.deformation A a ∘ proj = F.onCover.deformation (A ∘ proj) (a ∘ proj) := by
  funext y
  rw [InstantonKnot.QuaternionBundle.deformation_eq, Function.comp_apply, deformation_eq]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
  exact congrFun (ha.deriv_comp_proj k) y

/-- **The linearised equations for the metrics of a smooth family** carry smooth families to smooth
families. -/
theorem isSmoothFamily_deformation (hG : MetricFrame.IsSmoothFamily G) {A a : Λ → X → FormSpace}
    (hA : F.forms.IsSmoothFamily univ A) (ha : F.forms.IsSmoothFamily univ a) :
    F.values.IsSmoothFamily univ fun l =>
      (F.stretch (G l)).deformation ((G l).components (A l)) ((G l).components (a l)) := by
  refine (InstantonKnot.QuaternionBundle.isSmoothFamily_deformation (F := F.onCover) hG hA
    ha).congr fun l _ y => ?_
  have h := (F.isSmooth_components (G l)).2 (ha.isSmooth (mem_univ l))
  exact congrFun ((F.stretch (G l)).deformation_comp_proj (A := (G l).components (A l)) h) y

variable [MeasurableSpace X] [BorelSpace X] [T2Space X] {K : Set X}

/-- The covariant derivatives of one-forms for another metric, on the manifold over the orbifold. -/
private theorem exists_deriv_changeForm (F : QuaternionBundle T) (hK : IsCompact K) {G : T.Stretch}
    (h : ∀ x ∉ K, G.toFun x = 1) :
    ∃ R : Fin 4 → X → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4, (∀ x ∉ K, ∀ i, R i x = 0) ∧
      ∀ y w, F.onCover.imaginaryForms.IsDiffAt w y → ∀ i,
        (F.onCover.stretch G.cover).imaginaryForms.deriv i
            (fun z => changeForm (G.cover.toFun z) (w z)) y =
          ∑ l, G.cover.toFun y i l • changeForm (G.cover.toFun y)
            (F.onCover.imaginaryForms.deriv l w y) + R i (proj y) (w y) := by
  obtain ⟨R, -, -, hR, hd⟩ :=
    MetricBundle.exists_deriv_cover_componentsIn F.isInvariant_imaginary hK h
  have h1 : (fun x => changeForm (G.toFun x)) =
      (G.componentMapIn imaginary : X → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) := by
    refine funext fun x => ContinuousLinearMap.ext fun a =>
      toForm.injective (PiLp.ext fun i => (toForm_changeForm _ _ i).trans ?_)
    exact congrArg (fun b : FormSpace => b i) (G.coe_componentMapIn_apply (fun _ => a) x).symm
  rw [← h1] at hd
  exact ⟨R, hR, hd⟩

/-- The linearised equations for another metric and another connection, on the manifold over the
orbifold. -/
private theorem exists_deformation_stretch_eq (hK : IsCompact K) {G : T.Stretch}
    (h : ∀ x ∉ K, G.toFun x = 1) {A A₀ : X → FormSpace} (hA : F.IsConnection A)
    (hA₀ : F.IsConnection A₀) (hAA₀ : ∀ x ∉ K, A x = A₀ x) :
    ∃ β : X → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4, (∀ x ∉ K, β x = 0) ∧
      ∀ w y, F.onCover.imaginaryForms.IsSmooth w →
        (F.onCover.stretch G.cover).deformation (G.cover.components (A ∘ proj))
            (G.cover.components fun z => toForm (w z)) y =
          F.onCover.deformation (A₀ ∘ proj) (fun z => toForm (w z)) y + toForm (β (proj y) (w y) +
            (metricSymbol (G.toFun (proj y)) - symbolMap imaginarySymbol)
              (F.onCover.imaginaryForms.gradient w y)) := by
  obtain ⟨R, hR, hd⟩ := exists_deriv_changeForm F hK h
  refine ⟨fun x => changeTerm (fun k => R k x) (G.toFun x) (G.components A x) (A₀ x),
    fun x hx => ?_, fun w y hw => ?_⟩
  · simp only [h x hx, G.components_of_eq_one A (h x hx), hAA₀ x hx]
    exact changeTerm_eq_zero (hR x hx) _
  · exact InstantonKnot.QuaternionBundle.deformation_stretch_eq (F := F.onCover) (G := G.cover)
      (isConnection_comp_proj_iff.2 hA) (isConnection_comp_proj_iff.2 hA₀) hw
        fun i => hd y w (hw.isDiffAt y) i

/-- **The linearised equations for a smooth family of metrics and connections** which are the same
off a compact set: the coefficients are smooth families of fields. -/
theorem exists_isFieldFamily_deformation (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K)
    (h : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) {A : Λ → X → FormSpace}
    (hA : F.forms.IsSmoothFamily univ A) (hA' : ∀ l, F.IsConnection (A l)) {A₀ : X → FormSpace}
    (hA₀ : F.IsConnection A₀) (hAA₀ : ∀ l, ∀ x ∉ K, A l x = A₀ x) :
    ∃ β : Λ → X → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4,
      F.imaginaryForms.IsFieldFamily F.imaginaryValues K β ∧
      F.imaginaryForms.forms.IsFieldFamily F.imaginaryValues K
        (fun l x => metricSymbol ((G l).toFun x) - symbolMap imaginarySymbol) ∧
      ∀ l w x, F.imaginaryForms.IsSmooth w →
        (F.stretch (G l)).deformation ((G l).components (A l))
            ((G l).components fun y => toForm (w y)) x =
          F.deformation A₀ (fun y => toForm (w y)) x + toForm (β l x (w x) +
            (metricSymbol ((G l).toFun x) - symbolMap imaginarySymbol)
              (F.imaginaryForms.gradient w x)) := by
  choose β hβ0 hβ using fun l => exists_deformation_stretch_eq hK (h l) (hA' l) hA₀ (hAA₀ l)
  have h0 : InstantonKnot.MetricFrame.IsSmoothFamily fun l => (G l).cover := hG
  have h1 : F.onCover.forms.IsSmoothFamily univ fun l => A l ∘ proj := hA
  have e1 : F.imaginaryForms.cover = F.onCover.imaginaryForms := rfl
  have e2 : F.imaginaryValues.cover = F.onCover.imaginaryValues := rfl
  obtain ⟨h3, h4⟩ := MetricBundle.isFieldFamily_of_operator (F := F.imaginaryForms)
    (F' := F.imaginaryValues) (A := β)
    (Z := fun l x => metricSymbol ((G l).toFun x) - symbolMap imaginarySymbol) hK hβ0
    (fun l x hx => by rw [h l x hx, metricSymbol_one, sub_self]) (by
      rw [e1, e2]
      exact fun w hw => InstantonKnot.QuaternionBundle.isSmoothFamily_of_deformation_eq h0 h1
        (isConnection_comp_proj_iff.2 hA₀) hw fun l y => hβ l w y hw)
  refine ⟨β, h3, h4, fun l w x hw => ?_⟩
  have h5 := hβ l (w ∘ proj) (lift x) hw
  simp only [Function.comp_apply, proj_lift] at h5
  have h6 : F.imaginaryForms.gradient w x =
    F.onCover.imaginaryForms.gradient (w ∘ proj) (lift x) := rfl
  rw [← deformation_lift (F.stretch (G l)), ← deformation_lift F, h6]
  exact h5

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ Λ]

/-- **The linearised equations for a smooth family of metrics and connections** are a smooth family
of operators on one-forms of class `L²_1`.  Up to compact operators their symbols are those of the
metrics, and their terms of order zero do not change. -/
theorem exists_contDiff_deformation (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K)
    (h : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) {A : Λ → X → FormSpace}
    (hA : F.forms.IsSmoothFamily univ A) (hA' : ∀ l, F.IsConnection (A l)) {A₀ : X → FormSpace}
    (hA₀ : F.IsConnection A₀) (hb : ∃ C, ∀ x, ‖A₀ x‖ ≤ C) (hAA₀ : ∀ l, ∀ x ∉ K, A l x = A₀ x) :
    ∃ (hm : MemLp (fun x => imaginaryBracket (imaginaryPart (A₀ x))) ∞ T.volume)
      (D : Λ → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume), ContDiff ℝ ∞ D ∧
      (∀ l, ∃ hσ : MemLp (fun x => metricSymbol ((G l).toFun x)) ∞ T.volume, IsCompactOperator
        (D l - (fieldMulL T.volume _ hσ ∘L F.imaginaryForms.jetGradient +
          fieldMulL T.volume _ hm ∘L F.imaginaryForms.jetValue))) ∧
      ∀ l (J : F.imaginaryForms.jets) w, F.imaginaryForms.IsJet J.1 w → ∀ᵐ x ∂T.volume,
        toForm (D l J x) = (F.stretch (G l)).deformation ((G l).components (A l))
          ((G l).components fun y => toForm (w y)) x := by
  obtain ⟨β, h1, h2, h3⟩ := exists_isFieldFamily_deformation hG hK h hA hA' hA₀ hAA₀
  obtain ⟨hm, e⟩ : ∃ hm : MemLp (fun x => imaginaryBracket (imaginaryPart (A₀ x))) ∞ T.volume,
      F.deformationOperator hA₀ hb =
        F.imaginaryForms.diracOperator imaginarySymbol (fieldMulL T.volume _ hm) := ⟨_, rfl⟩
  refine ⟨hm, fun l => F.deformationOperator hA₀ hb + (h1.lpMap l ∘L F.imaginaryForms.jetValue +
    h2.lpMap l ∘L F.imaginaryForms.jetGradient), ?_, fun l => ?_, fun l J w hJ => ?_⟩
  · exact contDiff_const.add ((h1.contDiff_lpMap.clm_comp contDiff_const).add
      (h2.contDiff_lpMap.clm_comp contDiff_const))
  · rw [e]
    exact exists_isCompactOperator h1 h2 l
  · have e1 : F.imaginaryForms.jetValue J =ᵐ[T.volume] w := hJ.fst_ae_eq
    have e2 : F.imaginaryForms.jetGradient J =ᵐ[T.volume] F.imaginaryForms.gradient w :=
      hJ.snd_ae_eq
    filter_upwards [toForm_deformationOperator hA₀ hb hJ, e1, e2,
      h1.coeFn_lpMap l (F.imaginaryForms.jetValue J),
      h2.coeFn_lpMap l (F.imaginaryForms.jetGradient J),
      Lp.coeFn_add (F.deformationOperator hA₀ hb J) (h1.lpMap l (F.imaginaryForms.jetValue J) +
        h2.lpMap l (F.imaginaryForms.jetGradient J)),
      Lp.coeFn_add (h1.lpMap l (F.imaginaryForms.jetValue J))
        (h2.lpMap l (F.imaginaryForms.jetGradient J))] with x e0 e1 e2 e3 e4 e5 e6
    refine (congrArg toForm (e5.trans (congrArg (_ + ·) e6))).trans ?_
    have e7 := congrArg₂ (· + ·) (e3.trans (congrArg _ e1)) (e4.trans (congrArg _ e2))
    exact ((congrArg toForm (congrArg (_ + ·) e7)).trans (map_add toForm _ _)).trans
      ((congrArg (· + _) e0).trans (h3 l w x hJ.isSmooth).symm)

end QuaternionBundle

end FurtherProofs.Orbifold
