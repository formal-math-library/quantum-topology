/-
The linearised equation of anti-self-duality for the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Stretch
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilySection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.OperatorFamily

/-!
# The linearised equation for a family of metrics

Let the metrics of a smooth family be equal to the given one off a compact set, and let the
connections of a smooth family be equal to each other there.  Then the linearised equations with
gauge fixing differ by operators of first order whose coefficients are smooth families of fields
with compact support.  The symbols depend on the matrices of the metrics only.

## Main definition

* `FurtherProofs.InstantonKnot.metricSymbol m`: the symbol of the linearised equation for the
  metric which is given by the matrix `m`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isSmoothFamily_deformation`: the linearised
  equations carry smooth families to smooth families.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isFieldFamily_deformation`: the
  coefficients.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle (gradientMap gradientMap_apply)

/-- The one-form whose components are combinations of those of the given one. -/
def changeForm (m : Matrix (Fin 4) (Fin 4) ℝ) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
  imaginaryPart ∘L gradientMap m (.id ℝ ℍ[ℝ]) ∘L toForm.toContinuousLinearMap

theorem toForm_changeForm (m : Matrix (Fin 4) (Fin 4) ℝ) (a : ImaginaryForm 4) (i : Fin 4) :
    toForm (changeForm m a) i = ∑ j, m i j • toForm a j := by
  have h (i : Fin 4) : gradientMap m (.id ℝ ℍ[ℝ]) (toForm a) i = ∑ j, m i j • toForm a j :=
    gradientMap_apply ..
  have h' (i : Fin 4) : (∑ j, m i j • toForm a j).re = 0 :=
    imaginary.sum_mem fun j _ => imaginary.smul_mem _ (re_toForm a j)
  exact (congrArg (fun b : FormSpace => b i) (toForm_imaginaryPart fun k =>
    (congrArg (fun q : ℍ[ℝ] => q.re) (h k)).trans (h' k))).trans (h i)

theorem changeForm_one : changeForm 1 = .id ℝ _ :=
  ContinuousLinearMap.ext fun a => toForm.injective (PiLp.ext fun i => by
    rw [toForm_changeForm]
    simp [Matrix.one_apply])

/-- The part of order zero of the difference of the linearised equations at `B` for the metric which
is given by the matrix `m`, with the derivatives `R` of the components, and at `B₀`. -/
def changeTerm (R : Fin 4 → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) (m : Matrix (Fin 4) (Fin 4) ℝ)
    (B B₀ : FormSpace) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
  ∑ k, imaginarySymbol k ∘L R k + imaginaryBracket (imaginaryPart B) ∘L changeForm m -
    imaginaryBracket (imaginaryPart B₀)

theorem changeTerm_eq_zero {R : Fin 4 → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4} (hR : ∀ i, R i = 0)
    (B : FormSpace) : changeTerm R 1 B B = 0 := by
  simp only [changeTerm, hR, changeForm_one, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_zero, Finset.sum_const_zero, zero_add, sub_self]

section Fields

variable {X V W : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ V] in
theorem memLp_top_of_sub_const {f : X → V} {c : V} (h : MemLp (fun x => f x - c) ∞ μ) :
    MemLp f ∞ μ :=
  (memLp_congr_ae (ae_of_all _ fun x => sub_add_cancel (f x) c)).1 (h.add (memLp_top_const c))

/-- The multiplication with a field which is the sum of a constant one and of another one. -/
theorem fieldMulL_eq_add {f : X → V →L[ℝ] W} {c : V →L[ℝ] W} (hf : MemLp f ∞ μ)
    (h : MemLp (fun x => f x - c) ∞ μ) :
    fieldMulL μ f hf = c.compLpL 2 μ + fieldMulL μ _ h := by
  refine ContinuousLinearMap.ext fun u => Lp.ext ?_
  filter_upwards [coeFn_fieldMulL hf u, c.coeFn_compLpL (p := 2) (μ := μ) u, coeFn_fieldMulL h u,
    Lp.coeFn_add (c.compLpL 2 μ u) (fieldMulL μ _ h u)] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h4.symm)
  rw [Pi.add_apply, h2, h3]
  simp

end Fields

/-- The symbol of the linearised equation for the metric which is given by the matrix `m`. -/
def metricSymbol (m : Matrix (Fin 4) (Fin 4) ℝ) :
    (PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) →L[ℝ] ImaginaryForm 4 :=
  symbolMap imaginarySymbol ∘L gradientMap m (changeForm m)

theorem metricSymbol_one : metricSymbol 1 = symbolMap imaginarySymbol := by
  refine ContinuousLinearMap.ext fun b =>
    congrArg (symbolMap imaginarySymbol) (PiLp.ext fun i => ?_)
  refine (gradientMap_apply 1 (changeForm 1) b i).trans ?_
  rw [changeForm_one]
  simp [Matrix.one_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The components of a smooth family of one-forms for the metrics of a smooth family. -/
theorem MetricFrame.IsSmoothFamily.isSmoothFamily_components {n : ℕ} {T : MetricFrame I M n}
    {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {a : Λ → M → PiLp 2 fun _ : Fin n => V} (ha : F.forms.IsSmoothFamily univ a) :
    F.forms.IsSmoothFamily univ fun l => (G l).components (a l) := by
  rw [MetricBundle.isSmoothFamily_forms_iff] at ha ⊢
  intro k i
  refine ContMDiffOn.congr (contMDiffOn_finsetSum (t := Finset.univ) fun j _ =>
    (hG k i j).smul (ha k j)) fun z _ => ?_
  simp only [Stretch.components_apply, map_sum, map_smul]
  refine (sum_mul_smul _ _ _ _).symm.trans ?_
  rw [← (G z.1).turned_mul_turn]
  exact sum_mul_smul _ _ _ _

section FieldFamily

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [FiniteDimensional ℝ Λ] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {K : Set M}

/-- The operators of a smooth family of fields are multiplications. -/
theorem MetricBundle.IsFieldFamily.exists_lpMap_eq {A : Λ → M → V →L[ℝ] W}
    (hA : F.IsFieldFamily F' K A) (l : Λ) :
    ∃ h : MemLp (A l) ∞ T.volume, hA.lpMap l = fieldMulL T.volume (A l) h := by
  obtain ⟨a, -, ha⟩ := hA.exists_contDiff_lpTop T.volume
  have h : MemLp (A l) ∞ T.volume := (memLp_congr_ae (ha l)).1 (Lp.memLp (a l))
  exact ⟨h, ContinuousLinearMap.ext fun f =>
    Lp.ext ((hA.coeFn_lpMap l f).trans (coeFn_fieldMulL h f).symm)⟩

/-- Operators whose symbols move in a smooth family. -/
private theorem exists_isCompactOperator [SigmaCompactSpace M] [BoundarylessManifold I M]
    {γ : Fin n → V →L[ℝ] W} {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume} {β : Λ → M → V →L[ℝ] W}
    {σ : Λ → M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} (hβ : F.IsFieldFamily F' K β)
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

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {G : Λ → T.Stretch}

namespace QuaternionBundle

/-- **The linearised equations for the metrics of a smooth family** carry smooth families to smooth
families. -/
theorem isSmoothFamily_deformation (hG : MetricFrame.IsSmoothFamily G) {A a : Λ → M → FormSpace}
    (hA : F.forms.IsSmoothFamily univ A) (ha : F.forms.IsSmoothFamily univ a) :
    F.values.IsSmoothFamily univ fun l =>
      (F.stretch (G l)).deformation ((G l).components (A l)) ((G l).components (a l)) := by
  have h1 := ((hG.isFamily_stretch F.toMetricBundle).forms hG).isSmoothFamily_gradient hG
    (F := F.forms) (fun _ _ _ => rfl) (hG.isSmoothFamily_components ha)
  have h2 := (isParallelSymbol_iff.1 F.isParallelSymbol_valueSymbol).isSmoothFamily h1
  have h3 := F.isParallelPairing_formBracket.isSmoothFamily (hG.isSmoothFamily_components hA)
    (hG.isSmoothFamily_components ha)
  refine (h2.add h3).congr fun l _ x => ?_
  have h4 : symbolMap (valueSymbol ℍ[ℝ])
      ((F.stretch (G l)).forms.gradient ((G l).components (a l)) x) =
        ∑ k, valueSymbol ℍ[ℝ] k ((F.stretch (G l)).forms.deriv k ((G l).components (a l)) x) :=
    symbolMap_apply _ _
  rw [deformation_eq, ← h4]
  rfl

/-- The differences of the linearised equations on a smooth form are a smooth family. -/
theorem isSmoothFamily_of_deformation_eq (hG : MetricFrame.IsSmoothFamily G)
    {A : Λ → M → FormSpace} (hA : F.forms.IsSmoothFamily univ A) {A₀ : M → FormSpace}
    (hA₀ : F.IsConnection A₀) {w : M → ImaginaryForm 4} (hw : F.imaginaryForms.IsSmooth w)
    {b : Λ → M → ImaginaryForm 4} (hb : ∀ l x, (F.stretch (G l)).deformation
      ((G l).components (A l)) ((G l).components fun y => toForm (w y)) x =
        F.deformation A₀ (fun y => toForm (w y)) x + toForm (b l x)) :
    F.imaginaryValues.IsSmoothFamily univ b := by
  have hw' := (isConnection_toForm hw).1
  have h1 := isSmoothFamily_deformation hG hA (hw'.isSmoothFamily (U := univ))
  have h2 : F.values.IsSmooth (F.deformation A₀ fun y => toForm (w y)) :=
    MetricBundle.isSmooth_iff.2 fun x => isSmoothAt_deformation (hA₀.1.isSmoothAt x)
      (hw'.isSmoothAt x)
  refine ((MetricBundle.isParallel_projection
    (F.isInvariant_imaginary.tensor T.values)).isSmoothFamily
      (h1.sub h2.isSmoothFamily)).congr fun l _ x => ?_
  rw [hb, add_sub_cancel_left]
  exact (imaginaryPart_toForm _).symm

/-- **The linearised equation for another metric** and another connection at a point, from the
covariant derivatives for the other metric. -/
theorem deformation_stretch_eq {G : T.Stretch} {A A₀ : M → FormSpace} (hA : F.IsConnection A)
    (hA₀ : F.IsConnection A₀) {w : M → ImaginaryForm 4} (hw : F.imaginaryForms.IsSmooth w) {x : M}
    {R : Fin 4 → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4} (hd : ∀ i,
      (F.stretch G).imaginaryForms.deriv i (fun y => changeForm (G.toFun y) (w y)) x =
        ∑ l, G.toFun x i l • changeForm (G.toFun x) (F.imaginaryForms.deriv l w x) + R i (w x)) :
    (F.stretch G).deformation (G.components A) (G.components fun y => toForm (w y)) x =
      F.deformation A₀ (fun y => toForm (w y)) x + toForm
        (changeTerm R (G.toFun x) (G.components A x) (A₀ x) (w x) +
          (metricSymbol (G.toFun x) - symbolMap imaginarySymbol)
            (F.imaginaryForms.gradient w x)) := by
  have hA' := (F.isConnection_components G).2 hA
  have hc : (G.components fun y => toForm (w y)) =
      fun y => toForm (changeForm (G.toFun y) (w y)) :=
    funext fun y => PiLp.ext fun i => (toForm_changeForm _ _ i).symm
  have hw' : (F.stretch G).imaginaryForms.IsSmooth fun y => changeForm (G.toFun y) (w y) := by
    have h2 := ((F.isConnection_components G).2 (isConnection_toForm hw)).isSmooth_imaginaryPart
    simpa only [hc, imaginaryPart_toForm] using h2
  have h2 (k : Fin 4) : (F.stretch G).forms.deriv k
      (fun y => toForm (changeForm (G.toFun y) (w y))) x =
        toForm (∑ l, G.toFun x k l • changeForm (G.toFun x) (F.imaginaryForms.deriv l w x) +
          R k (w x)) :=
    (QuaternionBundle.isParallel_toForm.deriv (hw'.isDiffAt x) k).trans (congrArg toForm (hd k))
  have h3 (k : Fin 4) : F.forms.deriv k (fun y => toForm (w y)) x =
      toForm (F.imaginaryForms.deriv k w x) :=
    QuaternionBundle.isParallel_toForm.deriv (hw.isDiffAt x) k
  have h4 {B : FormSpace} (hB : ∀ i, (B i).re = 0) (a : ImaginaryForm 4) :
      formBracket B (toForm a) = toForm (imaginaryBracket (imaginaryPart B) a) := by
    rw [toForm_imaginaryBracket, toForm_imaginaryPart hB]
  rw [hc, deformation_eq, deformation_eq, h4 (hA'.2 x), h4 (hA₀.2 x)]
  simp only [h2, h3, ← toForm_imaginarySymbol]
  rw [← map_sum, ← map_sum, ← map_add, ← map_add, ← map_add]
  refine congrArg toForm ?_
  have h5 : metricSymbol (G.toFun x) (F.imaginaryForms.gradient w x) = ∑ k, imaginarySymbol k
      (∑ l, G.toFun x k l • changeForm (G.toFun x) (F.imaginaryForms.deriv l w x)) := by
    refine (symbolMap_apply imaginarySymbol _).trans (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
    exact gradientMap_apply _ _ _ k
  have h6 : symbolMap imaginarySymbol (F.imaginaryForms.gradient w x) =
      ∑ k, imaginarySymbol k (F.imaginaryForms.deriv k w x) := symbolMap_apply _ _
  simp only [changeTerm, _root_.sub_apply, _root_.add_apply, h5, h6, map_add,
    Finset.sum_add_distrib, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  abel

variable [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {K : Set M}

/-- The covariant derivatives of one-forms for another metric. -/
private theorem exists_deriv_changeForm (F : QuaternionBundle T) (hK : IsCompact K) {G : T.Stretch}
    (h : ∀ x ∉ K, G.toFun x = 1) :
    ∃ R : Fin 4 → M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4, (∀ x ∉ K, ∀ i, R i x = 0) ∧
      ∀ x w, F.imaginaryForms.IsDiffAt w x → ∀ i,
        (F.stretch G).imaginaryForms.deriv i (fun y => changeForm (G.toFun y) (w y)) x =
          ∑ l, G.toFun x i l • changeForm (G.toFun x) (F.imaginaryForms.deriv l w x) +
            R i x (w x) := by
  obtain ⟨R, -, -, hR, hd⟩ :=
    MetricBundle.exists_deriv_componentsIn F.isInvariant_imaginary hK h
  have h1 : (fun x => changeForm (G.toFun x)) =
      (G.componentMapIn imaginary : M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) := by
    refine funext fun x => ContinuousLinearMap.ext fun a =>
      toForm.injective (PiLp.ext fun i => (toForm_changeForm _ _ i).trans ?_)
    exact congrArg (fun b : FormSpace => b i) (G.coe_componentMapIn_apply (fun _ => a) x).symm
  rw [← h1] at hd
  exact ⟨R, hR, hd⟩

/-- **The linearised equations for a smooth family of metrics and connections** which are the same
off a compact set: the coefficients are smooth families of fields. -/
theorem exists_isFieldFamily_deformation (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K)
    (h : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) {A : Λ → M → FormSpace}
    (hA : F.forms.IsSmoothFamily univ A) (hA' : ∀ l, F.IsConnection (A l)) {A₀ : M → FormSpace}
    (hA₀ : F.IsConnection A₀) (hAA₀ : ∀ l, ∀ x ∉ K, A l x = A₀ x) :
    ∃ β : Λ → M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4,
      F.imaginaryForms.IsFieldFamily F.imaginaryValues K β ∧
      F.imaginaryForms.forms.IsFieldFamily F.imaginaryValues K
        (fun l x => metricSymbol ((G l).toFun x) - symbolMap imaginarySymbol) ∧
      ∀ l w x, F.imaginaryForms.IsSmooth w →
        (F.stretch (G l)).deformation ((G l).components (A l))
            ((G l).components fun y => toForm (w y)) x =
          F.deformation A₀ (fun y => toForm (w y)) x + toForm (β l x (w x) +
            (metricSymbol ((G l).toFun x) - symbolMap imaginarySymbol)
              (F.imaginaryForms.gradient w x)) := by
  choose R hR hd using fun l => exists_deriv_changeForm F hK (h l)
  set β : Λ → M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 := fun l x =>
    changeTerm (fun k => R l k x) ((G l).toFun x) ((G l).components (A l) x) (A₀ x)
  have hβ0 (l : Λ) (x : M) (hx : x ∉ K) : β l x = 0 := by
    simp only [β, h l x hx, (G l).components_of_eq_one (A l) (h l x hx), hAA₀ l x hx]
    exact changeTerm_eq_zero (hR l x hx) _
  have hβ (l : Λ) (w : M → ImaginaryForm 4) (x : M) (hw : F.imaginaryForms.IsSmooth w) :=
    deformation_stretch_eq (hA' l) hA₀ hw fun i => hd l x w (hw.isDiffAt x) i
  obtain ⟨h1, h2⟩ := MetricBundle.isFieldFamily_of_operator (F := F.imaginaryForms)
    (F' := F.imaginaryValues) (A := β)
    (Z := fun l x => metricSymbol ((G l).toFun x) - symbolMap imaginarySymbol) hK hβ0
    (fun l x hx => by rw [h l x hx, metricSymbol_one, sub_self]) fun w hw =>
      isSmoothFamily_of_deformation_eq hG hA hA₀ hw fun l x => hβ l w x hw
  exact ⟨β, h1, h2, hβ⟩

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [FiniteDimensional ℝ Λ]

/-- **The linearised equations for a smooth family of metrics and connections** are a smooth family
of operators on one-forms of class `L²_1`.  Up to compact operators their symbols are those of the
metrics, and their terms of order zero do not change. -/
theorem exists_contDiff_deformation (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K)
    (h : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) {A : Λ → M → FormSpace}
    (hA : F.forms.IsSmoothFamily univ A) (hA' : ∀ l, F.IsConnection (A l)) {A₀ : M → FormSpace}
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

end FurtherProofs.InstantonKnot
