/-
Complex structures of the forms over a cylinder from one-forms of length one on the slice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RoughExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RoughProduct
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RoughSegments
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel

/-!
# Complex structures from one-forms of length one

A one-form of length one on the slice gives at most one complex structure of the forms over the
cylinder, and it gives one if its derivatives are bounded off a thin set.  Two such one-forms which
are never opposite are joined by a path, on which the complex structures are continuous.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.UnitForm.ext_toFun`: uniqueness.
* `FurtherProofs.Orbifold.SliceDatum.exists_unitForm`,
  `FurtherProofs.Orbifold.SliceDatum.exists_unitForm_of_isSmooth`: existence.
* `FurtherProofs.Orbifold.SliceDatum.exists_unitForm_path`: paths.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace NNReal
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (IsThin ImaginaryForm fieldForm imaginary imaginaryPair imaginaryProduct pairsIn
  valuesIn)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- Operators on square integrable functions which agree after an identification of the values. -/
private theorem eq_of_compLpL {α V W : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃L[ℝ] W) {A A' : Lp W 2 μ →L[ℝ] Lp W 2 μ}
    (h : (e.symm : W →L[ℝ] V).compLpL 2 μ ∘L A ∘L (e : V →L[ℝ] W).compLpL 2 μ =
      (e.symm : W →L[ℝ] V).compLpL 2 μ ∘L A' ∘L (e : V →L[ℝ] W).compLpL 2 μ) : A = A' := by
  have h1 (f) : (e : V →L[ℝ] W).compLpL 2 μ ((e.symm : W →L[ℝ] V).compLpL 2 μ f) = f :=
    Lp.ext <| by
      filter_upwards [(e : V →L[ℝ] W).coeFn_compLpL ((e.symm : W →L[ℝ] V).compLpL 2 μ f),
        (e.symm : W →L[ℝ] V).coeFn_compLpL f] with p h2 h3
      rw [h2, h3]
      exact e.apply_symm_apply _
  ext1 f
  have h2 := congrArg ((e : V →L[ℝ] W).compLpL 2 μ)
    (DFunLike.congr_fun h ((e.symm : W →L[ℝ] V).compLpL 2 μ f))
  simpa only [ContinuousLinearMap.comp_apply, h1] using h2

variable [MeasurableSpace E] [BorelSpace E]

/-- The empty set is thin. -/
theorem isThin_empty {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] {n : ℕ} (T : InstantonKnot.MetricFrame I M n) :
    IsThin T ∅ := by
  refine ⟨isClosed_empty, 0, fun ε _ => ⟨fun _ => 1, contMDiff_const, by simp, by simp, by simp,
    fun i => ?_⟩⟩
  have h1 (x : M) : frameDeriv T.frame i (fun _ => (1 : ℝ)) x = 0 := by
    rw [frameDeriv, mfderiv_const]
    rfl
  simp [h1]

variable [I.Boundaryless]

section Terms

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {b b' : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

private theorem MetricBundle.sliceTerm_sub : F.sliceTerm (.const ℝ (b - b')) =
    F.sliceTerm (.const ℝ b) - F.sliceTerm (.const ℝ b') := by
  have h1 : BoundedContinuousFunction.const ℝ (b - b') = .const ℝ b - .const ℝ b' :=
    BoundedContinuousFunction.ext fun _ => rfl
  rw [h1, map_sub]

/-- A term is determined by its operator over the cylinder. -/
private theorem MetricBundle.eq_of_sliceTerm
    (h : F.sliceTerm (.const ℝ b) = F.sliceTerm (.const ℝ b')) : b = b' := by
  ext1 v
  by_contra hv
  let g : Lp (Completion (SmoothSection F)) 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 measurableSet_Icc measure_Icc_lt_top.ne v (s := Icc 0 1)
  have h1 : ∀ᵐ t : ℝ, t ∉ Icc (0 : ℝ) 1 := by
    filter_upwards [F.coeFn_sliceEquiv_sliceTerm (.const ℝ b) (F.sliceEquiv.symm g),
      F.coeFn_sliceEquiv_sliceTerm (.const ℝ b') (F.sliceEquiv.symm g),
      indicatorConstLp_coeFn (p := 2) (μ := volume) (hs := measurableSet_Icc)
        (hμs := measure_Icc_lt_top.ne) (c := v) (s := Icc (0 : ℝ) 1)] with t h1 h2 h3 ht
    rw [F.sliceEquiv.apply_symm_apply] at h1 h2
    rw [indicator_of_mem ht] at h3
    rw [h3, BoundedContinuousFunction.const_apply] at h1 h2
    exact hv (h1.symm.trans ((congrArg (fun K => F.sliceEquiv (K (F.sliceEquiv.symm g)) t)
      h).trans h2))
  simpa using measure_eq_zero_iff_ae_notMem.2 h1

end Terms

namespace SliceDatum

variable {N : SliceDatum I} {S : Set N.Slice}

/-- A term is determined by its operator over the cylinder. -/
private theorem eq_of_valueTerm_jetValue {b b' : N.ZeroTerm}
    (h : ∀ J, N.valueTerm (.const ℝ b) (N.bundle.cylinder.imaginaryForms.jetValue J) =
      N.valueTerm (.const ℝ b') (N.bundle.cylinder.imaginaryForms.jetValue J)) : b = b' :=
  MetricBundle.eq_of_sliceTerm <| eq_of_compLpL imaginaryPair.toContinuousLinearEquiv <|
    DFunLike.coe_injective (N.bundle.cylinder.imaginaryForms.denseRange_jetValue.equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext h))

private theorem valueTerm_sub (b b' : N.ZeroTerm)
    (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    N.valueTerm (.const ℝ (b - b')) f =
      N.valueTerm (.const ℝ b) f - N.valueTerm (.const ℝ b') f := by
  rw [valueTerm, MetricBundle.sliceTerm_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub]
  rfl

/-- The operators of the product with the one-form `w`. -/
private structure IsProduct (w : N.Slice → PiLp 2 fun _ : Fin 3 => ℝ) (P B : N.ZeroTerm)
    (A : N.bundle.cylinder.imaginaryForms.jets →L[ℝ] N.bundle.cylinder.imaginaryForms.jets) :
    Prop where
  coeFn_valueTerm (f) : N.valueTerm (.const ℝ P) f =ᵐ[N.frame.cylinder.volume]
    fun p => -imaginaryProduct (fieldForm (w p.2)) (f p)
  jetValue (J) : N.bundle.cylinder.imaginaryForms.jetValue (A J) =
    N.valueTerm (.const ℝ P) (N.bundle.cylinder.imaginaryForms.jetValue J)
  line (J) : N.line 0 (A J) = N.valueTerm (.const ℝ P) (N.line 0 J) +
    N.valueTerm (.const ℝ B) (N.bundle.cylinder.imaginaryForms.jetValue J)

namespace IsProduct

variable {w w' : N.Slice → PiLp 2 fun _ : Fin 3 => ℝ} {P B P' B' : N.ZeroTerm}
  {A A' : N.bundle.cylinder.imaginaryForms.jets →L[ℝ] N.bundle.cylinder.imaginaryForms.jets}
  (h : N.IsProduct w P B A)
include h

private theorem unique (h' : N.IsProduct w P' B' A') : P = P' ∧ B = B' ∧ A = A' := by
  obtain rfl : P = P' := eq_of_valueTerm_jetValue fun J =>
    Lp.ext ((h.coeFn_valueTerm _).trans (h'.coeFn_valueTerm _).symm)
  obtain rfl : A = A' := ContinuousLinearMap.ext fun J =>
    N.bundle.cylinder.imaginaryForms.injective_jetValue ((h.jetValue J).trans (h'.jetValue J).symm)
  exact ⟨rfl, eq_of_valueTerm_jetValue fun J => add_left_cancel ((h.line J).symm.trans (h'.line J)),
    rfl⟩

private theorem sub (h' : N.IsProduct w' P' B' A') :
    N.IsProduct (fun x => w x - w' x) (P - P') (B - B') (A - A') where
  coeFn_valueTerm f := by
    rw [valueTerm_sub]
    filter_upwards [Lp.coeFn_sub (N.valueTerm (.const ℝ P) f) (N.valueTerm (.const ℝ P') f),
      h.coeFn_valueTerm f, h'.coeFn_valueTerm f] with p h1 h2 h3
    have h4 : fieldForm (w p.2 - w' p.2) = fieldForm (w p.2) - fieldForm (w' p.2) := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact (sub_zero 0).symm
      · rfl
    rw [h1, Pi.sub_apply, h2, h3, h4, map_sub, LinearMap.sub_apply, neg_sub_neg, neg_sub]
  jetValue J := by
    rw [valueTerm_sub, ← h.jetValue, ← h'.jetValue, ← map_sub]
    rfl
  line J := by
    rw [valueTerm_sub, valueTerm_sub]
    refine (map_sub (N.line 0) (A J) (A' J)).trans ?_
    rw [h.line, h'.line]
    exact add_sub_add_comm _ _ _ _

end IsProduct

private theorem UnitForm.isProduct (v : N.UnitForm) :
    N.IsProduct v.toFun v.product v.commutator v.jetStructure :=
  ⟨v.coeFn_valueTerm, v.jetValue_jetStructure, v.line_jetStructure⟩

/-- A one-form of length one has only one complex structure. -/
theorem UnitForm.ext_toFun {v v' : N.UnitForm} (h : v.toFun = v'.toFun) : v = v' := by
  obtain ⟨h1, h2, h3⟩ := v.isProduct.unique (h ▸ v'.isProduct)
  cases v
  cases v'
  simp_all

section Exists

variable (hS : IsThin N.frame.cover (proj ⁻¹' S)) {C : ℝ≥0}
  {w : N.Slice → PiLp 2 fun _ : Fin 3 => ℝ}

include hS in
/-- **Rough one-forms** of length one have complex structures. -/
theorem exists_unitForm (hw : N.frame.IsRoughForm S C w) (h1 : ∀ x, ‖w x‖ = 1) :
    ∃ v : N.UnitForm, v.toFun = w := by
  obtain ⟨K, hK⟩ := exists_product hS
  obtain ⟨P, B, A, -, -, -, hB, hP, hA, hL⟩ := hK C w hw
  exact ⟨⟨w, h1, P, B, A, hP, hA, hL, hB⟩, rfl⟩

/-- **Smooth one-forms** of length one have complex structures. -/
theorem exists_unitForm_of_isSmooth (hw : (MetricBundle.trivial N.frame ℝ).forms.IsSmooth w)
    (h1 : ∀ x, ‖w x‖ = 1) : ∃ v : N.UnitForm, v.toFun = w := by
  obtain ⟨C, hC⟩ := MetricBundle.exists_isRough hw ∅
  exact exists_unitForm (isThin_empty _) hC h1

include hS in
/-- **Rough one-forms which are never opposite** are joined by a path of such forms. -/
theorem exists_unitForm_path {v v' : N.UnitForm} (hv : N.frame.IsRoughForm S C v.toFun)
    (hv' : N.frame.IsRoughForm S C v'.toFun) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c ≤ ‖v.toFun x + v'.toFun x‖) :
    ∃ f : Icc (0 : ℝ) 1 → N.UnitForm, f ⟨0, by simp⟩ = v ∧ f ⟨1, by simp⟩ = v' ∧
      Continuous (fun s => (f s).product) ∧ Continuous (fun s => (f s).commutator) ∧
        Continuous fun s => (f s).jetStructure := by
  have h0 (s : Icc (0 : ℝ) 1) : ∃ u : N.UnitForm,
      u.toFun = fun x => unitSegment (v.toFun x) (v'.toFun x) s := by
    obtain ⟨C', hC'⟩ := hv.exists_unitSegment hv' v.norm_eq_one v'.norm_eq_one hc h s.2
    exact exists_unitForm hS hC' fun x => norm_unitSegment (v.norm_eq_one x) (v'.norm_eq_one x)
      (norm_ne_zero_iff.1 (hc.trans_le (h x)).ne') s.2
  choose f hf using h0
  obtain ⟨K, hK⟩ := exists_product hS
  have h1 (s : Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝 s,
      ‖(f t).product - (f s).product‖ ≤ ε ∧ ‖(f t).commutator - (f s).commutator‖ ≤ ε ∧
        ‖(f t).jetStructure - (f s).jetStructure‖ ≤ ε := by
    have hK1 : (0 : ℝ) < K + 1 := by positivity
    have h2 := hv.eventually_sub hv' v.norm_eq_one v'.norm_eq_one hc h s.2
      (ε := ⟨ε / (K + 1), by positivity⟩) (div_pos hε hK1)
    rw [← map_nhds_subtype_val s, eventually_map] at h2
    filter_upwards [h2] with t h2
    obtain ⟨P, B, A, hP, hB, hA, -, h3, h4, h5⟩ := hK _ _ h2
    have h6 := (f t).isProduct.sub (f s).isProduct
    rw [hf, hf] at h6
    obtain ⟨rfl, rfl, rfl⟩ := h6.unique ⟨h3, h4, h5⟩
    have h7 : K * (ε / (K + 1)) ≤ ε := by
      rw [mul_div_left_comm]
      exact mul_le_of_le_one_right hε.le ((div_le_one hK1).2 (le_add_of_nonneg_right zero_le_one))
    exact ⟨hP.trans h7, hB.trans h7, hA.trans h7⟩
  refine ⟨f, UnitForm.ext_toFun ((hf _).trans (funext fun x => ?_)),
    UnitForm.ext_toFun ((hf _).trans (funext fun x => ?_)), ?_, ?_, ?_⟩
  · simp [unitSegment, v.norm_eq_one]
  · simp [unitSegment, v'.norm_eq_one]
  all_goals refine continuous_iff_continuousAt.2 fun s =>
    Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => (h1 s hε).mono fun t ht => ?_
  · exact mem_closedBall_iff_norm.2 ht.1
  · exact mem_closedBall_iff_norm.2 ht.2.1
  · exact mem_closedBall_iff_norm.2 ht.2.2

end Exists

end SliceDatum

end FurtherProofs.Orbifold
