/-
The index of the deformation operator does not depend on the metric and the connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ChangeForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SameIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Vanishing

/-!
# The index depends on the bundle only

Let a four-manifold carry two Riemannian metrics with one orientation and isomorphic bundles, and
let everything agree off a compact set.  Then the deformation operators on one-forms with values in
the bundles have the same index.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.hasSameIndex_forms`: the theorem.
* `FurtherProofs.InstantonKnot.MetricBundle.index_forms_eq`: closed manifolds.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology MatrixOrder
open Set Manifold MeasureTheory Filter
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private theorem formMap_add_left (A B : Matrix (Fin n) (Fin n) ℝ) (U : V →L[ℝ] W) :
    formMap (A + B) U = formMap A U + formMap B U := by
  ext a i
  simp [formMap_apply, add_smul, Finset.sum_add_distrib]

private theorem formMap_smul_left (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (U : V →L[ℝ] W) :
    formMap (c • A) U = c • formMap A U := by
  ext a i
  simp [formMap_apply, mul_smul, Finset.smul_sum]

private theorem formMap_add_right (A : Matrix (Fin n) (Fin n) ℝ) (U U' : V →L[ℝ] W) :
    formMap A (U + U') = formMap A U + formMap A U' := by
  ext a i
  simp [formMap_apply, Finset.sum_add_distrib]

private theorem formMap_smul_right (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (U : V →L[ℝ] W) :
    formMap A (c • U) = c • formMap A U := by
  ext a i
  simp [formMap_apply, Finset.smul_sum, smul_comm c]

variable (V) in
/-- The symbol of the deformation operator for frames changed by the matrices `A` and `B`. -/
private def frameSymbol (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    (PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => V) →L[ℝ] PiLp 2 fun _ : Fin 4 => V :=
  symbolMap (valueSymbol V) ∘L formMap A (formMap B (.id ℝ V))

private theorem frameSymbol_one : frameSymbol V 1 1 = symbolMap (valueSymbol V) := by
  simp [frameSymbol]

/-- The symbol along a segment of metrics. -/
private theorem frameSymbol_segment (H : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) :
    frameSymbol V (1 + t • H) (1 + t • H) = frameSymbol V 1 1 + t • frameSymbol V 1 H +
      t • frameSymbol V H 1 + t ^ 2 • frameSymbol V H H := by
  simp only [frameSymbol, formMap_add_left, formMap_smul_left, formMap_add_right,
    formMap_smul_right, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul]
  module

private theorem valueSymbol_eq (k : Fin 4) :
    valueSymbol V k = formMap (symbolMatrix k) (.id ℝ V) := by
  ext a i
  rw [valueSymbol_apply, formMap_apply]
  rfl

theorem valueTurn_one : PropertyP.valueTurn (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
  rw [valueTurn_eq_sum (one_mem _)]
  simp [Matrix.one_apply, symbolMatrix]

/-- **The symbol in turned frames.** -/
theorem symbolMap_formMap {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (U : V →L[ℝ] V)
    (d : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => V) :
    symbolMap (valueSymbol V) (formMap R (formMap R U) d) =
      formMap (PropertyP.valueTurn R) U (symbolMap (valueSymbol V) d) := by
  simp only [symbolMap_apply, formMap_apply, map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [valueSymbol_eq, formMap_formMap, valueTurn_mul_symbolMatrix hR]
  ext i : 1
  simp [formMap_apply, WithLp.ofLp_sum, Matrix.sum_apply, Finset.sum_smul, mul_smul,
    Finset.smul_sum]
  exact Finset.sum_comm

/-- The symbol in frames which are changed and turned. -/
private theorem symbolMap_formMap_mul {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (U : V →L[ℝ] V) (a : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => V) :
    symbolMap (valueSymbol V) (formMap (R * G) (formMap (R * G) U) a) =
      formMap (PropertyP.valueTurn R) U (frameSymbol V G G a) := by
  have h1 : formMap (R * G) U = formMap R U ∘L formMap G (.id ℝ V) :=
    ContinuousLinearMap.ext fun c => (formMap_formMap R G U (.id ℝ V) c).symm
  rw [h1, ← formMap_formMap, symbolMap_formMap hR]
  rfl

private theorem memLp_frameSymbol {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : X → Matrix (Fin 4) (Fin 4) ℝ} (hA : ∀ i j, StronglyMeasurable fun x => A x i j)
    (hB : ∀ i j, StronglyMeasurable fun x => B x i j) (hA' : ∃ C, ∀ x i j, |A x i j| ≤ C)
    (hB' : ∃ C, ∀ x i j, |B x i j| ≤ C) : MemLp (fun x => frameSymbol V (A x) (B x)) ∞ μ := by
  obtain ⟨C, hC⟩ := hA'
  obtain ⟨C', hC'⟩ := hB'
  have h1 : StronglyMeasurable fun x => frameSymbol V (A x) (B x) :=
    (ContinuousLinearMap.compL ℝ (PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => V) _ _
      (symbolMap (valueSymbol V))).continuous.comp_stronglyMeasurable
        (stronglyMeasurable_formMap hA (stronglyMeasurable_formMap hB stronglyMeasurable_const))
  refine memLp_top_of_bound (f := fun x => frameSymbol V (A x) (B x)) h1.aestronglyMeasurable
    (‖symbolMap (valueSymbol V)‖ * (√(4 : ℕ) *
    ((4 : ℕ) * (|C| * (√(4 : ℕ) * ((4 : ℕ) * (|C'| * 1))))))) (ae_of_all _ fun x => ?_)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_formMap_le (abs_nonneg C)
      (fun i j => (hC x i j).trans (le_abs_self C)) (norm_formMap_le (abs_nonneg C')
        (fun i j => (hC' x i j).trans (le_abs_self C')) ContinuousLinearMap.norm_id_le))
          (norm_nonneg _))

end Algebra

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- The segment from the given metric to another one. -/
def MetricFrame.Stretch.segment (G : T.Stretch) (hG : ∀ x, (G.toFun x).PosDef)
    (t : Icc (0 : ℝ) 1) : T.Stretch where
  toFun x := 1 + (t : ℝ) • (G.toFun x - 1)
  det_pos x := by
    have h1 : 1 + (t : ℝ) • (G.toFun x - 1) = (t : ℝ) • G.toFun x + (1 - (t : ℝ)) • 1 := by
      module
    rw [h1]
    rcases t.2.1.eq_or_lt with h | h
    · simp [← h]
    · exact (((hG x).smul h).add_posSemidef
        (Matrix.PosSemidef.one.smul (sub_nonneg.2 t.2.2))).det_pos
  contMDiffOn k i j := by
    have h1 (x : M) : (T.turn k x * (1 + (t : ℝ) • (G.toFun x - 1)) * (T.turn k x).transpose) i j =
        (1 : Matrix (Fin n) (Fin n) ℝ) i j +
          (t : ℝ) * (G.turned k x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
      have h2 : T.turn k x * (1 + (t : ℝ) • (G.toFun x - 1)) * (T.turn k x).transpose =
          T.turn k x * (T.turn k x).transpose + (t : ℝ) • (G.turned k x -
            T.turn k x * (T.turn k x).transpose) := by
        simp only [MetricFrame.Stretch.turned, mul_add, add_mul, mul_one, Matrix.mul_smul,
          Matrix.smul_mul, mul_sub, sub_mul]
      rw [h2, T.turn_mul_transpose]
      rfl
    simp only [h1]
    exact contMDiffOn_const.add (contMDiffOn_const.mul
      ((G.contMDiffOn_turned k i j).sub contMDiffOn_const))

/-- A metric which is the given one off a compact set is bounded. -/
private theorem exists_abs_apply_le {s : Set M} (G : T.Stretch) (hK : IsCompact sᶜ)
    (h1 : ∀ x ∈ s, G.toFun x = 1) : ∃ C, ∀ x i j, |G.toFun x i j| ≤ C := by
  obtain ⟨C, hC⟩ := G.exists_abs_le hK
  refine ⟨max C 1, fun x i j => ?_⟩
  by_cases hx : x ∈ s
  · rw [h1 x hx, Matrix.one_apply]
    refine le_trans ?_ (le_max_right C 1)
    split_ifs <;> simp
  · exact (hC x hx i j).trans (le_max_left C 1)

end Path

/-- Multiplication by a field which is a polynomial in a parameter is continuous. -/
private theorem continuous_fieldMulL {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : Icc (0 : ℝ) 1 → X → V →L[ℝ] W} {B₀ B₁ B₁' B₂ : X → V →L[ℝ] W}
    (hA : ∀ t, MemLp (A t) ∞ μ) (h0 : MemLp B₀ ∞ μ) (h1 : MemLp B₁ ∞ μ) (h1' : MemLp B₁' ∞ μ)
    (h2 : MemLp B₂ ∞ μ)
    (h : ∀ t x, A t x = B₀ x + (t : ℝ) • B₁ x + (t : ℝ) • B₁' x + (t : ℝ) ^ 2 • B₂ x) :
    Continuous fun t => fieldMulL μ (A t) (hA t) := by
  have h3 (t : Icc (0 : ℝ) 1) : (hA t).toLp (A t) =
      h0.toLp B₀ + (t : ℝ) • h1.toLp B₁ + (t : ℝ) • h1'.toLp B₁' + (t : ℝ) ^ 2 • h2.toLp B₂ := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul,
      ← MemLp.toLp_add, ← MemLp.toLp_add, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all μ (h t))
  simp only [fieldMulL, h3]
  exact (ContinuousLinearMap.continuous _).comp
    (((continuous_const.add (continuous_subtype_val.smul continuous_const)).add
      (continuous_subtype_val.smul continuous_const)).add
        ((continuous_subtype_val.pow 2).smul continuous_const))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {s : Set M}

namespace MetricBundle

/-- The one-forms for another metric. -/
private theorem isChange_stretch {n : ℕ} {T : MetricFrame I M n} (F : MetricBundle T V)
    (G : T.Stretch) (hs : IsOpen s) (hK : IsCompact sᶜ) (h1 : ∀ x ∈ s, G.toFun x = 1) :
    IsChange F.forms (F.stretch G).forms (fun x => formMap (G.toFun x) (.id ℝ V))
      (fun x => formMap (G.toFun x)⁻¹ (.id ℝ V))
      (fun x => formMap (G.toFun x) (formMap (G.toFun x) (.id ℝ V))) sᶜ := by
  have h2 : F.IsCovered (F.stretch G) (.refl M) fun _ => .refl ℝ V := fun k l x hx hk hl =>
    (F.isIdentification_ofSet isOpen_univ).isCovered k l x hx hk hl
  have h3 := isChange_forms (F' := F.stretch G) G (R := fun _ => 1) (fun _ => one_mem _)
    (fun _ _ => stronglyMeasurable_const) (fun i x => by rw [one_mul]; rfl) h2 hs hK
      (F.isIdentification_stretch hs h1) h1 (fun _ _ => rfl) fun _ _ => rfl
  simp only [one_mul] at h3
  exact h3

variable {T : MetricFrame I M 4} {F : MetricBundle T V}

omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- The principal part of an operator of Dirac type. -/
private theorem fieldMulL_comp_jetGradient {n : ℕ} {T : MetricFrame I M n} {F : MetricBundle T V}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {γ : Fin n → V →L[ℝ] W}
    {A : M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} (hA : MemLp A ∞ T.volume)
    (h : ∀ x, A x = symbolMap γ) :
    fieldMulL T.volume A hA ∘L F.jetGradient = F.diracOperator γ 0 := by
  refine ContinuousLinearMap.ext fun J => Lp.ext ?_
  filter_upwards [coeFn_fieldMulL hA (F.jetGradient J), coeFn_diracOperator_zero (γ := γ) J]
    with x h1 h2
  rw [h2, ← symbolMap_apply, ← h x]
  exact h1

omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [FiniteDimensional ℝ V] in
variable (V) in
/-- The symbols along a segment of metrics are bounded fields. -/
private theorem memLp_segment (G : T.Stretch) (hG : ∀ x, (G.toFun x).PosDef) (hK : IsCompact sᶜ)
    (h1 : ∀ x ∈ s, G.toFun x = 1) (t : Icc (0 : ℝ) 1) : (∀ x ∈ s, (G.segment hG t).toFun x = 1) ∧
      MemLp (fun x => frameSymbol V ((G.segment hG t).toFun x) ((G.segment hG t).toFun x)) ∞
        T.volume := by
  have h2 (x) (hx : x ∈ s) : (G.segment hG t).toFun x = 1 := by
    show 1 + (t : ℝ) • (G.toFun x - 1) = 1
    rw [h1 x hx, sub_self, smul_zero, add_zero]
  have h3 := exists_abs_apply_le _ hK h2
  exact ⟨h2, memLp_frameSymbol (G.segment hG t).stronglyMeasurable_apply
    (G.segment hG t).stronglyMeasurable_apply h3 h3⟩

omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [FiniteDimensional ℝ V] in
/-- They depend continuously on the parameter. -/
private theorem continuous_segment (G : T.Stretch) (hG : ∀ x, (G.toFun x).PosDef)
    (hK : IsCompact sᶜ) (h1 : ∀ x ∈ s, G.toFun x = 1) :
    Continuous fun t => fieldMulL T.volume _ (memLp_segment V G hG hK h1 t).2 := by
  have m0 : ∀ i j : Fin 4, StronglyMeasurable fun _ : M => (1 : Matrix (Fin 4) (Fin 4) ℝ) i j :=
    fun _ _ => stronglyMeasurable_const
  have b0 : ∃ C, ∀ (_ : M) (i j : Fin 4), |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ C :=
    ⟨1, fun _ i j => by rw [Matrix.one_apply]; split_ifs <;> simp⟩
  have m1 : ∀ i j, StronglyMeasurable fun x => (G.toFun x - 1) i j := fun i j =>
    (G.stronglyMeasurable_apply i j).sub stronglyMeasurable_const
  have b1 : ∃ C, ∀ x i j, |(G.toFun x - 1) i j| ≤ C := by
    obtain ⟨C, hC⟩ := exists_abs_apply_le G hK h1
    obtain ⟨C', hC'⟩ := b0
    exact ⟨C + C', fun x i j => (abs_sub _ _).trans (add_le_add (hC x i j) (hC' x i j))⟩
  exact continuous_fieldMulL _ (memLp_frameSymbol m0 m0 b0 b0) (memLp_frameSymbol m0 m1 b0 b1)
    (memLp_frameSymbol m1 m0 b1 b0) (memLp_frameSymbol m1 m1 b1 b1) fun t x =>
      frameSymbol_segment _ _

/-- The index is the same for all metrics of a segment. -/
private theorem isFredholm_index_segment (G : T.Stretch) (hG : ∀ x, (G.toFun x).PosDef)
    (hs : IsOpen s) (hK : IsCompact sᶜ) (h1 : ∀ x ∈ s, G.toFun x = 1)
    {A : M → (PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => V) →L[ℝ] PiLp 2 fun _ : Fin 4 => V}
    (hA : MemLp A ∞ T.volume) (hA' : ∀ x, A x = frameSymbol V (G.toFun x) (G.toFun x))
    {b : F.forms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume}
    (hb : F.forms.IsLowerTerm b)
    (hf : IsFredholm (F.forms.diracOperator (valueSymbol V) 0 + b)) :
    IsFredholm (fieldMulL T.volume A hA ∘L F.forms.jetGradient + b) ∧
      (fieldMulL T.volume A hA ∘L F.forms.jetGradient + b).toLinearMap.index =
        (F.forms.diracOperator (valueSymbol V) 0 + b).toLinearMap.index := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have h2 (t : Icc (0 : ℝ) 1) := memLp_segment V G hG hK h1 t
  have h3 (t : Icc (0 : ℝ) 1) := isChange_stretch F (G.segment hG t) hs hK (h2 t).1
  have h4 : fieldMulL T.volume _ (h2 0).2 ∘L F.forms.jetGradient =
      F.forms.diracOperator (valueSymbol V) 0 := fieldMulL_comp_jetGradient _ fun x => by
    have h5 : (G.segment hG 0).toFun x = 1 := by
      show 1 + (0 : ℝ) • (G.toFun x - 1) = 1
      rw [zero_smul, add_zero]
    rw [h5, frameSymbol_one]
  obtain rfl : A = fun x => frameSymbol V ((G.segment hG 1).toFun x) ((G.segment hG 1).toFun x) :=
    funext fun x => by
      have h5 : (G.segment hG 1).toFun x = G.toFun x := by
        show 1 + (1 : ℝ) • (G.toFun x - 1) = G.toFun x
        rw [one_smul, add_sub_cancel]
      rw [h5, hA' x]
  rw [← h4] at hf ⊢
  exact isFredholm_index_eq_of_isChange h3 hK
    (fun t => (F.stretch (G.segment hG t)).isParallelSymbol_valueSymbol) isDiracSymbol_valueSymbol
    (fun t => (h2 t).2) (fun _ _ _ => rfl) (continuous_segment G hG hK h1) (s₀ := 0)
    (fun t x hx => by rw [(h2 t).1 x (notMem_compl_iff.1 hx), (h2 0).1 x (notMem_compl_iff.1 hx)])
      hb hf 1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [FiniteDimensional ℝ V] in
/-- Where the frames agree, the matrices are trivial. -/
private theorem eq_one_of_isIdentification {n : ℕ} {T T' : MetricFrame I M n} (hs : IsOpen s)
    (hF : T.IsIdentification T' (.ofSet s hs)) {G : T.Stretch} {x : M} (hG : (G.toFun x).PosDef)
    {R : M → Matrix (Fin n) (Fin n) ℝ} (hR : R x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hT : ∀ i x, T'.frame i x = ∑ l, (R x * G.toFun x) i l • T.frame l x) (hx : x ∈ s) :
    G.toFun x = 1 ∧ R x = 1 := by
  have h1 (i : Fin n) : T.frame i x = T'.frame i x :=
    (congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L (T.frame i x))
      mfderiv_id).symm.trans (hF.mfderiv_frame i x hx)
  set k := T.index x
  have e (A : Matrix (Fin n) (Fin n) ℝ) : A * (T.turn k x).transpose * T.turn k x = A := by
    rw [Matrix.mul_assoc, transpose_mul_of_mem (T.turn_mem k x), mul_one]
  have h2 : R x * G.toFun x * (T.turn k x).transpose = 1 * (T.turn k x).transpose := by
    refine eq_of_sum_smul_eq ((T.isLocalFrameOn k).linearIndependent (T.mem_source_index x))
      fun i => ?_
    rw [← sum_mul_smul, ← sum_mul_smul, e, e, ← hT, ← h1]
    simp [Matrix.one_apply]
  have h3 : R x * G.toFun x = 1 := by
    have h4 := congrArg (· * T.turn k x) h2
    simpa only [e] using h4
  have h4 : (R x).transpose = G.toFun x := by
    rw [← mul_one (R x).transpose, ← h3, ← Matrix.mul_assoc, transpose_mul_of_mem hR, one_mul]
  have h5 : (G.toFun x).transpose = G.toFun x := by simpa using hG.isHermitian.eq
  have h6 : R x = G.toFun x := by rw [← Matrix.transpose_transpose (R x), h4, h5]
  have h7 : G.toFun x = 1 := by
    rw [← CFC.sqrt_unique (h6 ▸ h3) hG.posSemidef.nonneg, CFC.sqrt_one]
  exact ⟨h7, h6.trans h7⟩

/-- Fields of isomorphisms act on square integrable functions. -/
private theorem exists_lpEquiv {X W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {O O' : X → W →L[ℝ] W} (hO : MemLp O ∞ μ)
    (hO' : MemLp O' ∞ μ) (h : ∀ x w, O' x (O x w) = w) (h' : ∀ x w, O x (O' x w) = w) :
    ∃ e : Lp W 2 μ ≃L[ℝ] Lp W 2 μ, ∀ f, e f =ᵐ[μ] fun x => O x (f x) := by
  refine ⟨.equivOfInverse (fieldMulL μ O hO) (fieldMulL μ O' hO') (fun f => Lp.ext ?_)
    fun f => Lp.ext ?_, coeFn_fieldMulL hO⟩
  · filter_upwards [coeFn_fieldMulL hO' (fieldMulL μ O hO f), coeFn_fieldMulL hO f] with x h1 h2
    rw [h1, h2, h]
  · filter_upwards [coeFn_fieldMulL hO (fieldMulL μ O' hO' f), coeFn_fieldMulL hO' f] with x h1 h2
    rw [h1, h2, h']

omit [FiniteDimensional ℝ V] in
/-- The values of the operator in turned frames. -/
theorem exists_turnLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {R : X → Matrix (Fin 4) (Fin 4) ℝ}
    (hR : ∀ x, R x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hRm : ∀ i l, StronglyMeasurable fun x => R x i l) {U : X → V ≃ₗᵢ[ℝ] V}
    (hU : StronglyMeasurable fun x => (U x : V →L[ℝ] V))
    (hU' : StronglyMeasurable fun x => ((U x).symm : V →L[ℝ] V)) :
    ∃ e : Lp (PiLp 2 fun _ : Fin 4 => V) 2 μ ≃L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => V) 2 μ,
      ∀ f, e f =ᵐ[μ] fun x => formMap (PropertyP.valueTurn (R x)) (U x) (f x) := by
  have h1 (x : X) := valueTurn_mul_transpose (hR x)
  have h2 (x : X) (i l) : |PropertyP.valueTurn (R x) i l| ≤ 1 :=
    entry_norm_bound_of_unitary ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).2 (h1 x)) i l
  have h3 (i l) : StronglyMeasurable fun x => PropertyP.valueTurn (R x) i l := by
    simp only [valueTurn_eq_sum (hR _), Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply]
    exact Finset.stronglyMeasurable_fun_sum _ fun k _ => (hRm k 0).smul
      (Finset.stronglyMeasurable_fun_sum _ fun j _ => stronglyMeasurable_const.mul (hRm j l))
  have h4 {A : X → Matrix (Fin 4) (Fin 4) ℝ} {Q : X → V ≃ₗᵢ[ℝ] V} (hA : ∀ x i l, |A x i l| ≤ 1)
      (hAm : ∀ i l, StronglyMeasurable fun x => A x i l)
      (hQ : StronglyMeasurable fun x => (Q x : V →L[ℝ] V)) :
      MemLp (fun x => formMap (A x) (Q x : V →L[ℝ] V)) ∞ μ :=
    memLp_top_of_bound (f := fun x => formMap (A x) (Q x : V →L[ℝ] V))
      (stronglyMeasurable_formMap hAm hQ).aestronglyMeasurable (√(4 : ℕ) * ((4 : ℕ) * (1 * 1)))
        (ae_of_all _ fun x => norm_formMap_le zero_le_one (hA x)
          (Q x).toLinearIsometry.norm_toContinuousLinearMap_le)
  refine exists_lpEquiv (h4 h2 h3 hU) (h4 (A := fun x => (PropertyP.valueTurn (R x)).transpose)
    (Q := fun x => (U x).symm) (fun x i l => h2 x l i) (fun i l => h3 l i) hU') (fun x w => ?_)
      fun x w => ?_
  · rw [formMap_formMap, mul_eq_one_comm.1 (h1 x)]
    simp
  · rw [formMap_formMap, h1 x]
    simp

variable {T' : MetricFrame I M 4} {F' : MetricBundle T' V} {U : M → V ≃ₗᵢ[ℝ] V}

/-- The theorem for given matrices of the frames. -/
private theorem hasSameIndex_forms_of_frame (G : T.Stretch)
    {R : M → Matrix (Fin 4) (Fin 4) ℝ} (hG : ∀ x, (G.toFun x).PosDef)
    (hR : ∀ x, R x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hRm : ∀ i l, StronglyMeasurable fun x => R x i l)
    (hT : ∀ i x, T'.frame i x = ∑ l, (R x * G.toFun x) i l • T.frame l x)
    (hU : F.IsCovered F' (.refl M) U) (hs : IsOpen s) (hK : IsCompact sᶜ)
    (hF : F.IsIdentification F' (.ofSet s hs)) (hG1 : ∀ x ∈ s, G.toFun x = 1)
    (hR1 : ∀ x ∈ s, R x = 1) (hU1 : ∀ x ∈ s, U x = .refl ℝ V)
    (hA : MemLp (fun x => frameSymbol V (G.toFun x) (G.toFun x)) ∞ T.volume)
    {e : Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume ≃L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume}
    (he : ∀ f, e f =ᵐ[T.volume] fun x => formMap (PropertyP.valueTurn (R x)) (U x) (f x)) :
    F.forms.HasSameIndex F'.forms (valueSymbol V) s := by
  have h1 := fun (x : M) a => symbolMap_formMap_mul (V := V) (hR x) (G.toFun x) (U x) a
  have h2 := isChange_forms G hR hRm hT hU hs hK hF hG1 hR1 hU1
  have h3 (x) (hx : x ∈ s) (p : PiLp 2 fun _ : Fin 4 => V) :
      formMap (R x * G.toFun x) (U x) p = p := by
    rw [hG1 x hx, hR1 x hx, hU1 x hx]
    simp
  have h4 (x) (hx : x ∈ s) (p : PiLp 2 fun _ : Fin 4 => V) :
      formMap (PropertyP.valueTurn (R x)) (U x) p = p := by
    rw [hR1 x hx, hU1 x hx, valueTurn_one]
    simp
  exact h2.hasSameIndex hK
    (O := fun x => formMap (PropertyP.valueTurn (R x)) (U x)) hA he h1 h3 h4
      fun b hb hf => isFredholm_index_segment G hG hs hK hG1 hA (fun _ => rfl) hb hf

/-- **The index of the deformation operator depends on the bundle only**: it is the same for two
metrics and two connections which agree on the open set `s` with a compact complement, for all terms
of lower order which correspond up to compact operators. -/
theorem hasSameIndex_forms (hT : T'.IsPositive T (.refl M)) (hU : F.IsCovered F' (.refl M) U)
    (hs : IsOpen s) (hK : IsCompact sᶜ) (hF : F.IsIdentification F' (.ofSet s hs))
    (hU1 : ∀ x ∈ s, U x = .refl ℝ V) :
    F.forms.HasSameIndex F'.forms (valueSymbol V) s :=
  hT.exists_posDef.elim fun G h => h.elim fun _ ⟨hG, hR, hRm, hGR⟩ =>
    have h1 (x) (hx : x ∈ s) :=
      eq_one_of_isIdentification hs hF.toIsIdentification (hG x) (hR x) hGR hx
    have h2 := exists_abs_apply_le G hK fun x hx => (h1 x hx).1
    have hA := memLp_frameSymbol G.stronglyMeasurable_apply G.stronglyMeasurable_apply h2 h2
    have hU' := (hU.symm contMDiff_id.contMDiffOn).stronglyMeasurable
    (exists_turnLp (μ := T.volume) hR hRm hU.stronglyMeasurable hU').elim fun _ he =>
      hasSameIndex_forms_of_frame G hG hR hRm hGR hU hs hK hF (fun x hx => (h1 x hx).1)
        (fun x hx => (h1 x hx).2) hU1 hA he

/-- **The index of the deformation operator on a closed manifold** is the same for all metrics, all
connections and all terms of order zero. -/
theorem index_forms_eq [CompactSpace M] (hT : T'.IsPositive T (.refl M))
    (hU : F.IsCovered F' (.refl M) U)
    (B : Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume →L[ℝ]
      Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume)
    (B' : Lp (PiLp 2 fun _ : Fin 4 => V) 2 T'.volume →L[ℝ]
      Lp (PiLp 2 fun _ : Fin 4 => V) 2 T'.volume) :
    (F'.forms.diracOperator (valueSymbol V) B').toLinearMap.index =
      (F.forms.diracOperator (valueSymbol V) B).toLinearMap.index :=
  (hasSameIndex_forms hT hU isOpen_empty (by simpa using isCompact_univ)
    ⟨⟨fun _ h => h.elim, fun _ h => h.elim, fun _ _ h => h.elim⟩, fun h => h.elim,
      fun _ _ h => h.elim⟩ fun _ h => h.elim).index_eq B B'
    (F.isParallelSymbol_valueSymbol.isFredholm_of_compactSpace isDiracSymbol_valueSymbol B).1

end MetricBundle

end FurtherProofs.InstantonKnot
