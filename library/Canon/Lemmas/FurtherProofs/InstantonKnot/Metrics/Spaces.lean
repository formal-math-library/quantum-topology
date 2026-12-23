/-
Sections of class `L²_1` for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Difference
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.JetMap

/-!
# The spaces of sections for another metric

For two Riemannian metrics which are equal off a compact set the sections and the one-forms of class
`L²_1` are the same.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.componentMap`: the change of the components of
  one-forms, at a point.
* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.componentEquiv`: the same as an equivalence.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.exists_volume_le`: the volumes.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_isJetField_stretch`: sections of class `L²_1`.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_isJetField_forms`: one-forms of class `L²_1`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace Matrix
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ E] in
/-- The rotations to a gauge are measurable. -/
theorem MetricFrame.stronglyMeasurable_turn_apply [MeasurableSpace M] [BorelSpace M]
    (T : MetricFrame I M n) (k : T.Index) (i j : Fin n) :
    StronglyMeasurable fun x => T.turn k x i j := by
  have h := T.measurable_turn k i j
  rw [← BorelSpace.measurable_eq (α := M)] at h
  exact h.stronglyMeasurable

namespace MetricFrame.Stretch

omit [FiniteDimensional ℝ E] in
/-- The matrices of another metric in terms of those in a gauge. -/
theorem toFun_eq_sum (G : T.Stretch) (k : T.Index) (x : M) (i j : Fin n) :
    G.toFun x i j = ∑ a, ∑ b, T.turn k x a i * G.turned k x a b * T.turn k x b j := by
  have h : G.toFun x = (T.turn k x)ᵀ * G.turned k x * T.turn k x := by
    rw [Matrix.mul_assoc, G.turned_mul_turn, ← Matrix.mul_assoc,
      transpose_mul_of_mem (T.turn_mem k x), one_mul]
  rw [h, Finset.sum_comm]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

omit [FiniteDimensional ℝ E] in
/-- The matrices of another metric are bounded on compact sets. -/
theorem exists_abs_le (G : T.Stretch) {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ i j, |G.toFun x i j| ≤ C := by
  refine hK.induction_on (p := fun K => ∃ C : ℝ, ∀ x ∈ K, ∀ i j, |G.toFun x i j| ≤ C)
    ⟨0, fun x hx => hx.elim⟩ (fun s s' h ⟨C, hC⟩ => ⟨C, fun x hx => hC x (h hx)⟩)
    (fun s s' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun x hx i j => hx.elim
      (fun h => (hC x h i j).trans (le_max_left _ _))
      fun h => (hC' x h i j).trans (le_max_right _ _)⟩) fun x₀ _ => ?_
  set k := T.index x₀
  have hk := (T.isOpen_source k).mem_nhds (T.mem_source_index x₀)
  have h1 : ContinuousAt (fun x => ∑ a, ∑ b, |G.turned k x a b|) x₀ :=
    tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      ((G.contMDiffOn_turned k a b).contMDiffAt hk).continuousAt.abs
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (h1.eventually_lt_const (lt_add_one _)), _,
    fun x (hx : _ < _) i j => le_trans ?_ hx.le⟩
  rw [G.toFun_eq_sum k]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
  rw [abs_mul, abs_mul]
  have h4 := T.abs_turn_apply_le k x a i
  have h5 := T.abs_turn_apply_le k x b j
  calc _ ≤ 1 * |G.turned k x a b| * 1 := by gcongr
    _ = _ := by ring

omit [FiniteDimensional ℝ E] in
/-- The matrices of another metric are measurable. -/
theorem stronglyMeasurable_apply [MeasurableSpace M] [BorelSpace M] (G : T.Stretch) (i j : Fin n) :
    StronglyMeasurable fun x => G.toFun x i j := by
  classical
  refine T.stronglyMeasurable_of_forall fun k => ⟨fun x => ∑ a, ∑ b, T.turn k x a i *
    (T.source k).piecewise (fun x => G.turned k x a b) 0 x * T.turn k x b j, ?_, fun x hx => ?_⟩
  · have h := T.stronglyMeasurable_turn_apply k
    exact Finset.stronglyMeasurable_fun_sum _ fun a _ => Finset.stronglyMeasurable_fun_sum _
      fun b _ => ((h a i).mul ((G.contMDiffOn_turned k a b).continuousOn.measurable_piecewise
        continuousOn_const (T.isOpen_source k).measurableSet).stronglyMeasurable).mul (h b j)
  · simp only [piecewise_eq_of_mem _ _ _ hx]
    exact (G.toFun_eq_sum k x i j).symm

end MetricFrame.Stretch

namespace MetricBundle

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace H M] in
/-- The length of a one-form is bounded by those of its components. -/
theorem norm_le_of_forall {a : PiLp 2 fun _ : Fin n => V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖a i‖ ≤ c) : ‖a‖ ≤ √n * c := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt n.cast_nonneg]
  refine (Finset.sum_le_card_nsmul _ _ (c ^ 2) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans_eq ?_
  simp

end MetricBundle

namespace MetricFrame.Stretch

variable (G : T.Stretch) {K : Set M}

section Components

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

variable (V) in
/-- The change of the components of one-forms at a point. -/
def componentMap (x : M) : (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => V :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => ∑ j, G.toFun x i j • PiLp.proj 2 (fun _ : Fin n => V) j

/-- The value of the change of the components. -/
theorem componentMap_apply (a : M → PiLp 2 fun _ : Fin n => V) (x : M) :
    G.componentMap V x (a x) = G.components a x := by
  ext i : 1
  simp [componentMap, components_apply]

/-- The size of the change of the components. -/
theorem norm_componentMap_le {x : M} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i j, |G.toFun x i j| ≤ C) :
    ‖G.componentMap V x‖ ≤ √n * (n * C) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  rw [G.componentMap_apply (fun _ => a), mul_assoc]
  refine MetricBundle.norm_le_of_forall (by positivity) fun i => ?_
  refine (norm_sum_le_of_le (n := fun _ => C * ‖a‖) _ fun j _ => ?_).trans_eq
    (by simp; ring : ∑ _j : Fin n, C * ‖a‖ = n * C * ‖a‖)
  rw [norm_smul]
  exact mul_le_mul (h i j) (PiLp.norm_apply_le a j) (norm_nonneg _) hC

/-- The way back is inverse to the change of the components on both sides. -/
theorem components_components_inv (a : M → PiLp 2 fun _ : Fin n => V) :
    G.components (G.inv.components a) = a := by
  funext x
  ext i : 1
  have h := sum_mul_smul (G.toFun x) (G.toFun x)⁻¹ (fun j => a x j) i
  rw [Matrix.mul_nonsing_inv _ (G.det_pos x).ne'.isUnit] at h
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h
  exact h.symm

variable (V) in
/-- The change of the components of one-forms at a point and the way back. -/
def componentEquiv (x : M) : (PiLp 2 fun _ : Fin n => V) ≃L[ℝ] PiLp 2 fun _ : Fin n => V :=
  .equivOfInverse (G.componentMap V x) (G.inv.componentMap V x)
    (fun a => by
      rw [G.inv.componentMap_apply fun y => G.componentMap V y a]
      simp only [G.componentMap_apply fun _ => a]
      exact congrFun (G.components_inv _) x)
    fun a => by
      rw [G.componentMap_apply fun y => G.inv.componentMap V y a]
      simp only [G.inv.componentMap_apply fun _ => a]
      exact congrFun (G.components_components_inv _) x

/-- The values of the change of the components. -/
theorem componentEquiv_apply (a : M → PiLp 2 fun _ : Fin n => V) (x : M) :
    G.componentEquiv V x (a x) = G.components a x := G.componentMap_apply a x

end Components

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]

variable {G} in
/-- The volumes of two metrics are bounded by each other if the determinants are bounded. -/
theorem volume_le_smul {C : ℝ≥0} (hC : ∀ x, (G.toFun x).det ≤ C ∧ (G.toFun x).det⁻¹ ≤ C) :
    (T.stretch G).volume ≤ (C : ℝ≥0∞) • T.volume ∧
      T.volume ≤ (C : ℝ≥0∞) • (T.stretch G).volume := by
  constructor
  · rw [volume_stretch, ← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_of_le_toReal (hC x).2)
  · refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.smul_apply, volume_stretch, withDensity_apply _ hs, smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← setLIntegral_one]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, one_le_div (G.det_pos x)]
    exact (hC x).1

/-- **The volumes of two metrics which are equal off a compact set** are bounded by each other. -/
theorem exists_volume_le (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1) : ∃ C : ℝ≥0, 1 ≤ C ∧
    (T.stretch G).volume ≤ (C : ℝ≥0∞) • T.volume ∧
      T.volume ≤ (C : ℝ≥0∞) • (T.stretch G).volume := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn G.continuous_det.continuousOn
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn
    (G.continuous_det.inv₀ fun x => (G.det_pos x).ne').continuousOn
  set B : ℝ≥0 := 1 + C.toNNReal + C'.toNNReal with hBdef
  have hB : (B : ℝ) = 1 + max C 0 + max C' 0 := by simp [hBdef]
  refine ⟨B, (le_add_of_nonneg_right zero_le).trans (le_of_eq (add_assoc _ _ _).symm),
    volume_le_smul fun x => ?_⟩
  have h1 := le_max_left C 0
  have h2 := le_max_right C 0
  have h3 := le_max_left C' 0
  have h4 := le_max_right C' 0
  by_cases hx : x ∈ K
  · exact ⟨(le_abs_self _).trans ((hC x hx).trans (by linarith)),
      (le_abs_self _).trans ((hC' x hx).trans (by linarith))⟩
  · rw [h x hx, Matrix.det_one, inv_one]
    constructor <;> linarith

end MetricFrame.Stretch

namespace MetricBundle

variable {G : T.Stretch} {K U : Set M} (F : MetricBundle T V)

omit [FiniteDimensional ℝ E] in
/-- A bundle is the same for two metrics where these agree. -/
theorem isIdentification_stretch (hU : IsOpen U) (h : ∀ x ∈ U, G.toFun x = 1) :
    F.IsIdentification (F.stretch G) (OpenPartialHomeomorph.ofSet U hU) := by
  refine isIdentification_of_gauge ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn,
    fun i x hx => ?_⟩ id (fun k x _ hk => hk) (fun _ _ _ => rfl) fun k i x hx => ?_
  · show mfderiv I I id x (T.frame i x) = ∑ l, G.toFun x i l • T.frame l x
    rw [mfderiv_id, h x hx]
    simp [Matrix.one_apply]
  · show ∑ l, G.toFun x i l • F.form k l x = F.form k i x
    rw [h x hx]
    simp [Matrix.one_apply]

/-- The covariant derivative of a one-form is the same for two metrics where these agree. -/
theorem gradient_components (hU : IsOpen U) (h : ∀ x ∈ U, G.toFun x = 1)
    {a : M → PiLp 2 fun _ : Fin n => V} {x : M} (ha : F.forms.IsSmoothAt a x) (hx : x ∈ U) :
    (F.stretch G).forms.gradient (G.components a) x = F.forms.gradient a x := by
  have h1 := (F.isIdentification_stretch hU h).forms
  have h2 : G.components a =ᶠ[𝓝 x] a := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [← G.componentMap_apply]
    ext i : 1
    rw [G.componentMap_apply, G.components_apply, h y hy]
    simp [Matrix.one_apply]
  ext i : 1
  have h3 := h1.deriv_comp (f := G.components a) hx
    (((F.isSmoothAt_components G).2 ha).eventually_isDiffAt.self_of_nhds) i
  exact h3.symm.trans (deriv_congr_of_eventuallyEq h2 i)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

variable [SigmaCompactSpace M]

omit F in
/-- A field of linear maps acts on sections of class `L²_1` if it does so off a compact set. -/
theorem exists_isJetField {F : MetricBundle T V} {T' : MetricFrame I M n}
    {S : M → Matrix (Fin n) (Fin n) ℝ} (hS : ∀ i x, T'.frame i x = ∑ l, S x i l • T.frame l x)
    (hSm : ∀ i l, StronglyMeasurable fun x => S x i l)
    (hSb : ∀ K, IsCompact K → ∃ C, ∀ x ∈ K, ∀ i l, |S x i l| ≤ C)
    {F' : MetricBundle T' W} {Y : M → V →L[ℝ] W}
    (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) {C₀ : ℝ≥0} (hC₀ : 1 ≤ C₀)
    (hν : T'.volume ≤ (C₀ : ℝ≥0∞) • T.volume) (hK : IsCompact K) {B' : ℝ}
    (hB' : ∀ x ∈ K, ‖Y x‖ ≤ B') (h : ∀ x ∉ K, ‖Y x‖ ≤ 1 ∧
      ∀ u, F.IsSmooth u → ‖F'.gradient (fun y => Y y (u y)) x‖ = ‖F.gradient u x‖) :
    ∃ C, IsJetField F F' Y C := by
  obtain ⟨R, -, hR, hd⟩ := exists_deriv_field hS hSm hSb hY
  obtain ⟨B, hB⟩ := hSb K hK
  obtain ⟨C, hC⟩ := hR K hK
  set D : ℝ := √n * (n * (|B| * |B'|) + |C|)
  have hD (x) (hx : x ∈ K) (u) (hu : F.IsSmooth u) :
      ‖F'.gradient (fun y => Y y (u y)) x‖ ≤ D * (‖F.gradient u x‖ + ‖u x‖) := by
    refine (norm_le_of_forall (c := n * (|B| * |B'| * ‖F.gradient u x‖) + |C| * ‖u x‖)
      (by positivity) fun i => ?_).trans ?_
    · refine ((congrArg norm ((hd x u (hu.isDiffAt x)).2 i)).trans_le (norm_add_le _ _)).trans
        (add_le_add ((norm_sum_le_of_le (n := fun _ => |B| * |B'| * ‖F.gradient u x‖) _
          fun l _ => ?_).trans_eq (by simp)) ?_)
      · rw [norm_smul, mul_assoc]
        exact mul_le_mul ((hB x hx i l).trans (le_abs_self _)) (((Y x).le_opNorm _).trans
          (mul_le_mul ((hB' x hx).trans (le_abs_self _)) (PiLp.norm_apply_le (F.gradient u x) l)
            (norm_nonneg _) (abs_nonneg _))) (norm_nonneg _) (abs_nonneg _)
      · exact (R i x).le_of_opNorm_le ((hC x hx i).trans (le_abs_self _)) _
    · have h1 : 0 ≤ n * (|B| * |B'|) * ‖u x‖ + |C| * ‖F.gradient u x‖ := by positivity
      calc _ ≤ √n * ((n * (|B| * |B'|) + |C|) * (‖F.gradient u x‖ + ‖u x‖)) := by
            gcongr
            linarith
        _ = _ := (mul_assoc _ _ _).symm
  have hD0 : 0 ≤ D := by positivity
  have h1 : (1 : ℝ) ≤ C₀ := hC₀
  have h2 : ((C₀ + D.toNNReal + B'.toNNReal : ℝ≥0) : ℝ) = C₀ + D + max B' 0 := by simp [hD0]
  have h3 := le_max_left B' 0
  have h4 := le_max_right B' 0
  refine ⟨C₀ + D.toNNReal + B'.toNNReal, hν.trans ?_, hC₀.trans ((le_add_of_nonneg_right
    zero_le).trans (le_of_eq (add_assoc _ _ _).symm)), fun hu => hY _ hu, fun x => ?_,
      fun {u} x hu => ?_⟩
  · refine Measure.le_iff'.2 fun s => ?_
    rw [Measure.smul_apply, Measure.smul_apply]
    refine mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _
    exact (le_add_of_nonneg_right zero_le).trans (le_of_eq (add_assoc _ _ _).symm)
  · rw [h2]
    by_cases hx : x ∈ K
    · exact (hB' x hx).trans (by linarith)
    · exact (h x hx).1.trans (by linarith)
  · rw [h2]
    by_cases hx : x ∈ K
    · refine (hD x hx u hu).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [(h x hx).2 u hu]
      refine (le_add_of_nonneg_right (norm_nonneg (u x))).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] in
/-- The old frames in terms of the new ones. -/
private theorem frame_eq_sum_inv (G : T.Stretch) (i : Fin n) (x : M) :
    T.frame i x = ∑ l, G.inv.toFun x i l • (T.stretch G).frame l x := by
  have h1 := sum_mul_smul (G.toFun x)⁻¹ (G.toFun x) (fun j => T.frame j x) i
  rw [Matrix.nonsing_inv_mul _ (G.det_pos x).ne'.isUnit] at h1
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h1
  exact h1

variable [BoundarylessManifold I M] (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1)
include hK h

/-- **Sections of class `L²_1` for two metrics** which are equal off a compact set. -/
theorem exists_isJetField_stretch :
    (∃ C, IsJetField F (F.stretch G) (fun _ => ContinuousLinearMap.id ℝ V) C) ∧
      ∃ C, IsJetField (F.stretch G) F (fun _ => ContinuousLinearMap.id ℝ V) C := by
  obtain ⟨C₀, h1, h2, h3⟩ := G.exists_volume_le hK h
  have h4 (x) (hx : x ∉ K) (u : M → V) : (F.stretch G).gradient u x = F.gradient u x := by
    rw [F.gradient_stretch G]
    ext i : 1
    rw [G.components_apply, h x hx]
    simp [Matrix.one_apply]
  exact ⟨exists_isJetField (S := G.toFun) (fun _ _ => rfl) G.stronglyMeasurable_apply
    (fun _ => G.exists_abs_le) (fun u hu => hu) h1 h2 hK
    (fun _ _ => ContinuousLinearMap.norm_id_le) fun x hx => ⟨ContinuousLinearMap.norm_id_le,
      fun u _ => congrArg norm (h4 x hx u)⟩,
    exists_isJetField (frame_eq_sum_inv G) G.inv.stronglyMeasurable_apply
    (fun _ => G.inv.exists_abs_le) (fun u hu => hu) h1 h3 hK
    (fun _ _ => ContinuousLinearMap.norm_id_le) fun x hx => ⟨ContinuousLinearMap.norm_id_le,
      fun u _ => congrArg norm (h4 x hx u).symm⟩⟩

/-- **One-forms of class `L²_1` for two metrics** which are equal off a compact set. -/
theorem exists_isJetField_forms :
    (∃ C, IsJetField F.forms (F.stretch G).forms (G.componentMap V) C) ∧
      ∃ C, IsJetField (F.stretch G).forms F.forms (G.inv.componentMap V) C := by
  obtain ⟨C₀, h1, h2, h3⟩ := G.exists_volume_le hK h
  obtain ⟨B, hB⟩ := G.exists_abs_le hK
  obtain ⟨B', hB'⟩ := G.inv.exists_abs_le hK
  have hU := hK.isClosed.isOpen_compl
  have hid {T : MetricFrame I M n} (G : T.Stretch) {x : M} (hx : G.toFun x = 1) :
      G.componentMap V x = ContinuousLinearMap.id ℝ _ := by
    refine ContinuousLinearMap.ext fun a => PiLp.ext fun i => ?_
    rw [G.componentMap_apply (fun _ => a), G.components_apply, hx]
    simp [Matrix.one_apply]
  have hinv (x) (hx : x ∉ K) : G.inv.toFun x = 1 := by
    show (G.toFun x)⁻¹ = 1
    rw [h x hx, inv_one]
  constructor
  · refine exists_isJetField (S := G.toFun) (fun _ _ => rfl) G.stronglyMeasurable_apply
      (fun _ => G.exists_abs_le) (fun a ha => ?_) h1 h2 hK
      (B' := √n * (n * |B|)) (fun x hx => G.norm_componentMap_le (abs_nonneg _)
        fun i j => (hB x hx i j).trans (le_abs_self _)) fun x hx => ⟨?_, fun a ha => ?_⟩
    · simp only [G.componentMap_apply]
      exact (F.isSmooth_components G).2 ha
    · rw [hid G (h x hx)]
      exact ContinuousLinearMap.norm_id_le
    · simp only [G.componentMap_apply]
      exact congrArg norm (F.gradient_components hU h (isSmooth_iff.1 ha x) hx)
  · have hsm {a : M → PiLp 2 fun _ : Fin n => V} (ha : (F.stretch G).forms.IsSmooth a) :
        F.forms.IsSmooth (G.inv.components a) := by
      rw [← F.isSmooth_components G, G.components_components_inv]
      exact ha
    refine exists_isJetField (S := G.inv.toFun) (frame_eq_sum_inv G) G.inv.stronglyMeasurable_apply
      (fun _ => G.inv.exists_abs_le) (fun a ha => ?_) h1 h3 hK
      (B' := √n * (n * |B'|)) (fun x hx => G.inv.norm_componentMap_le (abs_nonneg _)
        fun i j => (hB' x hx i j).trans (le_abs_self _)) fun x hx => ⟨?_, fun a ha => ?_⟩
    · simp only [G.inv.componentMap_apply]
      exact hsm ha
    · rw [hid G.inv (hinv x hx)]
      exact ContinuousLinearMap.norm_id_le
    · simp only [G.inv.componentMap_apply]
      have h5 := F.gradient_components hU h (isSmooth_iff.1 (hsm ha) x) hx
      rw [G.components_components_inv] at h5
      exact congrArg norm h5.symm

end MetricBundle

end FurtherProofs.InstantonKnot
