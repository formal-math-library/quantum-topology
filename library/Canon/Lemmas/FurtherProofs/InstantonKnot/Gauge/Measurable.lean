/-
Smooth sections are measurable and have a continuous length.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Piece
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# Smooth sections and the volume

The frames of the manifold and of the fibres need not be continuous, but they are measurable.  So a
smooth section and its covariant derivatives are measurable functions, and their length is
continuous.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.continuous_norm`: the length is continuous.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.contMDiffOn_deriv`: the covariant derivative
  along the frame of a gauge is smooth in the gauge.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.stronglyMeasurable`,
  `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.stronglyMeasurable_deriv`: smooth sections
  and their covariant derivatives are measurable.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.memLp_restrict`,
  `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.memLp_deriv_restrict`: they are in every
  Lebesgue space on compact sets.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V} {f : M → V}

/-- **The length of a smooth section is continuous.** -/
theorem IsSmooth.continuous_norm (hf : F.IsSmooth f) : Continuous fun x => ‖f x‖ :=
  continuous_iff_continuousAt.2 fun x => by
    have hx := (T.isOpen_source (T.index x)).mem_nhds (T.mem_source_index x)
    refine (((hf (T.index x)).contMDiffAt hx).continuousAt.norm).congr
      (Filter.Eventually.of_forall fun y => ?_)
    exact (F.turn (T.index x) y).norm_map (f y)

/-- The covariant derivatives vanish outside the support of a section. -/
theorem deriv_eq_zero_of_notMem_tsupport (i : Fin n) {x : M} (hx : x ∉ tsupport f) :
    F.deriv i f x = 0 := by
  have h : F.read (T.index x) f =ᶠ[𝓝 x] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => by
      rw [read, hy, Pi.zero_apply, map_zero]
  rw [deriv, frameDeriv, h.mfderiv_eq, h.self_of_nhds, mfderiv_const]
  exact (congrArg (F.turn (T.index x) x).symm ((zero_add _).trans (map_zero _))).trans (map_zero _)

variable [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ V]

/-- The rotation to a gauge of a measurable function is measurable. -/
theorem stronglyMeasurable_turn (F : MetricBundle T V) (k : T.Index) (hf : StronglyMeasurable f) :
    StronglyMeasurable fun x => F.turn k x (f x) := by
  have hp (p : V) : StronglyMeasurable fun x => F.turn k x p := by
    borelize V
    have h := F.measurable_turn k p
    rw [← BorelSpace.measurable_eq (α := M)] at h
    exact h.stronglyMeasurable
  let b := stdOrthonormalBasis ℝ V
  have h : (fun x => F.turn k x (f x)) = fun x => ∑ j, ⟪b j, f x⟫ • F.turn k x (b j) :=
    funext fun x => by
      conv_lhs => rw [← b.sum_repr (f x), map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, b.repr_apply_apply]
  rw [h]
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ =>
    (stronglyMeasurable_const.inner hf).smul (hp _)

/-- The rotation from a gauge of a measurable function is measurable. -/
theorem stronglyMeasurable_turn_symm (F : MetricBundle T V) (k : T.Index)
    (hf : StronglyMeasurable f) : StronglyMeasurable fun x => (F.turn k x).symm (f x) := by
  let b := stdOrthonormalBasis ℝ V
  have h : (fun x => (F.turn k x).symm (f x)) = fun x => ∑ j, ⟪F.turn k x (b j), f x⟫ • b j :=
    funext fun x => by
      conv_lhs => rw [← b.sum_repr ((F.turn k x).symm (f x))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [b.repr_apply_apply, ← (F.turn k x).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rw [h]
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ =>
    ((F.stronglyMeasurable_turn k stronglyMeasurable_const).inner hf).smul_const _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A function is measurable if it agrees on the domain of each gauge with a measurable function. -/
theorem _root_.FurtherProofs.InstantonKnot.MetricFrame.stronglyMeasurable_of_forall
    [SecondCountableTopology V] (T : MetricFrame I M n)
    (h : ∀ k, ∃ g : M → V, StronglyMeasurable g ∧ ∀ x ∈ T.source k, g x = f x) :
    StronglyMeasurable f := by
  have := T.countable_index
  choose g hg hgf using h
  borelize V
  refine (measurable_of_isOpen fun s hs => ?_).stronglyMeasurable
  have h : f ⁻¹' s = ⋃ k, T.source k ∩ g k ⁻¹' s := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage]
    refine ⟨fun h => ?_, fun ⟨k, h1, h2⟩ => by rwa [hgf k x h1] at h2⟩
    obtain ⟨k, hk⟩ := T.exists_mem_source x
    exact ⟨k, hk, by rwa [hgf k x hk]⟩
  rw [h]
  exact MeasurableSet.iUnion fun k =>
    (T.isOpen_source k).measurableSet.inter ((hg k).measurable hs.measurableSet)

/-- A continuous function on the domain of a gauge, turned back from the gauge. -/
private theorem exists_stronglyMeasurable (F : MetricBundle T V) (k : T.Index)
    (hf : ContinuousOn f (T.source k)) :
    ∃ g : M → V, StronglyMeasurable g ∧ ∀ x ∈ T.source k, g x = (F.turn k x).symm (f x) := by
  classical
  refine ⟨_, F.stronglyMeasurable_turn_symm k (f := (T.source k).piecewise f fun _ => 0) ?_,
    fun x hx => by rw [piecewise_eq_of_mem _ _ _ hx]⟩
  borelize V
  exact (hf.measurable_piecewise continuousOn_const (T.isOpen_source k).measurableSet)
    |>.stronglyMeasurable

/-- **Smooth sections are measurable.** -/
theorem IsSmooth.stronglyMeasurable (hf : F.IsSmooth f) : StronglyMeasurable f :=
  T.stronglyMeasurable_of_forall fun k => by
    obtain ⟨g, hg, h⟩ := exists_stronglyMeasurable F k (hf k).continuousOn
    exact ⟨g, hg, fun x hx => (h x hx).trans ((F.turn k x).symm_apply_apply (f x))⟩

section Derivative

variable [FiniteDimensional ℝ E]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The covariant derivative along the frame of a gauge** is smooth in the gauge. -/
theorem IsSmooth.contMDiffOn_deriv (hf : F.IsSmooth f) (k : T.Index) (i : Fin n) :
    ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => ∑ j, T.turn k x i j • F.turn k x (F.deriv j f x))
      (T.source k) := fun x hx => by
  have hread (y : T.piece k) : MDifferentiableAt I 𝓘(ℝ, V) (F.read k f) y :=
    (hf.contMDiffAt y.2).mdifferentiableAt (by simp)
  have h1 : ContMDiff I 𝓘(ℝ, V) ∞ fun y : T.piece k =>
      ∑ j, T.turn k y i j • frameDeriv T.frame j (F.read k f) y := by
    refine (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn
      (T.isLocalFrameOn_gaugeFrame k) i) (w := fun y : T.piece k => F.read k f y)
      fun y => contMDiffAt_subtype_iff.2 (hf.contMDiffAt y.2)).congr fun y => ?_
    exact (T.frameDeriv_gaugeFrame k (hread y) i).symm
  have h2 : ContMDiffAt I 𝓘(ℝ, V) ∞
      (fun y => ∑ j, T.turn k y i j • F.form k j y (F.read k f y)) x := by
    let b := stdOrthonormalBasis ℝ V
    have h (y : M) : ∑ j, T.turn k y i j • F.form k j y (F.read k f y) =
        ∑ l, ⟪b l, F.read k f y⟫ • ∑ j, T.turn k y i j • F.form k j y (b l) := by
      conv_lhs => rw [← b.sum_repr (F.read k f y)]
      simp only [map_sum, map_smul, Finset.smul_sum, b.repr_apply_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    simp only [h]
    exact contMDiffAt_finsetSum fun l _ =>
      ((innerSL ℝ (b l)).contMDiff.contMDiffAt.comp x (hf.contMDiffAt hx)).smul
        ((F.contMDiffOn_form k i (b l)).contMDiffAt ((T.isOpen_source k).mem_nhds hx))
  have h3 : ContMDiffAt I 𝓘(ℝ, V) ∞
      (fun y => ∑ j, T.turn k y i j • frameDeriv T.frame j (F.read k f) y) x :=
    (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : T.piece k))).1 (h1 ⟨x, hx⟩)
  have heq (y : M) (hy : y ∈ T.source k) : ∑ j, T.turn k y i j • F.turn k y (F.deriv j f y) =
      ∑ j, T.turn k y i j • frameDeriv T.frame j (F.read k f) y +
        ∑ j, T.turn k y i j • F.form k j y (F.read k f y) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [turn_deriv hy (hf.isDiffAt y), smul_add]
  exact (h3.add h2).contMDiffWithinAt.congr heq (heq x hx)

omit [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
/-- The rotation of the frame is undone by its transpose. -/
private theorem sum_turn_smul (T : MetricFrame I M n) (k : T.Index) (x : M) (v : Fin n → V)
    (j : Fin n) : ∑ i, T.turn k x i j • ∑ l, T.turn k x i l • v l = v j := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).1
  have hr (l : Fin n) : ∑ i, T.turn k x i j * T.turn k x i l =
      (1 : Matrix (Fin n) (Fin n) ℝ) j l := by
    rw [← h, Matrix.mul_apply]
    rfl
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hr, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **The covariant derivatives of a smooth section are measurable.** -/
theorem IsSmooth.stronglyMeasurable_deriv (hf : F.IsSmooth f) (j : Fin n) :
    StronglyMeasurable (F.deriv j f) :=
  T.stronglyMeasurable_of_forall fun k => by
    choose g hg h using fun i =>
      exists_stronglyMeasurable F k (hf.contMDiffOn_deriv k i).continuousOn
    have ht (i : Fin n) : StronglyMeasurable fun x => T.turn k x i j := by
      have h := T.measurable_turn k i j
      rw [← BorelSpace.measurable_eq (α := M)] at h
      exact h.stronglyMeasurable
    refine ⟨fun x => ∑ i, T.turn k x i j • g i x,
      Finset.stronglyMeasurable_fun_sum _ fun i _ => (ht i).smul (hg i), fun x hx => ?_⟩
    have h1 (i : Fin n) : g i x = ∑ l, T.turn k x i l • F.deriv l f x := by
      rw [h i x hx, map_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [map_smul, LinearIsometryEquiv.symm_apply_apply]
    simp only [h1, sum_turn_smul]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The length of the covariant derivative of a smooth section is continuous.** -/
theorem IsSmooth.continuous_sum_sq_norm_deriv (hf : F.IsSmooth f) :
    Continuous fun x => ∑ j, ‖F.deriv j f x‖ ^ 2 :=
  continuous_iff_continuousAt.2 fun x => by
    set k := T.index x
    have hx := (T.isOpen_source k).mem_nhds (T.mem_source_index x)
    have h : ContinuousAt
        (fun y => ∑ i, ‖∑ j, T.turn k y i j • F.turn k y (F.deriv j f y)‖ ^ 2) x :=
      tendsto_finsetSum _ fun i _ =>
        ((hf.contMDiffOn_deriv k i).continuousOn.continuousAt hx).norm.pow 2
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    set v : Fin n → V := fun j => F.turn k y (F.deriv j f y)
    have h1 : ∑ i, ‖∑ j, T.turn k y i j • v j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
      have h2 (j : Fin n) : ‖v j‖ ^ 2 =
          ∑ i, ⟪∑ l, T.turn k y i l • v l, T.turn k y i j • v j⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        refine (congrArg (⟪·, v j⟫) (sum_turn_smul T k y v j).symm).trans
          ((sum_inner _ _ _).trans ?_)
        exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, real_inner_smul_right]
      rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← inner_sum, real_inner_self_eq_norm_sq]
    exact h1.trans (Finset.sum_congr rfl fun j _ => by rw [LinearIsometryEquiv.norm_map])

omit [MeasurableSpace M] [BorelSpace M] in
/-- The covariant derivatives of a smooth section are bounded on compact sets. -/
theorem IsSmooth.exists_norm_deriv_le (hf : F.IsSmooth f) {K : Set M} (hK : IsCompact K) :
    ∃ C, ∀ x ∈ K, ∀ j, ‖F.deriv j f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuous_sum_sq_norm_deriv.continuousOn
  refine ⟨√C, fun x hx j => Real.le_sqrt_of_sq_le (le_trans ?_ ((le_abs_self _).trans (hC x hx)))⟩
  exact Finset.single_le_sum (f := fun j => ‖F.deriv j f x‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)

end Derivative

section Volume

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private theorem memLp_restrict_of_bound [T2Space M] (T : MetricFrame I M n)
    (hf : StronglyMeasurable f) (p : ℝ≥0∞) {K : Set M} (hK : IsCompact K) {C : ℝ}
    (hC : ∀ x ∈ K, ‖f x‖ ≤ C) : MemLp f p (T.volume.restrict K) := by
  have : IsFiniteMeasure (T.volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_mem hK.measurableSet).mono hC)

variable [T2Space M] (hf : F.IsSmooth f) (p : ℝ≥0∞)
include hf

/-- **Smooth sections are in every Lebesgue space** on compact sets. -/
theorem IsSmooth.memLp_restrict {K : Set M} (hK : IsCompact K) :
    MemLp f p (T.volume.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuous_norm.continuousOn
  exact memLp_restrict_of_bound T hf.stronglyMeasurable p hK fun x hx => by simpa using hC x hx

/-- The covariant derivatives of smooth sections are in every Lebesgue space on compact sets. -/
theorem IsSmooth.memLp_deriv_restrict (j : Fin n) {K : Set M} (hK : IsCompact K) :
    MemLp (F.deriv j f) p (T.volume.restrict K) := by
  obtain ⟨C, hC⟩ := hf.exists_norm_deriv_le hK
  exact memLp_restrict_of_bound T (hf.stronglyMeasurable_deriv j) p hK fun x hx => hC x hx j

/-- Smooth sections with compact support are in every Lebesgue space. -/
theorem IsSmooth.memLp (hc : HasCompactSupport f) : MemLp f p T.volume := by
  rw [← indicator_eq_self.2 (subset_tsupport f),
    memLp_indicator_iff_restrict (isClosed_tsupport f).measurableSet]
  exact hf.memLp_restrict p hc

/-- The covariant derivatives of smooth sections with compact support are in every Lebesgue
space. -/
theorem IsSmooth.memLp_deriv (hc : HasCompactSupport f) (j : Fin n) :
    MemLp (F.deriv j f) p T.volume := by
  have h : (tsupport f).indicator (F.deriv j f) = F.deriv j f :=
    indicator_eq_self.2 fun x hx => by_contra fun h => hx (deriv_eq_zero_of_notMem_tsupport j h)
  rw [← h, memLp_indicator_iff_restrict (isClosed_tsupport f).measurableSet]
  exact hf.memLp_deriv_restrict p j hc

end Volume

end FurtherProofs.InstantonKnot.MetricBundle
