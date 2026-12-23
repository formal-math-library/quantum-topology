/-
Sections of length one between two rough sections which are never opposite.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.UnitSection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RoughForms

/-!
# Segments of rough sections

Two sections of length one which are never opposite are joined by a segment of sections without
zeros, which we divide by their length.  If both have bounded derivatives off a set, so do these
sections, and they and their derivatives are continuous in the parameter, uniformly on the manifold.

## Main definition

* `FurtherProofs.Orbifold.unitSegment`: a vector between two others, divided by its norm.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsRough.exists_inv_norm_smul`: a section divided by its
  length.
* `FurtherProofs.Orbifold.MetricBundle.IsRough.exists_unitSegment`: the sections on a segment are
  rough.
* `FurtherProofs.Orbifold.MetricBundle.IsRough.eventually_sub`: they are continuous.
-/

open scoped Topology RealInnerProductSpace NNReal Manifold ContDiff
open Set Filter Metric

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Vectors

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The vector with the parameter `s` on the segment from `a` to `b`, divided by its norm. -/
def unitSegment (a b : V) (s : ℝ) : V := ‖(1 - s) • a + s • b‖⁻¹ • ((1 - s) • a + s • b)

/-- The segment between two vectors, divided by the norm, and its derivative. -/
private def unitSegmentDeriv (s : ℝ) (z : (V × V) × V × V) : V × V :=
  let u := (1 - s) • z.1.1 + s • z.1.2
  let h := (1 - s) • z.2.1 + s • z.2.2
  (‖u‖⁻¹ • u, ‖u‖⁻¹ • (h - ⟪‖u‖⁻¹ • u, h⟫ • ‖u‖⁻¹ • u))

/-- Pairs of vectors of length one which are not opposite, with bounded derivatives. -/
private def unitPairs (V : Type*) [NormedAddCommGroup V] (c C : ℝ) : Set ((V × V) × V × V) :=
  (sphere 0 1 ×ˢ sphere 0 1 ∩ {p | c ≤ ‖p.1 + p.2‖}) ×ˢ closedBall 0 C ×ˢ closedBall 0 C

private theorem add_ne_zero {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a + b ≠ 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) • a + s • b ≠ 0 := by
  intro h
  have h1 : (1 - s) • a = -(s • b) := eq_neg_iff_add_eq_zero.2 h
  have h2 := congrArg norm h1
  rw [norm_neg, norm_smul, norm_smul, ha, hb, mul_one, mul_one, Real.norm_of_nonneg
    (sub_nonneg.2 hs.2), Real.norm_of_nonneg hs.1] at h2
  rw [h2, ← smul_neg] at h1
  have h3 : s ≠ 0 := by
    rintro rfl
    linarith
  exact hab (eq_neg_iff_add_eq_zero.1 (smul_right_injective V h3 h1))

theorem norm_unitSegment {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a + b ≠ 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ‖unitSegment a b s‖ = 1 := by
  rw [unitSegment, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (add_ne_zero ha hb hab hs))]

private theorem continuousAt_unitSegmentDeriv {c C s : ℝ} (hc : 0 < c) (hs : s ∈ Icc (0 : ℝ) 1)
    {z : (V × V) × V × V} (hz : z ∈ unitPairs V c C) :
    ContinuousAt (fun p : ℝ × (V × V) × V × V => unitSegmentDeriv p.1 p.2) (s, z) := by
  have h1 : ContinuousAt (fun p : ℝ × (V × V) × V × V =>
      ‖(1 - p.1) • p.2.1.1 + p.1 • p.2.1.2‖⁻¹) (s, z) :=
    ContinuousAt.inv₀ (by fun_prop) (norm_ne_zero_iff.2 (add_ne_zero
      (mem_sphere_zero_iff_norm.1 hz.1.1.1) (mem_sphere_zero_iff_norm.1 hz.1.1.2)
      (norm_ne_zero_iff.1 (hc.trans_le hz.1.2).ne') hs))
  simp only [unitSegmentDeriv]
  fun_prop

variable [FiniteDimensional ℝ V]

private theorem isCompact_unitPairs (c C : ℝ) : IsCompact (unitPairs V c C) :=
  (((isCompact_sphere 0 1).prod (isCompact_sphere 0 1)).inter_right
    (isClosed_le continuous_const (by fun_prop))).prod
      ((isCompact_closedBall 0 C).prod (isCompact_closedBall 0 C))

private theorem exists_norm_unitSegmentDeriv_le {c C s : ℝ} (hc : 0 < c) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ B, ∀ z ∈ unitPairs V c C, ‖unitSegmentDeriv s z‖ ≤ B :=
  (isCompact_unitPairs c C).exists_bound_of_continuousOn fun z hz =>
    ((continuousAt_unitSegmentDeriv hc hs hz).comp_of_eq (f := fun z => (s, z)) (by fun_prop)
      rfl).continuousWithinAt

private theorem eventually_norm_unitSegmentDeriv_sub_le {c C s : ℝ} (hc : 0 < c)
    (hs : s ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 s, ∀ z ∈ unitPairs V c C, ‖unitSegmentDeriv t z - unitSegmentDeriv s z‖ ≤ ε := by
  refine (isCompact_unitPairs c C).eventually_forall_of_forall_eventually fun z hz => ?_
  have h1 := continuousAt_unitSegmentDeriv hc hs hz
  have h2 : ContinuousAt (fun p : ℝ × (V × V) × V × V => unitSegmentDeriv s p.2) (s, z) :=
    h1.comp_of_eq (f := fun p : ℝ × (V × V) × V × V => (s, p.2)) (by fun_prop) rfl
  have h3 := (h1.sub h2).norm
  rw [ContinuousAt, Pi.sub_apply, sub_self, norm_zero] at h3
  exact h3.eventually_le_const hε

end Vectors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {S : Set X} {C : ℝ≥0} {v v' : X → V}

namespace MetricBundle.IsRough

private theorem of_norm_le [NeZero n] {w : X → V}
    (hw : ∀ {y : Cover I X}, proj y ∉ S → F.cover.IsSmoothAt (w ∘ proj) y)
    (h : ∀ {y : Cover I X}, proj y ∉ S → ∀ i, ‖(w (proj y), F.cover.deriv i (w ∘ proj) y)‖ ≤ C) :
    F.IsRough S C w where
  isSmoothAt := hw
  norm_le {x} hx := by
    rw [← proj_lift (I := I) x] at hx ⊢
    exact (max_le_iff.1 (h hx 0)).1
  norm_deriv_le i hy := (max_le_iff.1 (h hy i)).2

variable [FiniteDimensional ℝ V]

/-- **A rough section divided by its length** is rough if the length has a positive lower bound. -/
theorem exists_inv_norm_smul (hv : F.IsRough S C v) {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∉ S, c ≤ ‖v x‖) : ∃ C', F.IsRough S C' fun x => ‖v x‖⁻¹ • v x := by
  have h0 {x : X} (hx : x ∉ S) : 0 < ‖v x‖ := hc.trans_le (h x hx)
  have h1 {x : X} (hx : x ∉ S) : ‖‖v x‖⁻¹ • v x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h0 hx).ne']
  refine ⟨(max 1 (c⁻¹ * (C + C))).toNNReal,
    fun hy => ((hv.isSmoothAt hy).inv_norm_smul (norm_pos_iff.1 (h0 hy))).2, fun hx => ?_,
      fun {y} i hy => ?_⟩
  · exact (h1 hx).trans_le ((le_max_left _ _).trans (Real.le_coe_toNNReal _))
  · have h2 := InstantonKnot.MetricBundle.deriv_inv_norm_smul (hv.isSmoothAt hy)
      (norm_pos_iff.1 (h0 hy)) i
    set p := F.cover.deriv i (v ∘ proj) y
    have h3 : ‖p‖ ≤ C := hv.norm_deriv_le i hy
    refine (congrArg norm h2).trans_le (((norm_smul _ _).trans_le ?_).trans
      ((le_max_right _ _).trans (Real.le_coe_toNNReal _)))
    rw [norm_inv, norm_norm]
    refine mul_le_mul (inv_anti₀ hc (h _ hy)) ((norm_sub_le _ _).trans (add_le_add h3 ?_))
      (norm_nonneg _) (by positivity)
    rw [norm_smul]
    refine (mul_le_mul (norm_inner_le_norm _ _) (h1 hy).le (norm_nonneg _) (by positivity)).trans ?_
    exact (mul_one _).trans_le ((congrArg (· * ‖p‖) (h1 hy)).trans_le ((one_mul _).trans_le h3))

variable (hv : F.IsRough S C v) (hv' : F.IsRough S C v') (h1 : ∀ x, ‖v x‖ = 1)
  (h1' : ∀ x, ‖v' x‖ = 1) {c : ℝ} (hc : 0 < c) (h : ∀ x, c ≤ ‖v x + v' x‖) {s : ℝ}
  (hs : s ∈ Icc (0 : ℝ) 1)
include hv hv' h1 h1' hc h hs

private theorem isSmoothAt_unitSegment {y : Cover I X} (hy : proj y ∉ S) :
    F.cover.IsSmoothAt ((fun x => unitSegment (v x) (v' x) s) ∘ proj) y := by
  have h2 := ((hv.isSmoothAt hy).smul contMDiffAt_const (φ := fun _ => 1 - s)).add
    ((hv'.isSmoothAt hy).smul contMDiffAt_const (φ := fun _ => s))
  exact (h2.inv_norm_smul (add_ne_zero (h1 _) (h1' _)
    (norm_ne_zero_iff.1 (hc.trans_le (h _)).ne') hs)).2

omit hs in
private theorem exists_eq_unitSegmentDeriv {y : Cover I X} (hy : proj y ∉ S) (i : Fin n) :
    ∃ z ∈ unitPairs _ c C, ∀ t ∈ Icc (0 : ℝ) 1, (unitSegment (v (proj y)) (v' (proj y)) t,
      F.cover.deriv i ((fun x => unitSegment (v x) (v' x) t) ∘ proj) y) = unitSegmentDeriv t z := by
  have h2 := hv.isSmoothAt hy
  have h3 := hv'.isSmoothAt hy
  refine ⟨((v (proj y), v' (proj y)), F.cover.deriv i (v ∘ proj) y, F.cover.deriv i (v' ∘ proj) y),
    ?_, fun t ht => ?_⟩
  · simp only [unitPairs, mem_prod, mem_inter_iff, mem_sphere_zero_iff_norm,
      mem_closedBall_zero_iff]
    exact ⟨⟨⟨h1 _, h1' _⟩, h _⟩, hv.norm_deriv_le i hy, hv'.norm_deriv_le i hy⟩
  · have h4 := h2.smul contMDiffAt_const (φ := fun _ => 1 - t)
    have h5 := h3.smul contMDiffAt_const (φ := fun _ => t)
    refine congrArg _ ((InstantonKnot.MetricBundle.deriv_inv_norm_smul (h4.add h5)
      (add_ne_zero (h1 _) (h1' _) (norm_ne_zero_iff.1 (hc.trans_le (h _)).ne') ht) i).trans ?_)
    rw [InstantonKnot.MetricBundle.deriv_add h4.isDiffAt h5.isDiffAt,
      InstantonKnot.MetricBundle.deriv_const_smul h2.isDiffAt,
      InstantonKnot.MetricBundle.deriv_const_smul h3.isDiffAt]
    rfl

/-- **The segment between two rough sections** consists of rough sections. -/
theorem exists_unitSegment [NeZero n] :
    ∃ C', F.IsRough S C' fun x => unitSegment (v x) (v' x) s := by
  obtain ⟨B, hB⟩ := exists_norm_unitSegmentDeriv_le (V := V) (C := C) hc hs
  refine ⟨B.toNNReal, .of_norm_le (hv.isSmoothAt_unitSegment hv' h1 h1' hc h hs) fun hy i => ?_⟩
  obtain ⟨z, hz, hz'⟩ := hv.exists_eq_unitSegmentDeriv hv' h1 h1' hc h hy i
  exact (congrArg norm (hz' s hs)).trans_le ((hB z hz).trans (Real.le_coe_toNNReal _))

/-- **The sections on a segment** and their derivatives are continuous, uniformly on the
manifold. -/
theorem eventually_sub [NeZero n] {ε : ℝ≥0} (hε : 0 < ε) : ∀ᶠ t in 𝓝[Icc 0 1] s,
    F.IsRough S ε fun x => unitSegment (v x) (v' x) t - unitSegment (v x) (v' x) s := by
  have h2 := eventually_norm_unitSegmentDeriv_sub_le (V := V) (C := C) hc hs (NNReal.coe_pos.2 hε)
  filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h2 ht
  have h3 {y : Cover I X} (hy : proj y ∉ S) := hv.isSmoothAt_unitSegment hv' h1 h1' hc h ht hy
  have h4 {y : Cover I X} (hy : proj y ∉ S) := hv.isSmoothAt_unitSegment hv' h1 h1' hc h hs hy
  refine .of_norm_le (fun hy => (ContMDiffAt.sub (h3 hy) (h4 hy)).congr_of_eventuallyEq
    (.of_forall fun _ => map_sub _ _ _)) fun {y} hy i => ?_
  obtain ⟨z, hz, hz'⟩ := hv.exists_eq_unitSegmentDeriv hv' h1 h1' hc h hy i
  have h5 := h2 z hz
  rwa [← hz' t ht, ← hz' s hs, Prod.mk_sub_mk, ← InstantonKnot.MetricBundle.deriv_sub
    (h3 hy).isDiffAt (h4 hy).isDiffAt] at h5

end MetricBundle.IsRough

end FurtherProofs.Orbifold
