/-
Forms which are placed far out on an end of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Fill
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevEquation

/-!
# Forms which are placed far out on an end

Let a four-orbifold be cut far out on an end, where a cylinder is joined to it.  The values of a
form beyond the cut are bounded by the part of the form over the cylinder, up to small multiples of
its norm of order five.  Forms on the cylinder which decay are placed on the end, and keep their
values in the limit.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.place`: the points of the end.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_norm_place_le`: the values beyond the cut.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_placed`: forms on the cylinder.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Filter Set MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm IsExhausting imaginaryPart neckSlope translate)
open FurtherProofs.PropertyP (FormSpace neckLeft neckLeft_eq_one stepCutoff stepCutoff_eq_one
  stepCutoff_eq_zero)

noncomputable section

namespace FurtherProofs.Orbifold

section Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*} [TopologicalSpace X']
  [OrbifoldSpace I' X'] [MeasurableSpace X'] [BorelSpace X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

/-- The norm of a function which is bounded by another one on identified sets. -/
theorem eLpNorm_le_of_le_comp (h : T'.IsIdentification T j) {f : X → ℝ≥0∞}
    (hf : Measurable f) {g : X' → ℝ≥0∞} {K : ℝ≥0} (h0 : ∀ x ∉ j.source, g x = 0)
    (hg : ∀ x ∈ j.source, g x ≤ K * f (j x)) :
    eLpNorm g 2 T'.volume ≤ K * eLpNorm f 2 T.volume := by
  have h1 : eLpNorm g 2 T'.volume ≤ K * eLpNorm (j.source.indicator (f ∘ j)) 2 T'.volume := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (.of_forall fun x => ?_) 2
    by_cases hx : x ∈ j.source
    · rw [indicator_of_mem hx]
      exact hg x hx
    · rw [h0 x hx]
      exact zero_le
  refine h1.trans (mul_le_mul' le_rfl ?_)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have h2 := (h.lintegral_comp (hf.pow_const (2 : ℝ≥0∞).toReal).aemeasurable).trans_le
    (setLIntegral_le_lintegral _ _)
  refine le_trans (le_of_eq ?_) h2
  rw [← lintegral_indicator j.open_source.measurableSet]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ j.source
  · simp [hx]
  · simp [hx]

end Norm

namespace IsEndSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {T : MetricFrame I M (n + 1)} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
  (k : κ) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A section over the cylinder, cut off and put far out on an end. -/
private def late (r : Ioi (0 : ℝ)) (w : ℝ × (Φ k).Slice → V) (x : M) : V :=
  neckLeft ((h.neck k r.2).swap.time x / r) • w ((h.neck k r.2).right.symm x)

private theorem isSharedCutoff_right (r : Ioi (0 : ℝ)) : (Φ k).frame.cylinder.IsSharedCutoff T
    (h.neck k r.2).right (neckSlope / r) (fun q => neckLeft (-(Φ k).sign * q.1 / r - 1))
      fun x => neckLeft ((h.neck k r.2).swap.time x / r) := (h.neck k r.2).swap.isSharedCutoff

/-- Early points of the cylinder. -/
private theorem eventuallyEq_one {r : Ioi (0 : ℝ)} {p : ℝ × (Φ k).Slice}
    (hp : -(Φ k).sign * p.1 < r / 2) : p ∈ (h.neck k r.2).right.source ∧
      (fun x => neckLeft ((h.neck k r.2).swap.time x / r)) =ᶠ[𝓝 ((h.neck k r.2).right p)]
        fun _ => 1 :=
  (h.isSharedCutoff_right k r).eventuallyEq_one ((h.neck k r.2).swap.eventuallyEq_one hp)

private theorem late_right {r : Ioi (0 : ℝ)} {p : ℝ × (Φ k).Slice}
    (hp : -(Φ k).sign * p.1 < r / 2) (w : ℝ × (Φ k).Slice → V) :
    h.late k r w ((h.neck k r.2).right p) = w p := by
  obtain ⟨h1, h2⟩ := h.eventuallyEq_one k hp
  rw [late, (h.neck k r.2).right.left_inv h1]
  exact (congrArg (· • _) h2.self_of_nhds).trans (one_smul ℝ _)

variable [I.Boundaryless] [J.Boundaryless] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle (Φ k).frame.cylinder V}
  (hF' : ∀ c, F'.IsIdentification F' (translate (Φ k).Slice c))
  (hF : F'.IsIdentification F (Φ k).map)

include hF' hF in
private theorem isSmooth_late (r : Ioi (0 : ℝ)) {w : ℝ × (Φ k).Slice → V} (hw : F'.IsSmooth w) :
    F.IsSmooth (h.late k r w) :=
  (h.isSharedCutoff_right k r).symm.isSmooth_smul_comp
    (h.isIdentification_neck_right k r.2 hF' hF).symm hw

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [MeasurableSpace E'] [BorelSpace E']

private theorem isJet_late (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (r : Ioi (0 : ℝ))
    {w : ℝ × (Φ k).Slice → V} {K : F'.jets} (hK : F'.IsJet K.1 w) :
    F.IsJet ((h.pieces k W hF' hF r).glue (0, K)).1 (h.late k r w) := by
  have h1 := (h.isSharedCutoff_right k r).symm.isJet_cutJets
    (h.isIdentification_neck_right k r.2 hF' hF).symm hK
  have h2 : (h.pieces k W hF' hF r).glue (0, K) = (h.isSharedCutoff_right k r).symm.cutJets
      (h.isIdentification_neck_right k r.2 hF' hF).symm K := by
    simp [pieces, LongNeck.pieces]
  rw [h2]
  exact h1

omit [T2Space M] in
include hF' hF in
/-- Sections with compact support keep their norms. -/
private theorem eventually_eLpNorm_late_le {w : ℝ × (Φ k).Slice → V} (hw : F'.IsSmooth w)
    (hc : HasCompactSupport w) : ∀ᶠ r in atTop, ∀ m,
      eLpNorm (F.orderSize m (h.late k r w)) 2 T.volume ≤
        eLpNorm (F'.orderSize m w) 2 (Φ k).frame.cylinder.volume := by
  obtain ⟨B, hB⟩ := hc.isCompact.bddAbove_image (f := fun q => -(Φ k).sign * q.1)
    (continuous_const.mul continuous_fst).continuousOn
  filter_upwards [eventually_gt_atTop (⟨max (2 * B) 1, by simp⟩ : Ioi (0 : ℝ))] with r hr m
  have hr' : 2 * B < r := (le_max_left _ _).trans_lt hr
  set j := (h.neck k r.2).right
  have hX := h.isSharedCutoff_right k r
  have h0 {x : M} (hx : x ∈ j.target → j.symm x ∉ tsupport w) :
      F.orderSize m (h.late k r w) x = 0 := by
    refine MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
      (notMem_tsupport_iff_eventuallyEq.2 ?_)
    by_cases hxj : x ∈ j.target
    · filter_upwards [(j.isOpen_inter_preimage_symm (isClosed_tsupport w).isOpen_compl).mem_nhds
        ⟨hxj, hx hxj⟩] with y hy
      exact (congrArg (_ • ·) (image_eq_zero_of_notMem_tsupport hy.2)).trans (smul_zero _)
    · filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds fun h' =>
        hxj (hX.tsupport_subset' h')] with y hy
      exact (congrArg (· • _) (image_eq_zero_of_notMem_tsupport hy)).trans (zero_smul ℝ _)
  have h1 := eLpNorm_le_of_le_comp hX.toIsIdentification.symm
    (MetricBundle.measurable_orderSize m hw) (g := F.orderSize m (h.late k r w)) (K := 1)
    (fun x hx => h0 fun hx' => (hx hx').elim) fun x hx => ?_
  · simpa using h1
  by_cases hxw : j.symm x ∈ tsupport w
  · have h2 : -(Φ k).sign * (j.symm x).1 ≤ B := hB ⟨_, hxw, rfl⟩
    have h3 := (h.eventuallyEq_one k (r := r) (p := j.symm x) (by linarith)).2
    rw [j.right_inv hx] at h3
    rw [ENNReal.coe_one, one_mul, ← (h.isIdentification_neck_right k r.2 hF' hF).symm.orderSize_comp
      m hx (hw.isSmoothAt _)]
    refine (MetricBundle.orderSize_congr_of_eventuallyEq m ?_).le
    filter_upwards [h3] with y hy
    exact (congrArg (· • _) hy).trans (one_smul ℝ _)
  · rw [h0 fun _ => hxw]
    exact zero_le

end IsEndSystem

namespace QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- The place on the end `k` at which the point `p` of the cylinder lies if the time `0` is put to
the time `2 * r + 3`. -/
def place (W : F.Ends N ε) (k : κ) (r : ℝ) (p : ℝ × (N k).Slice) : M :=
  (W.endAt k).map (p.1 + ε k * (2 * r + 3), p.2)

omit [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [Finite κ] in
/-- The bundles are identified. -/
private theorem isIdentification_right (W : F.Ends N ε) (k : κ) (r : Ioi (0 : ℝ)) :
    (N k).bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle
      (W.isEndSystem.neck k r.2).right :=
  W.isEndSystem.isIdentification_neck_right k r.2
    (fun c => (N k).bundle.toMetricBundle.isIdentification_translate c) (W.endAt k).isIdentification

/-- The values far out on an end only depend on the forms after the cut. -/
theorem exists_norm_place_le (W : F.Ends N ε) (k : κ) (p : ℝ × (N k).Slice) {d : ℝ} (hd : 0 < d) :
    ∃ C, ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ w : W.decayingForms, ‖w.1 (W.place k r p)‖ ≤
      d * W.formSize 5 w + C * ‖((W.pieces k r).cut (W.formJet w)).2‖ := by
  let Z := (N k).cylinder
  have hT := Z.isEndSystem.isExhaustion
  set θ : ℝ × (N k).Slice → ℝ := fun q => stepCutoff (Z.time p) (Z.time q)
  have hθ : (N k).frame.cylinder.IsBoundedCutoff θ := hT.isBoundedCutoff_step _
  have hc : HasCompactSupport θ := hT.hasCompactSupport_comp fun _ => stepCutoff_eq_zero
  have hθp : θ p = 1 := stepCutoff_eq_one le_rfl
  let X (r : Ioi (0 : ℝ)) := W.isEndSystem.neck k r.2
  let χ (r : Ioi (0 : ℝ)) (q : ℝ × (N k).Slice) : ℝ := neckLeft (-ε k * q.1 / r - 1)
  have hX (r : Ioi (0 : ℝ)) : (N k).frame.cylinder.IsSharedCutoff T (X r).right (neckSlope / r)
      (χ r) fun y => neckLeft ((X r).swap.time y / r) := (X r).swap.isSharedCutoff
  -- the forms on the cylinder
  have hu (r : Ioi (0 : ℝ)) (w : W.decayingForms) :
      (N k).bundle.cylinder.IsConnection fun q => χ r q • w.1 (W.place k r q) :=
    ⟨(hX r).isSmooth_smul_comp (W.isIdentification_right k r).forms w.2.1.1,
      fun q i => by simp [w.2.1.2]⟩
  have hv (r : Ioi (0 : ℝ)) (w : W.decayingForms) :
      (N k).bundle.cylinder.IsConnection fun q => θ q • χ r q • w.1 (W.place k r q) :=
    (hu r w).smul hθ.contMDiff
  let v (r : Ioi (0 : ℝ)) (w : W.decayingForms) : Z.decayingForms :=
    ⟨_, hv r w, exists_orderSize_le_exp_of_hasCompactSupport Z (hv r w).1 hc.smul_right⟩
  have h1 (r : Ioi (0 : ℝ)) (w : W.decayingForms) : Z.formJet (v r w) =
      (N k).bundle.cylinder.imaginaryForms.jetSmul hθ ((W.pieces k r).cut (W.formJet w)).2 := by
    have hI : (N k).bundle.cylinder.imaginaryForms.IsIdentification F.imaginaryForms (X r).right :=
      (W.isIdentification_right k r).forms.restrict _ _
    have h1 := ((hX r).isJet_cutJets hI (isJet_formJet w)).smulJet hθ
    refine Subtype.ext ((isJet_formJet (v r w)).eq (Eq.mp (congrArg _ (funext fun q => ?_)) h1))
    refine Eq.trans ?_ (map_smul imaginaryPart (θ q) _).symm
    exact congrArg (θ q • ·) (map_smul imaginaryPart (χ r q) _).symm
  -- the norm of order five
  have hθ1 : (MetricBundle.trivial (N k).frame.cylinder ℝ).IsSmooth θ :=
    MetricBundle.isSmooth_trivial.2 hθ.contMDiff
  obtain ⟨D, hD⟩ := hθ1.exists_orderSize_le_of_isCompact hc.isCompact 5
  obtain ⟨K, hK⟩ := (N k).bundle.cylinder.forms.isParallelPairing_smul.exists_orderSize_le_mul 5 D
  obtain ⟨B, hB⟩ := hc.isCompact.bddAbove_image (f := fun q => -ε k * q.1)
    (continuous_const.mul continuous_fst).continuousOn
  have hθB {r : Ioi (0 : ℝ)} (hr : 2 * B < r) {q : ℝ × (N k).Slice} (hq : q ∈ tsupport θ) :
      χ r =ᶠ[𝓝 q] fun _ => 1 := by
    have h2 : -ε k * q.1 ≤ B := hB ⟨q, hq, rfl⟩
    exact (X r).swap.eventuallyEq_one (show -ε k * q.1 < r / 2 by linarith)
  have h5 (r : Ioi (0 : ℝ)) (hr : 2 * B < r) (w : W.decayingForms) :
      Z.formSize 5 (v r w) ≤ K * W.formSize 5 w := by
    have h2 (q : ℝ × (N k).Slice) (hq : q ∉ tsupport θ) :
        (N k).bundle.cylinder.forms.orderSize 5 (v r w).1 q = 0 :=
      MetricBundle.orderSize_eq_zero_of_notMem_tsupport 5 fun h =>
        hq (tsupport_smul_subset_left θ _ h)
    have h3 := eLpNorm_le_of_le_comp (hX r).toIsIdentification
      (MetricBundle.measurable_orderSize 5 w.2.1.1)
      (g := (N k).bundle.cylinder.forms.orderSize 5 (v r w).1) (K := K)
      (fun q hq => h2 q fun h => hq ((hX r).eventuallyEq_one (hθB hr h)).1) fun q hqs => ?_
    · have hw := eLpNorm_orderSize_ne_top W 5 w.2.2
      have h4 := ENNReal.toReal_mono (by finiteness) h3
      rwa [ENNReal.toReal_mul] at h4
    by_cases hq : q ∈ tsupport θ
    · refine (hK θ _ q hθ1 (hu r w).1 (hD q hq)).trans_eq (congrArg ((K : ℝ≥0∞) * ·) ?_)
      rw [← (W.isIdentification_right k r).forms.orderSize_comp 5 hqs (w.2.1.1.isSmoothAt _)]
      refine MetricBundle.orderSize_congr_of_eventuallyEq 5 ?_
      filter_upwards [hθB hr hq] with y hy
      exact (congrArg (· • _) hy).trans (one_smul ℝ _)
    · rw [h2 q hq]
      exact zero_le
  obtain ⟨C, hC⟩ := exists_norm_apply_le Z p (r := d / (K + 1)) (by positivity)
  refine ⟨max C 0 * ‖(N k).bundle.cylinder.imaginaryForms.jetSmul hθ‖, ?_⟩
  filter_upwards [eventually_gt_atTop (⟨max (2 * B) 1, by simp⟩ : Ioi (0 : ℝ))] with r hr w
  have h2 : (v r w).1 p = w.1 (W.place k r p) := by
    have h3 := (hθB ((le_max_left _ _).trans_lt hr) (q := p)
      (subset_tsupport θ (by simp [hθp]))).self_of_nhds
    refine (congrArg (· • _) hθp).trans ((one_smul ℝ _).trans ?_)
    exact (congrArg (· • _) h3).trans (one_smul ℝ _)
  have h3 := hC (v r w)
  rw [h2, h1] at h3
  refine h3.trans (add_le_add ?_ ?_)
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((h5 r ((le_max_left _ _).trans_lt hr) w).trans ?_) hd.le
    linarith [apply_nonneg (W.formSize 5) w]
  · rw [mul_assoc]
    exact mul_le_mul (le_max_left _ _) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      (le_max_right _ _)

/-- Forms with compact support on the cylinder are placed on the end. -/
private theorem eventually_exists_late (W : F.Ends N ε) (k : κ)
    {v : (N k).cylinder.decayingForms} (hv : HasCompactSupport v.1) :
    ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∃ y : W.decayingForms,
      W.formJet y = (W.pieces k r).glue (0, (N k).cylinder.formJet v) ∧
        W.formSize 5 y ≤ (N k).cylinder.formSize 5 v ∧
          ∀ p : ℝ × (N k).Slice, -ε k * p.1 < r / 2 → y.1 (W.place k r p) = v.1 p := by
  have hE := W.isEndSystem
  have hF' (c : ℝ) : (N k).bundle.toMetricBundle.cylinder.forms.IsIdentification
      (N k).bundle.toMetricBundle.cylinder.forms (translate (N k).Slice c) :=
    ((N k).bundle.toMetricBundle.isIdentification_translate c).forms
  have hF := (W.endAt k).isIdentification.forms
  have hI (r : Ioi (0 : ℝ)) : (N k).frame.cylinder.IsSharedCutoff T (hE.neck k r.2).right
      (neckSlope / r) (fun q => neckLeft (-ε k * q.1 / r - 1))
        fun x => neckLeft ((hE.neck k r.2).swap.time x / r) := hE.isSharedCutoff_right k r
  have hs (r : Ioi (0 : ℝ)) : F.IsConnection (hE.late k r v.1) :=
    ⟨hE.isSmooth_late k hF' hF r v.2.1.1, fun x i =>
      (congrArg (_ * ·) (v.2.1.2 _ i)).trans (mul_zero _)⟩
  filter_upwards [hE.eventually_eLpNorm_late_le k hF' hF v.2.1.1 hv] with r hr
  refine ⟨⟨_, hs r, exists_orderSize_le_exp_of_hasCompactSupport W (hs r).1
    ((hI r).symm.hasCompactSupport_smul_comp hv)⟩, ?_, ?_, fun p hp => hE.late_right k hp v.1⟩
  · have h1 := hE.isJet_late k (F := F.imaginaryForms)
      (F' := (N k).bundle.cylinder.imaginaryForms)
      (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
      ((W.endAt k).isIdentification.forms.restrict _ _) (ImaginaryForm 4) r
      (isJet_formJet (W := (N k).cylinder) v)
    refine Subtype.ext ((isJet_formJet (W := W) _).eq (Eq.mp (congrArg _ (funext fun x => ?_)) h1))
    exact (map_smul imaginaryPart _ _).symm
  · exact ENNReal.toReal_mono (eLpNorm_orderSize_ne_top (N k).cylinder 5 v.2.2) (hr 5)

/-- **Forms on the cylinder** are placed far out on the end. -/
theorem exists_placed (W : F.Ends N ε) (k : κ) (w : (N k).cylinder.decayingForms) :
    ∃ y : Ioi (0 : ℝ) → W.decayingForms, (∃ C, ∀ᶠ r in atTop, W.formSize 5 (y r) ≤ C) ∧
      Tendsto (fun r => W.formJet (y r) - (W.pieces k r).glue (0, (N k).cylinder.formJet w)) atTop
        (𝓝 0) ∧
      ∀ p, Tendsto (fun r : Ioi (0 : ℝ) => (y r).1 (W.place k r p)) atTop (𝓝 (w.1 p)) := by
  obtain ⟨v, hvc, hvJ, hvs⟩ := exists_tendsto_forms w
  obtain ⟨j, hj, h1⟩ := FurtherProofs.Orbifold.exists_tendsto_atTop (map_val_Ioi_atTop (0 : ℝ)).le
    fun n => eventually_exists_late W k (hvc n)
  obtain ⟨y, hy⟩ := h1.choice
  refine ⟨y, ⟨1 + (N k).cylinder.formSize 5 w, ?_⟩, ?_, fun p => ?_⟩
  · filter_upwards [hy, hj.eventually ((hvs 5).eventually_le_const one_pos)] with r hr h2
    have h3 := map_add_le_add ((N k).cylinder.formSize 5) (v (j r) - w) w
    rw [sub_add_cancel] at h3
    exact hr.2.1.trans (h3.trans (by linarith))
  · have hP : IsExhausting atTop (W.pieces k) := W.isEndSystem.isExhausting_pieces k _ _ _
    obtain ⟨c, hc⟩ := hP.exists_isBoundedBy
    have h2 : Tendsto (fun r => c * ‖(N k).cylinder.formJet (v (j r)) - (N k).cylinder.formJet w‖)
        atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hvJ.comp hj)).const_mul c
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hy, hc] with r hr h3
    have h4 := h3.norm_glue (0, (N k).cylinder.formJet (v (j r)) - (N k).cylinder.formJet w)
    rw [← sub_zero (0 : F.imaginaryForms.jets), ← Prod.mk_sub_mk, map_sub, ← hr.1,
      Prod.mk_sub_mk, sub_zero] at h4
    exact h4.trans_eq (congrArg (c * ·) (by simp [Prod.norm_def]))
  · obtain ⟨C, hC⟩ := exists_norm_apply_le (N k).cylinder p one_pos
    have h2 : Tendsto (fun n => (v n).1 p) atTop (𝓝 (w.1 p)) := by
      have h3 := ((hvs 5).const_mul 1).add
        ((tendsto_iff_norm_sub_tendsto_zero.1 hvJ).const_mul C)
      rw [mul_zero, mul_zero, add_zero] at h3
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => ?_) h3)
      have h4 := hC (v n - w)
      rwa [(N k).cylinder.formJet.map_sub] at h4
    refine (h2.comp hj).congr' ?_
    filter_upwards [hy, eventually_gt_atTop (⟨max (2 * (-ε k * p.1)) 1, by simp⟩ : Ioi (0 : ℝ))]
      with r hr h3
    have h4 : 2 * (-ε k * p.1) < r := (le_max_left _ _).trans_lt h3
    exact (hr.2.2 p (by linarith)).symm

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
