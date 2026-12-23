/-
Limits of connections for two bundles over the same four-manifold with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.StaticGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.TurnedEnds.Transfer

/-!
# Limits of connections for two bundles over the same four-manifold

Far out on each end an isomorphism of two bundles is a gauge transformation of the slice.  Then
connections which tend to a critical connection are carried to connections which tend to its
transform.  So connections which correspond have the same classes of limits.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsTurned W' W U u R`: on the ends the
  isomorphisms `U` are the gauge transformations `u`.
* `FurtherProofs.InstantonKnot.SliceDatum.transform`: transforms of critical connections.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsTurned.exists_isTurn`: such isomorphisms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTurn.carry_map`: the connections on the ends.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTurn.carry_mem_withLimits`: **connections which
  correspond have the same limits**.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

/-- Fields of linear maps carry measurable sections to measurable sections. -/
private theorem aestronglyMeasurable_apply {X V W : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure X} {L : X → V →L[ℝ] W} (hL : StronglyMeasurable L) {f : X → V}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun x => L x (f x)) μ :=
  (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).aestronglyMeasurable_comp₂ hL.aestronglyMeasurable hf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F F' : QuaternionBundle T}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace}
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ}

/-- The ends of the bundles `F'` and `F` are the same, and on the end `k` the isomorphisms `U` are
given by the gauge transformation `u k` of the slice after the time `R`. -/
structure Ends.IsTurned (W' : F'.Ends S ε) (W : F.Ends S ε) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (u : ∀ k, (S k).Slice → ℍ[ℝ]) (R : ℝ) : Prop where
  time_eq : W'.time = W.time
  map_eq (k : κ) {p : ℝ × (S k).Slice} : 0 < ε k * p.1 → (W'.endAt k).map p = (W.endAt k).map p
  mem_gaugeGroup (k : κ) : u k ∈ (S k).bundle.gaugeGroup
  nonneg : 0 ≤ R
  symm_apply (k : κ) {p : ℝ × (S k).Slice} (q : ℍ[ℝ]) : R < ε k * p.1 →
    (U ((W.endAt k).map p)).symm q = (u k p.2)⁻¹ * q * u k p.2

variable {W' : F'.Ends S ε} {W : F.Ends S ε} {u : ∀ k, (S k).Slice → ℍ[ℝ]} {R : ℝ}

/-- On the ends the reference connection is moved by the gauge transformation. -/
private theorem shift_map [J.Boundaryless] (h : F'.IsBundleMap F (.refl M) U (fun _ => 1) b)
    (hW : W'.IsTurned W U u R) (k : κ) {p : ℝ × (S k).Slice} (hp : R < ε k * p.1) (i : Fin 4) :
    b ((W.endAt k).map p) i = (u k p.2)⁻¹ * (S k).bundle.cylinder.deriv i (fun p => u k p.2) p := by
  set x := (W.endAt k).map p with hx
  have hu := static_mem_gaugeGroup (hW.mem_gaugeGroup k)
  have h0 := ne_zero_of_mem_gaugeGroup hu p
  have hs : p ∈ (W.endAt k).map.source := ((W.endAt k).mem_source_map p).2 (hW.nonneg.trans_lt hp)
  have hs' : p ∈ (W'.endAt k).map.source :=
    ((W'.endAt k).mem_source_map p).2 (hW.nonneg.trans_lt hp)
  have hx' : (W'.endAt k).map p = x := hW.map_eq k (hW.nonneg.trans_lt hp)
  have h1 : ((u k p.2)⁻¹ * (S k).bundle.cylinder.deriv i (fun p => u k p.2) p).re = 0 := by
    have h2 := (isConnection_zero (F := (S k).bundle.cylinder)).gaugeTransform hu
    simpa [gaugeTransform_apply] using h2.2 p i
  refine sub_eq_zero.1 (eq_zero_of_forall_lie ?_ fun v => ?_)
  · rw [Quaternion.re_sub, h1, sub_zero]
    exact h.re_eq_zero x i
  -- a section with the value `v` after the isomorphism
  set l := T.index x
  set φ : M → ℍ[ℝ] := fun y => (F.turn l y).symm (F.turn l x (U x v))
  have hφx : φ x = U x v := (F.turn l x).symm_apply_apply _
  have hφ' : F.IsSmoothAt φ x := (MetricBundle.isSmoothAt_iff (T.mem_source_index x)).2
    ((contMDiffAt_const (c := F.turn l x (U x v))).congr_of_eventuallyEq
      (.of_forall fun y => (F.turn l y).apply_symm_apply _))
  have hφ : F.IsDiffAt φ x := hφ'.eventually_isDiffAt.self_of_nhds
  set ψ : M → ℍ[ℝ] := fun y => (U y).symm (φ y) with hψd
  have hψ : F'.IsDiffAt ψ x :=
    (h.isSmoothAt_comp (x := x) trivial hφ').eventually_isDiffAt.self_of_nhds
  have h2 := h.deriv_comp (x := x) i trivial hφ
  have h3 : (S k).bundle.cylinder.deriv i (φ ∘ (W.endAt k).map) p = F.deriv i φ x :=
    (W.endAt k).isIdentification.deriv_comp hs hφ i
  have h4 : (S k).bundle.cylinder.deriv i (ψ ∘ (W'.endAt k).map) p = F'.deriv i ψ x := by
    rw [← hx']
    exact (W'.endAt k).isIdentification.deriv_comp hs' (hx' ▸ hψ) i
  have h5 : (fun p => u k p.2 * (ψ ∘ (W'.endAt k).map) p) =ᶠ[𝓝 p]
      fun p => (φ ∘ (W.endAt k).map) p * u k p.2 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
      hp] with q hq
    show u k q.2 * (U ((W'.endAt k).map q)).symm (φ ((W'.endAt k).map q)) =
      φ ((W.endAt k).map q) * u k q.2
    rw [hW.map_eq k (hW.nonneg.trans_lt hq), hW.symm_apply k _ hq, mul_assoc (u k q.2)⁻¹,
      mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hu q)]
  have h6 := MetricBundle.deriv_congr_of_eventuallyEq (F := (S k).bundle.cylinder.toMetricBundle)
    (i := i) h5
  rw [deriv_mul (hu.1.isDiffAt p) (((W'.endAt k).isIdentification.isDiffAt_comp_iff hs').2
    (hx' ▸ hψ)), deriv_mul (((W.endAt k).isIdentification.isDiffAt_comp_iff hs).2 hφ)
      (hu.1.isDiffAt p), h3, h4] at h6
  have h7 : ψ x = v := by simp [hψd, hφx]
  have h8 (q : ℍ[ℝ]) : (U x).symm q = (u k p.2)⁻¹ * q * u k p.2 := hW.symm_apply k q hp
  have h9 : φ x * u k p.2 = u k p.2 * v := by
    rw [← h7, hψd]
    beta_reduce
    rw [h8, mul_assoc (u k p.2)⁻¹, mul_inv_cancel_left₀ h0]
  have h10 : F'.deriv i ψ x = (u k p.2)⁻¹ * F.deriv i φ x * u k p.2 - ⁅b x i, v⁆ := by
    refine h2.trans ?_
    rw [← h7, ← h8]
    simp [Matrix.one_apply, hψd]
  have h11 : φ x = u k p.2 * v * (u k p.2)⁻¹ := by rw [← h9, mul_inv_cancel_right₀ h0]
  have h12 : (ψ ∘ (W'.endAt k).map) p = v := (congrArg ψ hx').trans h7
  rw [h10, h12, show (φ ∘ (W.endAt k).map) p = φ x from rfl, h11] at h6
  set D := (S k).bundle.cylinder.deriv i (fun p => u k p.2) p
  have h13 := congrArg ((u k p.2)⁻¹ * ·) h6
  simp only [mul_add, mul_sub, ← mul_assoc, inv_mul_cancel₀ h0, one_mul] at h13
  have h14 (q r : ℍ[ℝ]) : ⁅q - r, v⁆ = ⁅q, v⁆ - (r * v - v * r) := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [h14, ← neg_eq_zero, ← sub_eq_zero.2 h13, mul_assoc v]
  abel

/-- **Isomorphisms of bundles** which are gauge transformations of the slices on the ends: the
reference connections differ by a bounded one-form. -/
theorem Ends.IsTurned.exists_isTurn [FiniteDimensional ℝ E] [J.Boundaryless]
    (hW : W'.IsTurned W U u R) (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F'.IsCovered F.toMetricBundle (.refl M) U) : ∃ b, F'.IsTurn F U b := by
  obtain ⟨B, b, hb⟩ := exists_isBundleMap
    (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive hmul hU
  obtain rfl : B = fun _ => 1 := funext fun x => T.eq_of_sum_smul_frame_eq (x := x) fun i => by
    refine (hb.mfderiv_frame (x := x) i trivial).symm.trans ?_
    show mfderiv I I id x (T.frame i x) = _
    rw [mfderiv_id]
    simp [Matrix.one_apply]
  have h1 : F'.forms.IsSmooth b := MetricBundle.isSmooth_iff.2 fun x => hb.isSmoothAt_shift trivial
  obtain ⟨C, hC⟩ := (W.isEndSystem.isCompact_le (R + 1)).exists_bound_of_continuousOn
    h1.continuous_norm.continuousOn
  have h2 (k : κ) (t : ℝ) (y : (S k).Slice) (ht : R < ε k * t) : b ((W.endAt k).map (t, y)) =
      liftForm ((S k).bundle.gaugeTransform (u k) 0 y) := by
    refine (PiLp.ext fun i => ?_ : _ = (S k).bundle.cylinder.gaugeTransform (fun p => u k p.2) 0
      (t, y)).trans (gaugeTransform_static (hW.mem_gaugeGroup k) (fun _ => rfl) t y)
    rw [shift_map hb hW k ht, gaugeTransform_apply]
    simp
  refine ⟨b, hb, C, fun x => ?_⟩
  obtain hx | hx := le_or_gt (W.time x) (R + 1)
  · simpa using hC x hx
  have hR := hW.nonneg
  obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq (by linarith : 0 < W.time x)
  have hx : R + 1 < ε k * t := hx.trans_eq (W.isEndSystem.apply_map k (t, y) hp)
  -- the same point of the slice at an earlier time
  have h3 : ε k * (ε k * (R + 1)) = R + 1 := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have h4 : W.time ((W.endAt k).map (ε k * (R + 1), y)) = R + 1 :=
    (W.isEndSystem.apply_map k (ε k * (R + 1), y) (((W.endAt k).mem_source_map _).2
      (h3.symm ▸ by linarith))).trans h3
  have h5 : b ((W.endAt k).map (t, y)) = b ((W.endAt k).map (ε k * (R + 1), y)) := by
    rw [h2 k t y (by linarith), h2 k _ y (by linarith)]
  have h6 := hC _ h4.le
  rw [norm_norm, ← h5] at h6
  exact h6

/-- **On the ends** connections are carried by the gauge transformation. -/
theorem IsTurn.carry_map [J.Boundaryless] (h : F'.IsTurn F U b) (hW : W'.IsTurned W U u R)
    (A : M → FormSpace) (k : κ) {p : ℝ × (S k).Slice} (hp : R < ε k * p.1) :
    h.carry A ((W.endAt k).map p) =
      (S k).bundle.cylinder.gaugeTransform (fun p => u k p.2) (A ∘ (W.endAt k).map) p := by
  ext i : 1
  rw [h.carry_apply, PiLp.add_apply, formMap_one_apply, shift_map h.isBundleMap hW k hp,
    gaugeTransform_apply, hW.symm_apply k _ hp]
  rfl

theorem IsTurn.symm_carry (h : F'.IsTurn F U b) (A : M → FormSpace) :
    h.symm.carry A = h.carry.symm A := by
  funext x
  show formMap 1 (((U x).symm.symm : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) +
    -formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b x) = formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x - b x)
  rw [map_sub, ← sub_eq_add_neg, LinearIsometryEquiv.symm_symm]

section Near

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] (h : F'.IsTurn F U b) {A B : M → FormSpace}
include h

private theorem aestronglyMeasurable_carry {f : M → FormSpace}
    (hf : AEStronglyMeasurable f T.volume) : AEStronglyMeasurable
      (fun x => (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (f x) : FormSpace)) T.volume := by
  have h1 : StronglyMeasurable fun x =>
      (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : FormSpace →L[ℝ] FormSpace) :=
    stronglyMeasurable_formMap (A := fun _ => 1) (fun _ _ => stronglyMeasurable_const)
      h.symm.isBundleMap.isCovered.stronglyMeasurable
  exact aestronglyMeasurable_apply h1 hf

private theorem aestronglyMeasurable_iff {f : M → FormSpace} :
    AEStronglyMeasurable (fun x => (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (f x) : FormSpace))
      T.volume ↔ AEStronglyMeasurable f T.volume := by
  refine ⟨fun hf => (aestronglyMeasurable_carry h.symm hf).congr (ae_of_all _ fun x => ?_),
    aestronglyMeasurable_carry h⟩
  beta_reduce
  rw [LinearIsometryEquiv.symm_symm, formMap_formMap]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
private theorem carry_sub : (fun x => h.carry A x - h.carry B x) = fun x =>
    (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x - B x) : FormSpace) := funext fun x => by
  rw [h.carry_apply, h.carry_apply, add_sub_add_right_eq_sub, map_sub]

private theorem eLpNorm_carry_sub (p : ℝ≥0∞) : eLpNorm (fun x => h.carry A x - h.carry B x) p
    T.volume = eLpNorm (fun x => A x - B x) p T.volume :=
  eLpNorm_congr_norm_ae (ae_of_all _ (h.norm_carry_sub A B))

/-- The distances agree. -/
theorem IsTurn.sectionDist_carry :
    T.sectionDist (h.carry A) (h.carry B) = T.sectionDist A B := by
  simp only [MetricFrame.sectionDist, eLpNorm_carry_sub h]
  rw [carry_sub h]
  simp only [aestronglyMeasurable_iff h]

theorem IsTurn.isNear_carry : T.IsNear (h.carry A) (h.carry B) ↔ T.IsNear A B := by
  have h1 : MemLp (fun x => h.carry A x - h.carry B x) 2 T.volume ↔
      MemLp (fun x => A x - B x) 2 T.volume := by
    rw [MemLp, MemLp, eLpNorm_carry_sub h, carry_sub h, aestronglyMeasurable_iff h]
  refine ⟨fun ⟨h2, C, hC⟩ => ⟨h1.1 h2, C, fun x => ?_⟩,
    fun ⟨h2, C, hC⟩ => ⟨h1.2 h2, C, fun x => ?_⟩⟩
  · rw [← h.norm_carry_sub]
    exact hC x
  · rw [h.norm_carry_sub]
    exact hC x

/-- Connections which differ by a square integrable form, up to gauge transformations. -/
theorem IsTurn.inClass_carry : F'.InClass (h.carry A) (h.carry B) ↔ F.InClass A B := by
  constructor
  · rintro ⟨u, hu, hn⟩
    obtain ⟨B', hB'⟩ := h.carry.surjective (F'.gaugeTransform u (h.carry B))
    rw [← hB'] at hn
    obtain ⟨v, hv, rfl⟩ := h.isGaugeEquivalent_carry.1 ⟨u, hu, hB'.symm⟩
    exact ⟨v, hv, h.isNear_carry.1 hn⟩
  · rintro ⟨u, hu, hn⟩
    obtain ⟨v, hv, h1⟩ := (h.isGaugeEquivalent_carry (B := F.gaugeTransform u B)).2 ⟨u, hu, rfl⟩
    refine ⟨v, hv, ?_⟩
    rw [h1]
    exact h.isNear_carry.2 hn

end Near

/-! ### Limits -/

/-- The inverse isomorphisms of the fibres. -/
theorem Ends.IsTurned.symm (hW : W'.IsTurned W U u R) :
    W.IsTurned W' (fun x => (U x).symm) (fun k y => (u k y)⁻¹) R where
  time_eq := hW.time_eq.symm
  map_eq k _ hp := (hW.map_eq k hp).symm
  mem_gaugeGroup k := inv_mem_gaugeGroup (hW.mem_gaugeGroup k)
  nonneg := hW.nonneg
  symm_apply k p q hp := by
    have h0 := ne_zero_of_mem_gaugeGroup (hW.mem_gaugeGroup k) p.2
    rw [hW.map_eq k (hW.nonneg.trans_lt hp), LinearIsometryEquiv.symm_symm, inv_inv,
      ← LinearIsometryEquiv.eq_symm_apply, hW.symm_apply k _ hp]
    simp [mul_assoc, h0]

variable [J.Boundaryless]

/-- The transform of a critical connection. -/
def _root_.FurtherProofs.InstantonKnot.SliceDatum.transform {N : SliceDatum J}
    {u : N.Slice → ℍ[ℝ]} (hu : u ∈ N.bundle.gaugeGroup) (B : {B // N.term.IsCritical B}) :
    {B // N.term.IsCritical B} := ⟨N.bundle.gaugeTransform u B.1, B.2.gaugeTransform hu⟩

theorem _root_.FurtherProofs.InstantonKnot.SliceDatum.mk_transform {N : SliceDatum J}
    {u : N.Slice → ℍ[ℝ]} (hu : u ∈ N.bundle.gaugeGroup) (B : {B // N.term.IsCritical B}) :
    (⟦SliceDatum.transform hu B⟧ : N.CriticalClass) = ⟦B⟧ :=
  Quotient.sound (IsGaugeEquivalent.symm ⟨u, hu, rfl⟩)

/-- Where a connection over a cylinder is static, its transform is so. -/
theorem _root_.FurtherProofs.InstantonKnot.SliceDatum.gaugeTransform_eq_liftForm
    {N : SliceDatum J} {u : N.Slice → ℍ[ℝ]} (hu : u ∈ N.bundle.gaugeGroup)
    {A : ℝ × N.Slice → FormSpace} {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {p : ℝ × N.Slice}
    (h : A p = liftForm (B p.2)) : N.bundle.cylinder.gaugeTransform (fun p => u p.2) A p =
      liftForm (N.bundle.gaugeTransform u B p.2) := by
  refine Eq.trans (PiLp.ext fun i => ?_) (gaugeTransform_static (A := fun p => liftForm (B p.2)) hu
    (fun _ => rfl) p.1 p.2)
  rw [gaugeTransform_apply, gaugeTransform_apply, h]

/-- On the ends static connections become static ones. -/
private theorem carry_map_static (h : F'.IsTurn F U b) (hW : W'.IsTurned W U u R)
    {A : M → FormSpace} {k : κ} {B : (S k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {t : ℝ}
    {y : (S k).Slice} (ht : R < ε k * t) (hA : A ((W.endAt k).map (t, y)) = liftForm (B y)) :
    h.carry A ((W'.endAt k).map (t, y)) = liftForm ((S k).bundle.gaugeTransform (u k) B y) := by
  rw [hW.map_eq k (hW.nonneg.trans_lt ht), h.carry_map hW A k ht]
  exact SliceDatum.gaugeTransform_eq_liftForm (hW.mem_gaugeGroup k) hA

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] (h : F'.IsTurn F U b) (hW : W'.IsTurned W U u R) {A : M → FormSpace}

/-- **Connections near one which is constant on the ends** correspond. -/
theorem IsTurn.carry_mem_near {B : ∀ k, {B // (S k).term.IsCritical B}} (hA : A ∈ W.near B) :
    h.carry A ∈ W'.near fun k => SliceDatum.transform (hW.mem_gaugeGroup k) (B k) := by
  obtain ⟨A₀, R₀, h1, h2, h3⟩ := hA
  exact ⟨h.carry A₀, max R₀ R, h.isConnection_carry.2 h1, h.isNear_carry.2 h2, fun k t y ht =>
    carry_map_static h hW ((le_max_right _ _).trans_lt ht)
      (h3 k t y ((le_max_left _ _).trans_lt ht))⟩

include hW in
private theorem carry_mem_withLimits_of_mem {x : ∀ k, (S k).CriticalClass}
    (hA : A ∈ W.withLimits x) : h.carry A ∈ W'.withLimits x := by
  obtain ⟨A₀, R₀, h1, h2, h3⟩ := hA
  refine ⟨h.carry A₀, max R₀ R, h.isConnection_carry.2 h1, h.inClass_carry.2 h2, fun k => ?_⟩
  obtain ⟨B, hB, h4⟩ := h3 k
  exact ⟨SliceDatum.transform (hW.mem_gaugeGroup k) B, (SliceDatum.mk_transform _ B).trans hB,
    fun t y ht => carry_map_static h hW ((le_max_right _ _).trans_lt ht)
      (h4 t y ((le_max_left _ _).trans_lt ht))⟩

include hW in
/-- **Connections which correspond have the same limits.** -/
theorem IsTurn.carry_mem_withLimits {x : ∀ k, (S k).CriticalClass} :
    h.carry A ∈ W'.withLimits x ↔ A ∈ W.withLimits x := by
  refine ⟨fun hA => ?_, carry_mem_withLimits_of_mem h hW⟩
  rw [← h.carry.symm_apply_apply A, ← h.symm_carry]
  exact carry_mem_withLimits_of_mem h.symm hW.symm hA

end FurtherProofs.InstantonKnot.QuaternionBundle
