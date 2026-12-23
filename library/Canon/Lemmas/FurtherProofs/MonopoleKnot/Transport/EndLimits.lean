/-
Limits at the ends of four-manifolds with isomorphic spin-c structures.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.OfDimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.LimitTransforms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.EndFields
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Ends

/-!
# Limits of corresponding pairs

An isomorphism of spin-c structures is a gauge transformation on the ends which does not depend on
the time.  Then pairs which correspond to each other have the same limits at the ends.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.isAsymptotic_carry_iff`: pairs which
  tend to critical points.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.isNear_carry_iff`: pairs which are near each
  other.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.carry_mem_withLimits_iff`: the limits.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold WithLp MonopoleFloer MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Transport

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4}
  {S' : SpincBundle T'} {S : SpincBundle T} {F : S'.Transport S} {κ : Type*} {N : κ → SliceDatum}
  {ε : κ → ℝ} {W' : S'.Ends N ε} {W : S.Ends N ε} {η : ∀ k, (N k).Slice → Circle}

private theorem IsFlat.gaugeField_inv (h : F.IsFlat W' W η) (k : κ)
    (x : MonopoleFloer.Field (N k).Slice) :
    gaugeField (N k).isLocalFrameOn (N k).field (fun y => (η k y : ℂ)⁻¹)
      (gaugeField (N k).isLocalFrameOn (N k).field (fun y => (η k y : ℂ)) x) = x := by
  have h1 (y : (N k).Slice) : (η k y : ℂ) * (η k y : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (η k y).coe_ne_zero
  rw [gaugeField_gaugeField (N k).field_ne_zero (inv_mem_gaugeGroup (h.mem_gaugeGroup k))
    (h.mem_gaugeGroup k)]
  simp only [h1, gaugeField_one]

/-- Fields on two manifolds whose slices on an end are gauge transforms. -/
private theorem isAsymptotic_of_slice_eq (W : S.Ends N ε) (W' : S'.Ends N ε) {k : κ}
    {u : M → PairSpace} {u' : M' → PairSpace} (hu : S.pairs.IsSmooth u)
    {x : MonopoleFloer.Field (N k).Slice} (hx : IsSmoothField x) {g : (N k).Slice → ℂ}
    (hg : g ∈ gaugeGroup (N k).Slice) (h : ∀ t, 1 < ε k * t →
      (W'.toEnd k).time u' t = (W.toEnd k).time u t ∧ (W'.toEnd k).slice u' t =
        gaugeField (N k).isLocalFrameOn (N k).field g ((W.toEnd k).slice u t))
    {r δ : ℝ} (hux : (W.toEnd k).IsAsymptotic u x r δ) : (W'.toEnd k).IsAsymptotic u'
      (gaugeField (N k).isLocalFrameOn (N k).field g x : MonopoleFloer.Field (N k).Slice)
        (max r 1) δ := by
  refine ⟨fun t ht => ?_, fun m => ?_⟩
  · obtain ⟨htr, ht1⟩ := max_lt_iff.1 ht
    exact (h t ht1).1.trans (hux.time_eq_zero t htr)
  · obtain ⟨C, hC⟩ := hux.pathNorm_le m
    obtain ⟨D, hD⟩ := (W.toEnd k).exists_pathNormNat_gaugeField_sub_le hu hx hg m
    refine ⟨|D| * C, fun s hsr => ?_⟩
    obtain ⟨hsr, hs1⟩ := max_lt_iff.1 hsr
    refine (hD _ (fun t ht => (h t ht).2) s hs1).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self D) (hC s hsr) (Real.sqrt_nonneg _) (abs_nonneg D)

/-- **Limits of corresponding pairs** are gauge transforms. -/
theorem IsFlat.isAsymptotic_carry_iff (h : F.IsFlat W' W η) {u : M → PairSpace}
    {x x' : ∀ k, MonopoleFloer.Field (N k).Slice} (hx : ∀ k, IsSmoothField (x k))
    (hx' : ∀ k, gaugeField (N k).isLocalFrameOn (N k).field (fun y => (η k y : ℂ)) (x k) = x' k) :
    IsAsymptotic W'.toEnd (F.carry u) x' ↔ IsAsymptotic W.toEnd u x := by
  obtain rfl := funext hx'
  have hn (k : κ) := SeibergWitten.contMDiff_direction (N k).isLocalFrameOn (N k).field
    (N k).contMDiff_field (N k).field_ne_zero
  refine ⟨fun ⟨hu, h1⟩ => ⟨F.isSmooth_carry_iff.1 hu, fun k => ?_⟩,
    fun ⟨hu, h1⟩ => ⟨F.isSmooth_carry_iff.2 hu, fun k => ?_⟩⟩
  · obtain ⟨r, δ, hδ, h2⟩ := h1 k
    refine ⟨max r 1, δ, hδ, ?_⟩
    have h3 := isAsymptotic_of_slice_eq W' W hu (isSmoothField_gaugeField (hn k)
      (h.mem_gaugeGroup k) (hx k)) (inv_mem_gaugeGroup (h.mem_gaugeGroup k)) (fun t ht => by
        obtain ⟨h3, h4⟩ := h.time_slice_carry ht u
        exact ⟨h3.symm, (h.gaugeField_inv k _).symm.trans (congrArg _ h4.symm)⟩) h2
    rwa [h.gaugeField_inv] at h3
  · obtain ⟨r, δ, hδ, h2⟩ := h1 k
    exact ⟨_, δ, hδ, isAsymptotic_of_slice_eq W W' hu (hx k) (h.mem_gaugeGroup k)
      (fun t ht => h.time_slice_carry ht u) h2⟩

/-- **Constant pairs on the ends** correspond to each other. -/
private theorem IsFlat.isConstantAfter (h : F.IsFlat W' W η) {a : ∀ k, (N k).CriticalClass}
    {v : M → PairSpace} :
    (∃ R, ∀ k, (W'.toEnd k).IsConstantAfter (F.carry v) (a k) R) ↔
      ∃ R, ∀ k, (W.toEnd k).IsConstantAfter v (a k) R := by
  have h0 {k : κ} {x : MonopoleFloer.Field (N k).Slice}
      (hx : (a k).IsRepresentedBy x) {g : (N k).Slice → ℂ}
      (hg : g ∈ gaugeGroup (N k).Slice) := hx.gaugeField hg
  refine ⟨fun ⟨R, hR⟩ => ⟨max R 1, fun k => ?_⟩, fun ⟨R, hR⟩ => ⟨max R 1, fun k => ?_⟩⟩
  · obtain ⟨x, hx, hR⟩ := hR k
    refine ⟨_, h0 hx (inv_mem_gaugeGroup (h.mem_gaugeGroup k)), fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := max_lt_iff.1 ht
    obtain ⟨h3, h4⟩ := h.time_slice_carry h2 v
    obtain ⟨h5, h6⟩ := hR t h1
    refine ⟨h3.symm.trans h5, ?_⟩
    exact (h.gaugeField_inv k _).symm.trans (congrArg _ (h4.symm.trans h6))
  · obtain ⟨x, hx, hR⟩ := hR k
    refine ⟨_, h0 hx (h.mem_gaugeGroup k), fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := max_lt_iff.1 ht
    obtain ⟨h3, h4⟩ := h.time_slice_carry h2 v
    obtain ⟨h5, h6⟩ := hR t h1
    exact ⟨h3.trans h5, h4.trans (congrArg _ h6)⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I' M'] [SigmaCompactSpace M']

/-- **Pairs which are near** each other. -/
theorem isNear_carry_iff (F : S'.Transport S) {u v : M → PairSpace} (hu : S.pairs.IsSmooth u)
    (hv : S.pairs.IsSmooth v) : T'.IsNear (F.carry u) (F.carry v) ↔ T.IsNear u v := by
  obtain ⟨C, hC, h⟩ := F.exists_norm_linear_le
  obtain ⟨Φ, hΦ⟩ := F.exists_values
  have h1 : (fun x => F.carry u x - F.carry v x) =
      fun x => F.linear x (u (F.map x) - v (F.map x)) := funext fun x => by
    rw [carry_apply, carry_apply, sub_sub_sub_cancel_right, ← linear_apply, ← linear_apply, map_sub]
  have h2 : S.pairs.IsSmooth fun y => u y - v y := hu.sub hv
  have h3 := F.isSmooth_linear_iff.2 h2
  have h4 (x : M') (p : PairSpace) : ‖F.value x p‖ = ‖p‖ :=
    ((turnIsometry (F.phase x)).norm_map _).trans ((F.rotation.target (F.map x)).norm_map p)
  refine ⟨fun ⟨h5, B, hB⟩ => ⟨?_, C * B, fun y => ?_⟩, fun ⟨h5, B, hB⟩ => ⟨?_, C * B, fun x => ?_⟩⟩
  · rw [h1] at h5
    have h6 : ∀ᵐ x ∂T'.volume, ‖u (F.map x) - v (F.map x)‖ ≤ C * ‖Φ.symm h5.toLp (F.map x)‖ := by
      have h7 := hΦ (Φ.symm h5.toLp)
      rw [Φ.apply_symm_apply] at h7
      filter_upwards [h7, h5.coeFn_toLp] with x h8 h9
      rw [← h4 x (Φ.symm h5.toLp (F.map x)), ← h8, h9]
      exact (h x _).2
    exact (Lp.memLp (Φ.symm h5.toLp)).of_le_mul h2.stronglyMeasurable.aestronglyMeasurable
      ((F.ae_iff fun y => ‖u y - v y‖ ≤ C * ‖Φ.symm h5.toLp y‖).1 h6)
  · obtain ⟨x, rfl⟩ := F.equiv.surjective y
    exact (h x _).2.trans (mul_le_mul_of_nonneg_left
      ((congrArg norm (congrFun h1 x)).symm.trans_le (hB x)) hC)
  · rw [h1]
    refine (Lp.memLp (Φ h5.toLp)).of_le_mul (c := C) h3.stronglyMeasurable.aestronglyMeasurable ?_
    filter_upwards [hΦ h5.toLp, (F.ae_iff _).2 h5.coeFn_toLp] with x h6 h7
    rw [h6, h4, h7]
    exact (h x _).1
  · exact (congrArg norm (congrFun h1 x)).trans_le ((h x _).1.trans
      (mul_le_mul_of_nonneg_left (hB _) hC))

/-- **The limits** of corresponding pairs. -/
theorem IsFlat.carry_mem_withLimits_iff (h : F.IsFlat W' W η) {a : ∀ k, (N k).CriticalClass}
    {u : M → PairSpace} (hu : S.pairs.IsSmooth u) :
    F.carry u ∈ withLimits W'.toEnd a ↔ u ∈ withLimits W.toEnd a := by
  have h0 (u : M' → PairSpace) : ∃ v, F.carry v = u :=
    ⟨fun y => (F.linear (F.equiv.symm y)).symm
      (u (F.equiv.symm y) - -toLp 2 (F.form (F.equiv.symm y), 0)), funext fun x => by
        simp [carry, Problem.carry]⟩
  constructor
  · rintro ⟨v', w', R, h1, h2, h3, h4⟩
    obtain ⟨v, rfl⟩ := h0 v'
    obtain ⟨w, rfl⟩ := h0 w'
    have h5 := F.isGaugeEquivalent_carry_iff.1 h2
    have h6 := F.isSmooth_carry_iff.1 h1
    obtain ⟨R', h7⟩ := h.isConstantAfter.1 ⟨R, h4⟩
    exact ⟨v, w, R', h6, h5, (F.isNear_carry_iff (IsGaugeEquivalent.isSmooth h5 hu) h6).1 h3, h7⟩
  · rintro ⟨v, w, R, h1, h2, h3, h4⟩
    obtain ⟨R', h7⟩ := h.isConstantAfter.2 ⟨R, h4⟩
    exact ⟨_, _, R', F.isSmooth_carry_iff.2 h1, F.isGaugeEquivalent_carry_iff.2 h2,
      (F.isNear_carry_iff (IsGaugeEquivalent.isSmooth h2 hu) h1).2 h3, h7⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Transport
