/-
Right sides of the linearised equation which are placed far out on an end of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ThreePieces
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.PlacedForms

/-!
# Right sides which are placed far out on an end

A one-form over the cylinder over an end of a four-orbifold which decays exponentially is moved far
out on the end and cut off where the end begins.  The sections over the orbifold decay
exponentially, their norms are bounded, and in the norm of square integrable sections they approach
the one-form which is glued to the long neck on the end.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPlaced`

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPlaced.mem_decayingValues`
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPlaced.exists_valueSize_le`
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPlaced.tendsto_valueClass`
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Filter Set MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart tendsto_tailLp translate)
open FurtherProofs.PropertyP (FormSpace neckLeft)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Functions over the cylinder which are glued to an end. -/
private theorem IsEndSystem.coeFn_glueF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] {n : ℕ} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [J.Boundaryless] {T : MetricFrame I M (n + 1)} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}
    (h : IsEndSystem τ Φ) (k : κ) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle (Φ k).frame.cylinder V}
    (hF' : ∀ c, F'.IsIdentification F' (translate (Φ k).Slice c))
    (hF : F'.IsIdentification F (Φ k).map) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (r : Ioi (0 : ℝ)) {f : Lp W 2 (Φ k).frame.cylinder.volume} {w : ℝ × (Φ k).Slice → W}
    (hf : f =ᵐ[(Φ k).frame.cylinder.volume] w) :
    (h.pieces k W hF' hF r).glueF (0, f) =ᵐ[T.volume] fun x =>
      neckLeft ((h.neck k r.2).swap.time x / r) • w ((h.neck k r.2).right.symm x) := by
  have hX := (h.neck k r.2).swap.isSharedCutoff
  have h1 : (h.pieces k W hF' hF r).glueF (0, f) = hX.symm.cutLp W f :=
    (congrArg (· + _) (map_zero ((h.neck k r.2).isSharedCutoff.symm.cutLp W))).trans (zero_add _)
  rw [h1]
  filter_upwards [hX.symm.coeFn_cutLp f, hX.symm.toIsIdentification.ae_comp hf] with x h2 h3
  refine h2.trans ?_
  by_cases hx : x ∈ (h.neck k r.2).swap.left.symm.source
  · exact congrArg (_ • ·) (h3 hx)
  · rw [hX.symm.eq_zero hx, zero_smul, zero_smul]

namespace QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The place of the cylinder on the end. -/
private theorem isIdentification_place (W : F.Ends N ε) (k : κ) (r : ℝ) :
    T.IsIdentification (N k).frame.cylinder
      ((translate (N k).Slice (ε k * (2 * r + 3))).trans (W.endAt k).map).symm :=
  (((N k).bundle.toMetricBundle.isIdentification_translate _).trans
    (W.endAt k).isIdentification).toIsIdentification.symm

variable [J.Boundaryless]

/-- **Sections which are placed on an end**: the one-form `w` over the cylinder over the end `k`,
moved out by `2 r + 3` and cut off where the end begins. -/
structure IsPlaced (W : F.Ends N ε) (k : κ) (w : (N k).cylinder.decayingForms)
    (y : Ioi (0 : ℝ) → M → FormSpace) : Prop where
  /-- They are smooth. -/
  isSmooth (r : Ioi (0 : ℝ)) : F.values.IsSmooth (y r)
  /-- They vanish with all derivatives off the end. -/
  orderSize_eq_zero (r : Ioi (0 : ℝ)) (m : ℕ) {x : M} (hx : x ∉ (W.endAt k).map.target) :
    F.values.orderSize m (y r) x = 0
  /-- Their values on the end. -/
  apply_map (r : Ioi (0 : ℝ)) {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
    y r ((W.endAt k).map p) =
      Real.smoothTransition (ε k * p.1) • w.1 (p.1 - ε k * (2 * r + 3), p.2)

namespace IsPlaced

variable {W : F.Ends N ε} {k : κ} {w : (N k).cylinder.decayingForms}
  {y : Ioi (0 : ℝ) → M → FormSpace} (h : W.IsPlaced k w y)

include h

/-- They vanish off the end. -/
theorem apply_eq_zero (r : Ioi (0 : ℝ)) {x : M} (hx : x ∉ (W.endAt k).map.target) : y r x = 0 :=
  enorm_eq_zero.1 (nonpos_iff_eq_zero.1 ((F.values.enorm_le_orderSize 0 (y r) x).trans_eq
    (h.orderSize_eq_zero r 0 hx)))

/-- The section and the cylinder which is glued to the end agree up to late times. -/
private theorem enorm_sub_le {r : Ioi (0 : ℝ)} {p : ℝ × (N k).Slice} {x : M}
    (hx : x ∈ (W.endAt k).map.target) (hp : (W.isEndSystem.neck k r.2).right.symm x = p) :
    ‖imaginaryPart (y r x) - neckLeft ((W.isEndSystem.neck k r.2).swap.time x / r) •
      imaginaryPart (w.1 p)‖ₑ ≤ {p : ℝ × (N k).Slice | r / 2 ≤ -ε k * p.1}.indicator
        (fun p => ‖imaginaryPart (w.1 p)‖ₑ) p := by
  have hr : (0 : ℝ) < r := r.2
  have h2 := ((W.endAt k).mem_source_map _).1 ((W.endAt k).map.map_target hx)
  have h3 := h.apply_map r h2
  have h4 : ((W.endAt k).map.symm x).1 = p.1 + ε k * (2 * r + 3) := by
    rw [← hp]
    exact (neg_add_cancel_right _ _).symm
  have h5 : (((W.endAt k).map.symm x).1 - ε k * (2 * r + 3), ((W.endAt k).map.symm x).2) = p := hp
  have h6 : ε k * ((W.endAt k).map.symm x).1 = ε k * p.1 + (2 * r + 3) := by
    rw [h4, mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  rw [(W.endAt k).map.right_inv hx, h5, h6] at h3
  set c := neckLeft ((W.isEndSystem.neck k r.2).swap.time x / r)
  rw [h3, map_smul, ← sub_smul]
  by_cases hpr : r / 2 ≤ -ε k * p.1
  · rw [indicator_of_mem (show p ∈ {p : ℝ × (N k).Slice | r / 2 ≤ -ε k * p.1} from hpr), enorm_smul]
    refine mul_le_of_le_one_left zero_le ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_one, abs_le]
    have h7 : 0 ≤ c := InstantonKnot.neckLeft_nonneg _
    have h8 : c ≤ 1 := Real.cos_le_one _
    have h9 := Real.smoothTransition.nonneg (ε k * p.1 + (2 * r + 3))
    have h10 := Real.smoothTransition.le_one (ε k * p.1 + (2 * r + 3))
    constructor <;> linarith
  · rw [indicator_of_notMem (show p ∉ {p : ℝ × (N k).Slice | r / 2 ≤ -ε k * p.1} from hpr)]
    have h7 := ((W.isEndSystem.neck k r.2).swap.isSharedCutoff.eventuallyEq_one
      ((W.isEndSystem.neck k r.2).swap.eventuallyEq_one (x := p) (not_le.1 hpr))).2.self_of_nhds
    have h8 : (W.isEndSystem.neck k r.2).swap.left p = x := by
      refine Eq.trans ?_ ((W.endAt k).map.right_inv hx)
      exact congrArg (W.endAt k).map (Prod.ext h4.symm (congrArg Prod.snd h5).symm)
    rw [h8] at h7
    have h9 : c = 1 := h7
    rw [h9, Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_smul, enorm_zero]

variable [I.Boundaryless]

/-- Their derivatives on the end. -/
private theorem exists_orderSize_map_le (m : ℕ) : ∃ C : ℝ≥0, ∀ r (p : ℝ × (N k).Slice),
    0 < ε k * p.1 → F.values.orderSize m (y r) ((W.endAt k).map p) ≤
      C * (N k).bundle.cylinder.forms.orderSize m w.1 (p.1 - ε k * (2 * r + 3), p.2) := by
  have hφ : ContDiff ℝ ∞ fun t => Real.smoothTransition (ε k * t) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  obtain ⟨C, hC⟩ := (N k).frame.exists_orderSize_smul_le m hφ fun j => by
    refine (forall_isBddSmooth_iteratedDeriv (isBddSmooth_of_eventually_const hφ
      (p := Real.smoothTransition (-ε k)) (q := Real.smoothTransition (ε k)) (fun t ht => ?_)
        fun t ht => ?_) j 0).exists_bound
    all_goals rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;> rw [h]
    · rw [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.zero_of_nonpos] <;> linarith
    · rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le] <;> linarith
    · rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le] <;> linarith
    · rw [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.zero_of_nonpos] <;> linarith
  refine ⟨C, fun r p hp => ?_⟩
  have hps : p ∈ (W.endAt k).map.source := ((W.endAt k).mem_source_map p).2 hp
  have hw := w.2.1.1
  have h2 := ((N k).bundle.toMetricBundle.isIdentification_translate (-(ε k * (2 * r + 3)))).forms
  have h3 : (N k).bundle.cylinder.forms.IsSmooth
      fun q => w.1 (q.1 - ε k * (2 * r + 3), q.2) :=
    MetricBundle.isSmooth_iff.2 fun q => (h2.isSmoothAt_comp_iff (mem_univ _)).2 (hw.isSmoothAt _)
  rw [← (W.endAt k).isIdentification.values.orderSize_comp m hps ((h.isSmooth r).isSmoothAt _),
    (N k).bundle.toMetricBundle.cylinder_values]
  refine (MetricBundle.orderSize_congr_of_eventuallyEq m ?_).trans_le ((hC _ _ _ h3 p).trans_eq
    (congrArg (_ * ·) (h2.orderSize_comp m (mem_univ p) (hw.isSmoothAt _))))
  filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds hp]
    with q hq using h.apply_map r hq

variable [Finite κ]

/-- **Sections which are placed on an end** decay exponentially. -/
theorem mem_decayingValues (r : Ioi (0 : ℝ)) : y r ∈ W.decayingValues := by
  refine ⟨h.isSmooth r, fun x i => ?_,
    (exists_orderSize_le_exp_iff (W := W) (h.isSmooth r)).2 fun l => ?_⟩
  · by_cases hx : x ∈ (W.endAt k).map.target
    · have h2 := ((W.endAt k).mem_source_map _).1 ((W.endAt k).map.map_target hx)
      rw [← (W.endAt k).map.right_inv hx, h.apply_map r h2, PiLp.smul_apply, Quaternion.re_smul,
        w.2.1.2, smul_zero]
    · rw [h.apply_eq_zero r hx]
      rfl
  obtain ⟨d, hd, hw⟩ := w.2.2
  refine ⟨d, hd, fun m => ?_⟩
  by_cases hl : l = k
  · subst hl
    obtain ⟨C, hC⟩ := h.exists_orderSize_map_le m
    obtain ⟨D, hD⟩ := hw m
    refine ⟨C * D * (Real.exp (d * (2 * r + 4))).toNNReal, 2 * r + 5, fun p hp => ?_⟩
    have hr : (0 : ℝ) < r := r.2
    refine (hC r p (by linarith)).trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ((hD _).trans (mul_le_mul' le_rfl ?_))
    rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    set s := p.1 - ε l * (2 * r + 3)
    have h2 : ε l * s = ε l * p.1 - (2 * r + 3) := by
      rw [mul_sub, ← mul_assoc, W.sign_mul_self, one_mul]
    have h3 : ε l * s ≤ |s| := by
      refine (le_abs_self _).trans_eq ?_
      rw [abs_mul, show |ε l| = 1 from (W.toEnd l).toEnd.abs_sign, one_mul]
    have h4 := (N l).max_time_cylinder (s, p.2)
    have h5 : |s| - 1 ≤ (N l).cylinder.time (s, p.2) := by
      rw [max_eq_right (b := |s| - 1) (by linarith)] at h4
      rcases le_total ((N l).cylinder.time (s, p.2)) 0 with h6 | h6
      · rw [max_eq_left h6] at h4
        linarith
      · exact h4.ge.trans_eq (max_eq_right h6)
    nlinarith
  · refine ⟨0, 1, fun p hp => (h.orderSize_eq_zero r m fun hx => ?_).trans_le zero_le⟩
    exact disjoint_left.1 (W.isEndSystem.disjoint hl) ((W.endAt l).map.map_source
      (((W.endAt l).mem_source_map p).2 (one_pos.trans_le hp))) hx

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The norms of sections which are placed on an end** are bounded. -/
theorem exists_valueSize_le (m : ℕ) :
    ∃ C, ∀ r, W.valueSize m ⟨y r, h.mem_decayingValues r⟩ ≤ C := by
  obtain ⟨C, hC⟩ := h.exists_orderSize_map_le m
  refine ⟨_, fun r => ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := C))
    (eLpNorm_orderSize_ne_top (N k).cylinder m w.2.2)) (eLpNorm_le_of_le_comp
      (isIdentification_place W k r) (MetricBundle.measurable_orderSize m w.2.1.1)
        (fun x hx => h.orderSize_eq_zero r m fun hx' => hx ⟨hx', mem_univ _⟩) fun x hx => ?_)⟩
  have h2 := (W.endAt k).map.map_target hx.1
  have h3 := hC r _ (((W.endAt k).mem_source_map _).1 h2)
  rw [(W.endAt k).map.right_inv hx.1] at h3
  exact h3

/-- **Sections which are placed far out** on an end approach the one-form which is glued to it. -/
theorem tendsto_valueClass [T2Space M] :
    Tendsto (fun r => W.valueClass ⟨y r, h.mem_decayingValues r⟩ - (W.pieces k r).glueF
      (0, (N k).bundle.cylinder.imaginaryForms.jetValue ((N k).cylinder.formJet w))) atTop
        (𝓝 0) := by
  have hs : Measurable fun p : ℝ × (N k).Slice => -ε k * p.1 := by fun_prop
  set f := (N k).bundle.cylinder.imaginaryForms.jetValue ((N k).cylinder.formJet w)
  have hf : f =ᵐ[(N k).frame.cylinder.volume] fun p => imaginaryPart (w.1 p) :=
    (isJet_formJet (W := (N k).cylinder) w).fst_ae_eq
  have h2 : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) / 2) atTop atTop :=
    Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le
  refine squeeze_zero_norm (fun r => ?_) ((tendsto_tailLp hs f).comp h2)
  have h3 := W.isEndSystem.coeFn_glueF k (F := F.imaginaryForms)
    (F' := (N k).bundle.cylinder.imaginaryForms)
    (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    ((W.endAt k).isIdentification.forms.restrict _ _) r hf
  have h4 := eLpNorm_le_of_le_comp (isIdentification_place W k r) (K := 1)
    (f := {p : ℝ × (N k).Slice | r / 2 ≤ -ε k * p.1}.indicator fun p => ‖imaginaryPart (w.1 p)‖ₑ)
    ((imaginaryPart.continuous.comp_stronglyMeasurable
      w.2.1.1.stronglyMeasurable).enorm.indicator (measurableSet_le measurable_const hs))
    (g := fun x => ‖imaginaryPart (y r x) - neckLeft ((W.isEndSystem.neck k r.2).swap.time x / r) •
      imaginaryPart (w.1 ((W.isEndSystem.neck k r.2).right.symm x))‖ₑ) (fun x hx => by
          have h5 : x ∉ (W.endAt k).map.target := fun h => hx ⟨h, mem_univ _⟩
          have h6 := (W.isEndSystem.neck k r.2).swap.isSharedCutoff.symm.eq_zero (x := x)
            fun h => h5 h.1.1
          rw [h.apply_eq_zero r h5, h6, zero_smul, map_zero, sub_zero, enorm_zero])
    fun x hx => (h.enorm_sub_le hx.1 rfl).trans_eq (one_mul _).symm
  rw [ENNReal.coe_one, one_mul] at h4
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (Eq.trans_le ?_ (h4.trans_eq ?_))
  · refine eLpNorm_congr_enorm_ae ?_
    filter_upwards [Lp.coeFn_sub (W.valueClass ⟨y r, h.mem_decayingValues r⟩)
      ((W.pieces k r).glueF (0, f)), toForm_valueClass (W := W) ⟨y r, h.mem_decayingValues r⟩, h3]
        with x h5 h6 h7
    have h8 : W.valueClass ⟨y r, h.mem_decayingValues r⟩ x = imaginaryPart (y r x) :=
      (InstantonKnot.imaginaryPart_toForm _).symm.trans
        (congrArg (InstantonKnot.imaginaryPart (n := 4)) h6)
    rw [enorm_eq_self, h5, Pi.sub_apply, h8]
    exact congrArg (fun v => ‖imaginaryPart (y r x) - v‖ₑ) h7
  · refine eLpNorm_congr_enorm_ae ?_
    filter_upwards [hf, InstantonKnot.coeFn_tailLp hs (r / 2) f] with p h5 h6
    rw [enorm_eq_self, h6]
    by_cases hp : p ∈ {p : ℝ × (N k).Slice | r / 2 ≤ -ε k * p.1}
    · rw [indicator_of_mem hp, indicator_of_mem hp, h5]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp, enorm_zero]

end IsPlaced

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
