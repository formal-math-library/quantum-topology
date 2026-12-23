/-
Solutions with given limits tend to them at the ends with their first derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.SolutionCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Exponential
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.StaticGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.UniqueLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Matched
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.FlowLimit

/-!
# Solutions tend to their limits

Let a connection on a four-manifold with cylindrical ends have given limits in the mean, and solve
the equation of anti-self-duality with the slice terms far out.  If the critical connections of the
slices are irreducible and non-degenerate, then the connection tends to them exponentially with its
first derivatives, after a gauge transformation of the whole manifold.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isAsymptotic`: the limits.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_orderSize_le`: all derivatives are
  bounded after a gauge transformation.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Slice

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J} [ConnectedSpace N.Slice]

/-- **Solutions in a temporal gauge** tend to a critical connection with all derivatives. -/
private theorem exists_isCritical_expDecays (hN : N.term.IsRegular) {ε r : ℝ}
    {D : ℝ × N.Slice → FormSpace} {B₀ : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : N.term.HasLimit ε r D B₀) {w : ℝ × N.Slice → ℍ[ℝ]} (hw : w ∈ N.bundle.cylinder.gaugeGroup)
    (h0 : ∀ p, N.bundle.cylinder.gaugeTransform w D p 0 = 0) :
    ∃ B, N.term.IsCritical B ∧ ∃ δ > 0, ∀ m, ExpDecays δ fun s => ⨆ y,
      N.bundle.forms.cylinder.orderSize m (fun p =>
        timeSlice (N.bundle.cylinder.gaugeTransform w D) p.1 p.2 - B p.2) (ε * s, y) := by
  have hε : |ε| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sq, h.mul_self, one_pow]
  obtain ⟨R, δ, hδ, C, hC⟩ := N.exists_gradient_le_of_hasLimit hN h
  have h1 := h.toIsSolutionOn.gaugeTransform hw
  have h2 := N.term.isFlowLine_timeSlice h1.isConnection h0 h1.selfDualCurvature_add
  have h3 : {t | max r R < ε * t} ⊆ {t | r ≤ ε * t} := fun t ht => (le_max_left r R).trans ht.le
  obtain ⟨B, hB, hd⟩ := (h2.mono h3).exists_isCritical_expDecays (C := C) N.frame.finrank_eq hδ hε
    fun t ht y => by
      rw [h2.velocity_eq (h3 ht), norm_neg, timeSlice_gaugeTransform hw.1,
        N.term.norm_gradient_gaugeTransform
          (h.isConnection.isConnectionPath_timeSlice.isConnection t)
          (QuaternionBundle.slice_mem_gaugeGroup hw t)]
      exact hC t y ((le_max_right r R).trans (le_of_lt ht))
  exact ⟨B, hB, δ, hδ, hd⟩

end Slice

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {A : M → FormSpace} {k : κ} {p : ℝ × (N k).Slice}

omit [J.Boundaryless] [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] in
/-- Gauge transforms on an end are gauge transforms on the cylinder. -/
private theorem gaugeTransform_map {u : M → ℍ[ℝ]} {w : ℝ × (N k).Slice → ℍ[ℝ]}
    {D : ℝ × (N k).Slice → FormSpace} (hu : F.IsSmooth u) (hp : p ∈ (W.endAt k).map.source)
    (hw : u ∘ (W.endAt k).map =ᶠ[𝓝 p] w) (hD : A ((W.endAt k).map p) = D p) :
    F.gaugeTransform u A ((W.endAt k).map p) = (N k).bundle.cylinder.gaugeTransform w D p := by
  ext i : 1
  have h1 := (MetricBundle.deriv_congr_of_eventuallyEq hw i).symm.trans
    ((W.endAt k).isIdentification.deriv_comp hp (hu.isDiffAt _) i)
  refine Eq.trans ?_ (congrArg (fun v => (w p)⁻¹ * D p i * w p + (w p)⁻¹ * v) h1.symm)
  rw [QuaternionBundle.gaugeTransform_apply, hD, ← hw.self_of_nhds]
  rfl

/-- **A solution in a temporal gauge of an end** tends to a critical connection of the slice. -/
private theorem exists_orderSize_sub_le [ConnectedSpace (N k).Slice] (hN : (N k).term.IsRegular)
    {r R : ℝ} {D : ℝ × (N k).Slice → FormSpace}
    {B₀ : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : (N k).term.HasLimit (ε k) r D B₀)
    {u g : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) (hg : g ∈ F.gaugeGroup) (hA : F.IsConnection A)
    (hDA : ∀ p : ℝ × (N k).Slice, r ≤ ε k * p.1 →
      D =ᶠ[𝓝 p] F.gaugeTransform u A ∘ (W.endAt k).map)
    {w : ℝ × (N k).Slice → ℍ[ℝ]} (hw : w ∈ (N k).bundle.cylinder.gaugeGroup)
    (h0 : ∀ p, (N k).bundle.cylinder.gaugeTransform w D p 0 = 0)
    {v : (N k).Slice → ℍ[ℝ]} (hv : v ∈ (N k).bundle.gaugeGroup) (hR : 0 ≤ R)
    (hgv : ∀ p : ℝ × (N k).Slice, R < ε k * p.1 →
      g ((W.endAt k).map p) = u ((W.endAt k).map p) * w p * v p.2) :
    ∃ B, (N k).term.IsCritical B ∧ ∃ δ > 0, ∀ m, ∃ (C : ℝ≥0) (R' : ℝ), ∀ A₁ : M → FormSpace,
      F.IsConnection A₁ → (∀ t y, 1 < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm (B y)) →
        ∀ p : ℝ × (N k).Slice, R' ≤ ε k * p.1 → F.forms.orderSize m
          (fun x => F.gaugeTransform g A x - A₁ x) ((W.endAt k).map p) ≤
            C * ENNReal.ofReal (Real.exp (-δ * (ε k * p.1))) := by
  have hv' := QuaternionBundle.static_mem_gaugeGroup hv
  set D' := (N k).bundle.cylinder.gaugeTransform (w * fun p => v p.2) D
  have hD' (q : ℝ × (N k).Slice) : D' q = liftForm (timeSlice D' q.1 q.2) := by
    have h1 : D' q = (N k).bundle.cylinder.gaugeTransform (fun p => v p.2)
        ((N k).bundle.cylinder.gaugeTransform w D) q :=
      congrFun (QuaternionBundle.gaugeTransform_mul hw hv' D) q
    have h2 : D' q 0 = 0 := by
      rw [h1, QuaternionBundle.gaugeTransform_static hv h0 q.1 q.2]
      rfl
    exact PiLp.ext (Fin.cases h2 fun i => rfl)
  obtain ⟨B, hB, δ, hδ, hd⟩ := exists_isCritical_expDecays hN h (mul_mem hw hv') fun p =>
    congrArg (fun a : FormSpace => a 0) (hD' p)
  refine ⟨B, hB, δ, hδ, fun m => ?_⟩
  obtain ⟨C, hC⟩ := hd m
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hC
  refine ⟨C, max (max r R) (max 1 R₁) + 1, fun A₁ hA₁ hAB p hp => ?_⟩
  have hr : max (max r R) (max 1 R₁) < ε k * p.1 := by linarith
  have hO : IsOpen {q : ℝ × (N k).Slice | max (max r R) (max 1 R₁) < ε k * q.1} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  have hρ := mul_mem (QuaternionBundle.inv_mem_gaugeGroup hu) hg
  have hgu : u * ((fun x => (u x)⁻¹) * g) = g := funext fun x =>
    mul_inv_cancel_left₀ (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x) (g x)
  -- the difference on the cylinder
  have h1 : (fun x => F.gaugeTransform g A x - A₁ x) ∘ (W.endAt k).map =ᶠ[𝓝 p]
      fun q => headForm 3 ℍ[ℝ] (timeSlice D' q.1 q.2 - B q.2) := by
    filter_upwards [hO.mem_nhds hr] with q hq
    obtain ⟨⟨hqr, hqR⟩, hq1, -⟩ : (r < ε k * q.1 ∧ R < ε k * q.1) ∧ 1 < ε k * q.1 ∧
      R₁ < ε k * q.1 := by simpa only [max_lt_iff] using hq
    have h2 : F.gaugeTransform g A ((W.endAt k).map q) = D' q := by
      rw [← hgu, QuaternionBundle.gaugeTransform_mul hu hρ]
      refine gaugeTransform_map hρ.1 (((W.endAt k).mem_source_map q).2 (hR.trans_lt hqR)) ?_
        (hDA q hqr.le).self_of_nhds.symm
      filter_upwards [(isOpen_lt continuous_const
        (continuous_const.mul continuous_fst)).mem_nhds hqR] with q' hq'
      show (u _)⁻¹ * g _ = w q' * v q'.2
      rw [hgv q' hq', mul_assoc, inv_mul_cancel_left₀
        (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu _)]
    rw [Function.comp_apply, h2, hD' q, hAB q.1 q.2 hq1]
    exact (map_sub (headForm 3 ℍ[ℝ]) _ _).symm
  have h2 : p ∈ (W.endAt k).map.source := ((W.endAt k).mem_source_map p).2
    (lt_trans (by positivity) hr)
  have h3 : F.forms.IsSmooth fun x => F.gaugeTransform g A x - A₁ x :=
    (hA.gaugeTransform hg).1.sub hA₁.1
  rw [← (W.endAt k).isIdentification.forms.orderSize_comp m h2 (h3.isSmoothAt _),
    MetricBundle.orderSize_congr_of_eventuallyEq m h1]
  have h4 := (le_iSup _ p.2).trans (hR₁ (ε k * p.1)
    ((le_max_right _ _).trans ((le_max_right _ _).trans hr.le)))
  rw [show (ε k * (ε k * p.1), p.2) = p from
    Prod.ext (by rw [← mul_assoc, h.mul_self, one_mul]) rfl] at h4
  have h5 := (h.isConnection.gaugeTransform (mul_mem hw hv')).isConnectionPath_timeSlice
  exact ((N k).bundle.toMetricBundle.isParallel_headForm.orderSize_le
    (fun b => (norm_headForm b).le) m (h5.isSmooth.sub hB.1.1.comp_snd) p).trans h4

variable [Finite κ]

omit [J.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
/-- Sections which decay exponentially at each end decay with the time. -/
private theorem exists_orderSize_le_exp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {G : MetricBundle T V} {z : M → V} (hz : G.IsSmooth z) {m : ℕ}
    (h : ∀ k, ∃ δ > 0, ∃ (C : ℝ≥0) (R : ℝ), ∀ p : ℝ × (N k).Slice, R ≤ ε k * p.1 →
      G.orderSize m z ((W.endAt k).map p) ≤ C * ENNReal.ofReal (Real.exp (-δ * (ε k * p.1)))) :
    ∃ δ > 0, ∃ C : ℝ≥0, ∀ x,
      G.orderSize m z x ≤ C * ENNReal.ofReal (Real.exp (-δ * W.time x)) := by
  choose δ hδ C R hC using h
  obtain ⟨δ₀, hδ₀', hδ₀⟩ : ∃ δ₀, (∀ k, δ₀ ≤ δ k) ∧ 0 < δ₀ :=
    ((Filter.eventually_all.2 fun k => Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iic_mem_nhds (hδ k))).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  obtain ⟨R₀, hR₀⟩ := (finite_range R).bddAbove
  obtain ⟨C₀, hC₀⟩ := (finite_range C).bddAbove
  obtain ⟨D, hD⟩ := hz.exists_orderSize_le_of_isCompact (W.isEndSystem.isCompact_le (max R₀ 0)) m
  refine ⟨δ₀, hδ₀, max C₀ (D * (Real.exp (δ₀ * max R₀ 0)).toNNReal), fun x => ?_⟩
  rcases le_or_gt (W.time x) (max R₀ 0) with hx | hx
  · refine (hD x hx).trans (le_trans ?_ (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right _ _))
      le_rfl))
    rw [ENNReal.coe_mul, mul_assoc, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    refine le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_))
    nlinarith
  · obtain ⟨hx1, hx0⟩ := max_lt_iff.1 hx
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx0
    have h1 := W.isEndSystem.apply_map k p hp
    rw [h1] at hx1 hx0 ⊢
    refine (hC k p ((hR₀ ⟨k, rfl⟩).trans hx1.le)).trans (mul_le_mul' (ENNReal.coe_le_coe.2
      ((hC₀ ⟨k, rfl⟩).trans (le_max_left _ _))) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    have h2 : 0 < ε k * p.1 := hx0
    have h3 := hδ₀' k
    show -δ k * (ε k * p.1) ≤ -δ₀ * (ε k * p.1)
    nlinarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Smooth sections which decay exponentially with their first derivatives are of class `L²_1`. -/
private theorem exists_isJet_of_exp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {G : MetricBundle T V} {z : M → V} (hz : G.IsSmooth z) {δ : ℝ}
    (hδ : 0 < δ) {C : ℝ≥0}
    (hC : ∀ x, G.orderSize 1 z x ≤ C * ENNReal.ofReal (Real.exp (-δ * W.time x))) :
    MemLp z 2 T.volume ∧ ∃ J : G.jets, G.IsJet J.1 z := by
  have hc : Continuous fun y => Real.exp (-δ * W.time y) :=
    Real.continuous_exp.comp (continuous_const.mul W.isEndSystem.contMDiff.continuous)
  have h1 : MemLp (fun y => Real.exp (-δ * W.time y)) 2 T.volume := by
    refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
      ((W.isEndSystem.integrable_exp (mul_pos two_pos hδ)).congr (.of_forall fun y => ?_))
    simp only [sq, ← Real.exp_add]
    ring_nf
  have h2 {V' : Type _} [NormedAddCommGroup V'] {f : M → V'} (hf : StronglyMeasurable f)
      (h : ∀ y, ‖f y‖ₑ ≤ G.orderSize 1 z y) : MemLp f 2 T.volume := by
    refine (h1.const_mul (C : ℝ)).mono' hf.aestronglyMeasurable
      (.of_forall fun y => (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)
    rw [ofReal_norm, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact (h y).trans (hC y)
  have h3 := h2 hz.stronglyMeasurable fun y => le_self_add
  exact ⟨h3, MetricBundle.exists_isJet_of_memLp W.isEndSystem.isExhaustion hz h3
    (h2 (MetricBundle.isSmooth_gradient hz).stronglyMeasurable fun y => le_add_self)⟩

variable [∀ k, ConnectedSpace (N k).Slice] {x : ∀ k, (N k).CriticalClass}
  (hN : ∀ k, (N k).term.IsRegular) (hA : F.IsConnection A) (hx : A ∈ W.withLimits x)
  (h : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R)
include hN hA hx h

/-- Solutions tend to their limits with all derivatives, after a gauge transformation. -/
private theorem exists_gaugeTransform_sub_le :
    ∃ g ∈ F.gaugeGroup, ∃ (B : ∀ k, {B // (N k).term.IsCritical B}) (A₁ : M → FormSpace),
      F.IsConnection A₁ ∧ (∀ k t y, 1 < ε k * t →
        A₁ ((W.endAt k).map (t, y)) = liftForm ((B k).1 y)) ∧ ∀ m, ∃ δ > 0, ∃ C : ℝ≥0, ∀ x,
          F.forms.orderSize m (fun x => F.gaugeTransform g A x - A₁ x) x ≤
            C * ENNReal.ofReal (Real.exp (-δ * W.time x)) := by
  obtain ⟨A₀, R₀, -, hn, hxR⟩ := hx
  choose R hR using h
  choose u hu D B₀ hB₀ hD hDA using fun k => (hR k).exists_hasLimit
    (r := max (max (R k) R₀) 0 + 1) hA hn (hxR k)
    (by linarith [le_max_left (max (R k) R₀) 0, le_max_left (R k) R₀])
    (by linarith [le_max_left (max (R k) R₀) 0, le_max_right (R k) R₀])
    (by linarith [le_max_right (max (R k) R₀) 0])
  choose w hw _ hw0 using fun k => (N k).bundle.exists_temporalGauge (hD k).isConnection
  obtain ⟨f, hf⟩ := W.isEndSystem.exists_map_eq_apply
    fun k (p : ℝ × (N k).Slice) => u k ((W.endAt k).map p) * w k p
  obtain ⟨g, hg, v, R', hR', hgv⟩ := exists_gauge_eq_mul (Φ := W.toEnd) W.isEndSystem (w := f)
    (t := 0) fun x hx => by
      obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
      refine ⟨((W.endAt k).isIdentification.isSmoothAt_comp_iff hp).1
        (MetricBundle.IsSmoothAt.congr_of_eventuallyEq (QuaternionBundle.isSmoothAt_mul
          (((W.endAt k).isIdentification.isSmoothAt_comp_iff hp).2 ((hu k).1.isSmoothAt _))
            ((hw k).1.isSmoothAt p)) ?_), ?_⟩
      · filter_upwards [(W.endAt k).map.open_source.mem_nhds hp] with q hq using hf k q hq
      · refine (congrArg _ (hf k p hp)).trans ?_
        rw [norm_mul, (hu k).2]
        exact (one_mul _).trans ((hw k).2 p)
  choose B hB δ hδ C R₁ hC using fun k => exists_orderSize_sub_le (W := W) (hN k) (hD k) (hu k) hg
    hA (hDA k) (hw k) (hw0 k) (hgv k).1 (R := R') (by simpa using hR') fun p hp => by
      rw [← hf k p (((W.endAt k).mem_source_map p).2 (((le_max_left 0 0).trans hR').trans_lt hp))]
      exact (hgv k).2 p hp
  obtain ⟨A₁, hA₁, hA₁B⟩ := exists_isConnection_eq (Φ := W.toEnd) W.isEndSystem (b := B)
    fun k => (hB k).1
  exact ⟨g, hg, fun k => ⟨B k, hB k⟩, A₁, hA₁, hA₁B, fun m =>
    exists_orderSize_le_exp (W := W) ((hA.gaugeTransform hg).1.sub hA₁.1) fun k =>
      ⟨δ k, hδ k, C k m, R₁ k m, hC k m A₁ hA₁ (hA₁B k)⟩⟩

namespace QuaternionBundle.Ends

variable (W)

/-- **Solutions tend to their limits** with their first derivatives, after a gauge transformation,
if the critical connections of the slices are irreducible and non-degenerate. -/
theorem exists_isAsymptotic : ∃ g ∈ F.gaugeGroup, ∃ B : ∀ k, {B // (N k).term.IsCritical B},
    (∀ k, (⟦B k⟧ : (N k).CriticalClass) = x k) ∧
      W.IsAsymptotic (F.gaugeTransform g A) fun k => (B k).1 := by
  obtain ⟨g, hg, B, A₁, hA₁, hA₁B, h1⟩ := exists_gaugeTransform_sub_le hN hA hx h
  obtain ⟨δ₀, hδ₀, C₀, hC₀⟩ := h1 1
  set z : M → FormSpace := fun x => F.gaugeTransform g A x - A₁ x
  have hz : F.IsConnection z := ⟨(hA.gaugeTransform hg).1.sub hA₁.1, fun x i => by
    rw [PiLp.sub_apply, Quaternion.re_sub, (hA.gaugeTransform hg).2, hA₁.2, sub_zero]⟩
  obtain ⟨hz2, -⟩ := exists_isJet_of_exp hz.1 hδ₀ hC₀
  obtain ⟨-, K, hK⟩ := exists_isJet_of_exp (W := W) hz.isSmooth_imaginaryPart hδ₀ (C := C₀)
    fun x => ((isParallel_imaginaryPart (F := F)).orderSize_le
      norm_imaginaryPart_le 1 hz.1 x).trans (hC₀ x)
  have hzn (x : M) : ‖z x‖ ≤ C₀ * Real.exp (-δ₀ * W.time x) := by
    have h1 := (F.forms.enorm_le_orderSize 1 z x).trans (hC₀ x)
    rwa [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₀.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  refine ⟨g, hg, B, fun k => ?_, A₁, 1, hA₁B, ⟨K, _, 0, hK, fun x _ => ?_⟩, fun hη => ?_⟩
  · obtain ⟨D', hD'⟩ := (W.isEndSystem.isCompact_le 0).exists_bound_of_continuousOn
      hz.1.continuous_norm.continuousOn
    refine congrFun (eq_of_mem_withLimits (W := W)
      (x := fun k => ⟦B k⟧) ⟨A₁, 1, hA₁, ⟨g, hg, hz2, max D' C₀, fun x => ?_⟩,
        fun k => ⟨B k, rfl, hA₁B k⟩⟩ hx) k
    rcases le_or_gt (W.time x) 0 with h0 | h0
    · exact ((norm_norm _).symm.trans_le (hD' x h0)).trans (le_max_left _ _)
    · refine ((hzn x).trans (mul_le_of_le_one_right C₀.coe_nonneg (Real.exp_le_one_iff.2 ?_))).trans
        (le_max_right _ _)
      nlinarith
  · rw [toForm_imaginaryPart (hz.2 x), add_sub_cancel]
  · obtain ⟨c, hc⟩ := eventually_atTop.1 ((tendsto_mul_exp hδ₀ C₀).eventually_le_const hη)
    exact ⟨c, fun x hx => (hzn x).trans (hc _ hx)⟩

/-- **Solutions have bounded derivatives** of all orders after a gauge transformation. -/
theorem exists_orderSize_le :
    ∃ g ∈ F.gaugeGroup, ∀ m, ∃ K : ℝ≥0, ∀ y, F.forms.orderSize m (F.gaugeTransform g A) y ≤ K := by
  obtain ⟨g, hg, B, A₁, hA₁, hA₁B, h1⟩ := exists_gaugeTransform_sub_le hN hA hx h
  refine ⟨g, hg, fun m => ?_⟩
  obtain ⟨δ, hδ, C, hC⟩ := h1 m
  choose D hD using fun k => (B k).2.1.1.exists_orderSize_le m
  obtain ⟨D₀, hD₀⟩ := (finite_range D).bddAbove
  obtain ⟨K, hK⟩ := (hA.gaugeTransform hg).1.exists_orderSize_le_of_isCompact
    (W.isEndSystem.isCompact_le 1) m
  have h2 (k : κ) (p : ℝ × (N k).Slice) (hp : 1 < ε k * p.1) :
      F.forms.orderSize m A₁ ((W.endAt k).map p) ≤ D₀ := by
    have h3 : A₁ ∘ (W.endAt k).map =ᶠ[𝓝 p] fun q => headForm 3 ℍ[ℝ] ((B k).1 q.2) :=
      eventually_of_mem ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
        hp) fun q hq => hA₁B k q.1 q.2 hq
    rw [← (W.endAt k).isIdentification.forms.orderSize_comp m
      (((W.endAt k).mem_source_map p).2 (one_pos.trans hp)) (hA₁.1.isSmoothAt _),
      MetricBundle.orderSize_congr_of_eventuallyEq m h3]
    refine ((N k).bundle.toMetricBundle.isParallel_headForm.orderSize_le
      (fun b => (norm_headForm b).le) m (B k).2.1.1.comp_snd p).trans ?_
    exact ((N k).bundle.forms.orderSize_cylinder m (B k).2.1.1 p).trans_le
      ((hD k p.2).trans (ENNReal.coe_le_coe.2 (hD₀ ⟨k, rfl⟩)))
  refine ⟨max K (C + D₀), fun y => ?_⟩
  rcases le_or_gt (W.time y) 1 with hy | hy
  · exact (hK y hy).trans (ENNReal.coe_le_coe.2 (le_max_left _ _))
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (one_pos.trans hy)
    have h3 := MetricBundle.orderSize_add_le m ((hA.gaugeTransform hg).1.sub hA₁.1) hA₁.1
      ((W.endAt k).map p)
    simp only [sub_add_cancel] at h3
    refine h3.trans ((add_le_add ((hC _).trans (mul_le_of_le_one_right zero_le ?_))
      (h2 k p ((W.isEndSystem.apply_map k p hp).symm.trans_gt hy))).trans ?_)
    · exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le) (one_pos.trans hy).le))
    · exact_mod_cast le_max_right _ _

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
