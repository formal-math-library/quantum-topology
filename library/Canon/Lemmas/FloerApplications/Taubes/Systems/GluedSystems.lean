/-
Linear equations that are attached to an end of a punctured surface are glued.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.FrameOperators
import Canon.Lemmas.FloerApplications.Taubes.Systems.PeriodicTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.TogetherPieces

/-!
# Equations that are attached to an end are glued

A linear equation on the cylinder with further unknowns and equations is attached to an end of a
punctured surface.  Read in the frame of the ends, the new operator is glued from the operators over
the surface and over the cylinder.

## Main results

* `FarFloer.Taubes.SurfaceEnds.carried_operator_attach`: **the new operator is glued.**
* `FarFloer.Taubes.SurfaceEnds.isFar_together`: the further unknowns and equations are far from the
  neck.
-/

universe u

open Complex EmbeddedContact MeasureTheory Set
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (neckLeft_eq_one neckLeft_eq_zero neckLeft)
open scoped ComplexConjugate ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

/-- Continuous functions of compact support on the cylinder. -/
theorem memLp_onCylinder_of_continuous {f : ℝ × ℝ → ℂ} (hf : Continuous f) {R : ℝ}
    (h : ∀ s t, R ≤ |s| → f (s, t) = 0) :
    MemLp (onCylinder f) 2 circleMetric.cylinder.volume := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-R) R ×ˢ Icc (-1 : ℝ) 1) hf.continuousOn
  have h1 (p : ℝ × Circle) (hp : p ∉ Icc (-R) R ×ˢ (univ : Set Circle)) : onCylinder f p = 0 := by
    refine h _ _ ?_
    by_contra! h1
    exact hp ⟨abs_le.1 h1.le, trivial⟩
  refine (memLp_top_of_bound (aestronglyMeasurable_onCylinder hf) (max C 0) (.of_forall fun p =>
    ?_)).mono_exponent_of_measure_support_ne_top h1
      (isCompact_Icc.prod isCompact_univ).measure_lt_top.ne le_top
  by_cases hp : p ∈ Icc (-R) R ×ˢ (univ : Set Circle)
  · refine (hC _ ⟨hp.1, abs_le.1 ?_⟩).trans (le_max_left _ _)
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_one Real.two_pi_pos]
    exact (abs_arg_le_pi _).trans (by linarith [Real.pi_pos])
  · rw [h1 p hp, norm_zero]
    exact le_max_right _ _

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ}

namespace SurfaceEnds

theorem abs_sign_mul (k : v.punctures) (s : ℝ) : |σ k.1 * s| = |s| := by
  rcases Int.units_eq_one_or (σ k.1) with h | h <;> simp [h]

variable [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {l : v.Domain → ℤ} {Y : v.Domain → ℂ}
  {hY : IsSurfaceField v σ l Y} {R₀ : ℝ} (W : SurfaceEnds hY R₀) (k : v.punctures)

/-- The points far out on an end. -/
theorem lt_lateTimeOn_iff {a : ℝ} (ha : 0 ≤ a) {z : surface v} :
    a < lateTimeOn W.time (fun k => circularEnd (σ k.1) (W.mem_source k) (W.isIdentification k)) {k}
      z ↔ (z : v.Domain) ∈ (chartAt ℂ k.1).source ∧
        R₀ + 3 + a < σ k.1 * (endCoordinate v k.1 (σ k.1) z).re := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨k, rfl, p, hp, hz⟩ := W.isEndSystem.lateTimeOn_pos_iff.1 (ha.trans_lt h)
    replace hp : 3 < σ k.1 * p.1 := hp
    obtain rfl : W.map k p = z := hz
    obtain ⟨h1, n, h2⟩ := W.mem_source_chartAt k (p := p) (by linarith)
    have h3 : σ k.1 * (endCoordinate v k.1 (σ k.1) (W.map k p)).re = σ k.1 * p.1 + R₀ := by
      rw [h2]
      dsimp only
      rw [mul_add, ← mul_assoc, sign_mul_self, one_mul]
    have h4 := h.trans_eq (W.lateTimeOn_eq k h1 (by linarith))
    exact ⟨h1, lt_sub_iff_add_lt'.1 h4⟩
  · rw [W.lateTimeOn_eq k h1 (by linarith)]
    linarith

variable [CompactSpace v.Domain] {k} {r : Ioi (0 : ℝ)}

/-- Square integrable functions that vanish far out are not changed. -/
theorem glueF_inl {w : Lp ℂ 2 W.metric.volume} (h : ∀ᵐ z : surface v ∂W.metric.volume,
    (z : v.Domain) ∈ (chartAt ℂ k.1).source →
      R₀ + 3 + r / 2 ≤ σ k.1 * (endCoordinate v k.1 (σ k.1) z).re → w z = 0) :
    (W.pieces k r).glueF (w, 0) = w := by
  have hr : (0 : ℝ) < r := r.2
  have h0 : (W.pieces k r).glueF (w, 0) =
      (W.isEndSystem.neck k r.2).isSharedCutoff.symm.cutLp ℂ w +
        (W.isEndSystem.neck k r.2).swap.isSharedCutoff.symm.cutLp ℂ 0 := rfl
  rw [h0, map_zero, add_zero]
  refine Lp.ext ?_
  filter_upwards [h, (W.isEndSystem.neck k r.2).isSharedCutoff.symm.coeFn_cutLp w] with z h1 h2
  refine h2.trans ?_
  change neckLeft ((lateTimeOn _ _ {k} z - r) / r) • w z = w z
  by_cases h3 : r / 2 < lateTimeOn W.time (fun k => circularEnd (σ k.1) (W.mem_source k)
    (W.isIdentification k)) {k} z
  · obtain ⟨h4, h5⟩ := (W.lt_lateTimeOn_iff k (half_pos hr).le).1 h3
    rw [h1 h4 h5.le, smul_zero]
  · rw [neckLeft_eq_one, one_smul]
    rw [div_le_iff₀ hr]
    linarith

variable (k r) in
/-- The part of the cylinder that is joined to the surface. -/
private theorem exists_right : ∃ (j : OpenPartialHomeomorph (ℝ × Circle) (surface v))
    (χ : ℝ × Circle → ℝ) (h : circleMetric.cylinder.IsSharedCutoff W.metric j (neckSlope / r) χ
      fun z => neckLeft (-(lateTimeOn W.time (fun k => circularEnd (σ k.1) (W.mem_source k)
        (W.isIdentification k)) {k} z - r) / r)),
    (∀ g, (W.pieces k r).glueF (0, g) = h.symm.cutLp ℂ g) ∧
    (∀ J, (MetricBundle.trivial circleMetric.cylinder ℂ).jetValue ((W.pieces k r).cut J).2 =
      h.cutLp ℂ ((MetricBundle.trivial W.metric ℂ).jetValue J)) ∧
    (∀ p, j p = W.map k (p.1 + σ k.1 * (2 * r + 3), p.2)) ∧
    (∀ p ∈ j.source, -σ k.1 * p.1 < 2 * r) ∧
    ∀ z, 0 < lateTimeOn W.time (fun k => circularEnd (σ k.1) (W.mem_source k)
      (W.isIdentification k)) {k} z → z ∈ j.target := by
  refine ⟨(W.isEndSystem.neck k r.2).right, _, (W.isEndSystem.neck k r.2).swap.isSharedCutoff,
    fun g => ?_, fun J => ?_, fun p => rfl, fun p hp => ?_, fun z hz => ?_⟩
  · have h1 : (W.pieces k r).glueF (0, g) =
      (W.isEndSystem.neck k r.2).isSharedCutoff.symm.cutLp ℂ 0 +
        (W.isEndSystem.neck k r.2).swap.isSharedCutoff.symm.cutLp ℂ g := rfl
    rw [h1, map_zero, zero_add]
    rfl
  · exact (W.isEndSystem.neck k r.2).swap.isSharedCutoff.jetValue_cutJets
      (W.isEndSystem.isIdentification_neck_right k r.2 isIdentification_cylinder
        (W.isIdentification k).trivial) J
  · rw [(W.isEndSystem.neck k r.2).isNeckHalf_right.source_eq] at hp
    exact hp
  · rw [(W.isEndSystem.neck k r.2).isNeckHalf_right.target_eq]
    change -(lateTimeOn _ _ {k} z - r) < r
    linarith

/-- Functions on the cylinder with compact support are carried to the end. -/
theorem coeFn_glueF_inr {f : ℝ × ℝ → ℂ} (hf : MemLp (onCylinder f) 2 circleMetric.cylinder.volume)
    (hp : ∀ s t, f (s, t + 1) = f (s, t)) (h0 : ∀ s t, (r : ℝ) / 2 ≤ |s| → f (s, t) = 0) :
    (W.pieces k r).glueF (0, cylinderVector f) =ᵐ[W.metric.volume] fun z =>
      indicator (chartAt ℂ k.1).source (fun z => f ((endCoordinate v k.1 (σ k.1) z).re -
        σ k.1 * (R₀ + 2 * r + 3), (endCoordinate v k.1 (σ k.1) z).im)) z := by
  have hr : (0 : ℝ) < r := r.2
  obtain ⟨j, χ, h1, h2, -, h3, h4, h5⟩ := W.exists_right k r
  rw [h2, cylinderVector, dif_pos hf]
  filter_upwards [h1.symm.coeFn_cutLp (hf.toLp _),
    h1.symm.toIsIdentification.ae_comp hf.coeFn_toLp] with z h6 h7
  refine h6.trans ?_
  by_cases h8 : r / 2 < lateTimeOn W.time (fun k => circularEnd (σ k.1) (W.mem_source k)
    (W.isIdentification k)) {k} z
  · obtain ⟨h9, -⟩ := (W.lt_lateTimeOn_iff k (half_pos hr).le).1 h8
    have h10 := h5 z (by linarith)
    have h11 := h3 (j.symm z)
    have h12 := h4 _ (j.map_target h10)
    rw [j.right_inv h10] at h11
    rw [h7 h10]
    generalize j.symm z = p at h11 h12 ⊢
    have h13 : σ k.1 * (p.1 + σ k.1 * (2 * r + 3)) = σ k.1 * p.1 + (2 * r + 3) := by
      rw [mul_add, ← mul_assoc, sign_mul_self, one_mul]
    obtain ⟨-, n, h14⟩ := W.mem_source_chartAt k (p := (p.1 + σ k.1 * (2 * r + 3), p.2))
      (by linarith)
    rw [← h11] at h14
    have h15 : f ((endCoordinate v k.1 (σ k.1) z).re - σ k.1 * (R₀ + 2 * r + 3),
        (endCoordinate v k.1 (σ k.1) z).im) = onCylinder f p := by
      have h15 : Function.Periodic (fun t => f (p.1, t)) 1 := hp p.1
      rw [h14]
      refine Eq.trans ?_ (h15.sub_int_mul_eq n)
      congr 2
      · ring
      · simp
    rw [indicator_of_mem h9, h15]
    rcases le_or_gt (r / 2 : ℝ) (-(σ k.1 * p.1)) with h16 | h16
    · have h17 : onCylinder f p = 0 := h0 _ _ (by
        rw [← abs_sign_mul k]
        exact h16.trans (neg_le_abs _))
      rw [h17, smul_zero]
    · rw [neckLeft_eq_one, one_smul]
      have h17 : σ k.1 * (endCoordinate v k.1 (σ k.1) z).re = σ k.1 * p.1 + (2 * r + 3) + R₀ := by
        rw [h14]
        dsimp only
        rw [mul_add, ← mul_assoc _ _ R₀, sign_mul_self, one_mul, h13]
      rw [div_le_iff₀ hr, W.lateTimeOn_eq k h9 (by linarith), h17]
      linarith
  · have h9 (hz : (z : v.Domain) ∈ (chartAt ℂ k.1).source) :
        σ k.1 * (endCoordinate v k.1 (σ k.1) z).re ≤ R₀ + 3 + r / 2 := by
      by_contra! h9
      exact h8 ((W.lt_lateTimeOn_iff k (half_pos hr).le).2 ⟨hz, h9⟩)
    rw [neckLeft_eq_zero, zero_smul, eq_comm]
    · refine indicator_apply_eq_zero.2 fun hz => h0 _ _ ?_
      have h10 : σ k.1 * ((endCoordinate v k.1 (σ k.1) z).re - σ k.1 * (R₀ + 2 * r + 3)) =
          σ k.1 * (endCoordinate v k.1 (σ k.1) z).re - (R₀ + 2 * r + 3) := by
        rw [mul_sub, ← mul_assoc, sign_mul_self, one_mul]
      rw [← abs_sign_mul k, h10]
      exact (by linarith [h9 hz] : (r : ℝ) / 2 ≤ _).trans (neg_le_abs _)
    · rw [le_div_iff₀ hr]
      linarith

/-- Products with the part of a function on the surface. -/
theorem inner_jetValue_cut_fst (w : Lp ℂ 2 W.metric.volume)
    (J : (MetricBundle.trivial W.metric ℂ).jets) :
    ⟪w, (MetricBundle.trivial W.metric ℂ).jetValue ((W.pieces k r).cut J).1⟫ =
      ⟪(W.pieces k r).glueF (w, 0), (MetricBundle.trivial W.metric ℂ).jetValue J⟫ := by
  have h1 := (W.isEndSystem.neck k r.2).isSharedCutoff.jetValue_cutJets
    ((MetricBundle.trivial W.metric ℂ).isIdentification_ofSet _) J
  have h2 : (W.pieces k r).glueF (w, 0) =
      (W.isEndSystem.neck k r.2).isSharedCutoff.symm.cutLp ℂ w +
        (W.isEndSystem.neck k r.2).swap.isSharedCutoff.symm.cutLp ℂ 0 := rfl
  have h3 := (W.isEndSystem.neck k r.2).isSharedCutoff.inner_cutLp_left
    ((MetricBundle.trivial W.metric ℂ).jetValue J) w
  rw [h2, map_zero, add_zero, real_inner_comm ((MetricBundle.trivial W.metric ℂ).jetValue J), ← h3,
    ← real_inner_comm w]
  exact congrArg (⟪·, w⟫) h1

/-- Products with the part of a function on the cylinder. -/
theorem inner_jetValue_cut_snd (g : CylinderSquare)
    (J : (MetricBundle.trivial W.metric ℂ).jets) :
    ⟪g, (MetricBundle.trivial circleMetric.cylinder ℂ).jetValue ((W.pieces k r).cut J).2⟫ =
      ⟪(W.pieces k r).glueF (0, g), (MetricBundle.trivial W.metric ℂ).jetValue J⟫ := by
  obtain ⟨_, _, h1, h2, h3, -⟩ := W.exists_right k r
  rw [h2, h3, real_inner_comm, h1.inner_cutLp_left, real_inner_comm]

/-- The further unknowns of a system that is attached to an end. -/
private theorem squares_attach {f : ℝ × ℝ → ℂ} (hf : Continuous f)
    (hp : ∀ s t, f (s, t + 1) = f (s, t)) (h0 : ∀ s t, (r : ℝ) / 2 ≤ |s| → f (s, t) = 0) :
    W.squares (squareVector hY (indicator (chartAt ℂ k.1).source fun z =>
      conj (endTurn v k.1 (σ k.1) (l k.1) z) * f ((endCoordinate v k.1 (σ k.1) z).re -
        (σ k.1 : ℤ) * (R₀ + 2 * r + 3), (endCoordinate v k.1 (σ k.1) z).im))) =
      (W.pieces k r).glueF (0, cylinderVector f) := by
  have h1 := W.coeFn_glueF_inr (k := k) (memLp_onCylinder_of_continuous hf h0) hp h0
  set w := (W.pieces k r).glueF (0, cylinderVector f)
  have h2 := W.squares_apply (W.squares.symm w)
  rw [W.squares.apply_symm_apply] at h2
  rw [← W.squares.apply_symm_apply w]
  refine congrArg W.squares (squareVector_eq_of_ae (W.ae_metric.1 ?_))
  filter_upwards [h1, h2] with z h1 h2
  have h3 : W.squares.symm w z = conj (W.turn z) * w z := by
    rw [h2, ← mul_assoc, conj_mul', W.norm_turn]
    simp
  rw [h3, h1]
  by_cases hz : (z : v.Domain) ∈ (chartAt ℂ k.1).source
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    set ζ := endCoordinate v k.1 (σ k.1) z
    rcases le_or_gt (r / 2 : ℝ) |ζ.re - σ k.1 * (R₀ + 2 * r + 3)| with h4 | h4
    · rw [h0 _ _ h4, mul_zero, mul_zero]
    · have h5 : σ k.1 * (ζ.re - σ k.1 * (R₀ + 2 * r + 3)) = σ k.1 * ζ.re - (R₀ + 2 * r + 3) := by
        rw [mul_sub, ← mul_assoc, sign_mul_self, one_mul]
      rw [← abs_sign_mul k, h5, abs_lt] at h4
      have hr : (0 : ℝ) < r := r.2
      obtain ⟨h6, h7⟩ := W.map_endCoordinate k hz (by linarith)
      rw [W.turn_eq k z (h7 ▸ (W.map k).map_source ((W.mem_source k _).2 h6))]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]

/-- The further equations of a system that is attached to an end. -/
private theorem vector_attach {f : ℝ × ℝ → ℂ} (hf : Continuous f)
    (hp : ∀ s t, f (s, t + 1) = f (s, t)) (h0 : ∀ s t, (r : ℝ) / 2 ≤ |s| → f (s, t) = 0) :
    W.vector (squareVector hY (indicator (chartAt ℂ k.1).source fun z =>
      f ((endCoordinate v k.1 (σ k.1) z).re - (σ k.1 : ℤ) * (R₀ + 2 * r + 3),
        (endCoordinate v k.1 (σ k.1) z).im))) = (W.pieces k r).glueF (0, cylinderVector f) := by
  have h1 := W.coeFn_glueF_inr (k := k) (memLp_onCylinder_of_continuous hf h0) hp h0
  set w := (W.pieces k r).glueF (0, cylinderVector f)
  have h2 : MemLp w 2 (surfaceMetric hY).volume := by
    rw [← W.volume_eq]
    exact Lp.memLp w
  have h3 : ∀ᵐ z ∂W.metric.volume, h2.toLp w z = w z := W.ae_metric.2 h2.coeFn_toLp
  rw [squareVector_eq_of_ae (u := h2.toLp w) (W.ae_metric.1 ?_)]
  · exact Lp.ext ((W.coeFn_vector _).trans h3)
  · filter_upwards [h1, h3] with z h1 h3
    rw [h3, h1]

/-- **A system that is attached to an end**, far out, is glued from its two parts. -/
theorem carried_operator_attach {S : SurfaceSystem v} {ℓ : CylinderSystem}
    (hB : IsBoundedTerm v S.term)
    (hB' : IsBoundedTerm v (S.attach σ l k.1 (R₀ + 2 * r + 3) ℓ).term)
    (hS : ∀ z ∈ (chartAt ℂ k.1).source, z ≠ k →
      R₀ + 3 + r / 2 ≤ σ k.1 * (endCoordinate v k.1 (σ k.1) z).re →
        (∀ i, S.border.unknown i z = 0) ∧ ∀ i, S.border.equation i z = 0)
    (hℓ : ∀ f ∈ range ℓ.border.unknown ∪ range ℓ.border.equation, Continuous f ∧
      (∀ s t, f (s, t + 1) = f (s, t)) ∧ ∀ s t, (r : ℝ) / 2 ≤ |s| → f (s, t) = 0) :
    carried W.jets W.squares ((S.attach σ l k.1 (R₀ + 2 * r + 3) ℓ).operator hY hB') =
      (W.pieces k r).glued (W.read (termOperator hY hB'))
        (together (carried W.jets W.squares (S.operator hY hB)) ℓ.operator) := by
  have h1 (f : v.Domain → ℂ) (hf : ∀ z ∈ (chartAt ℂ k.1).source, z ≠ k →
      R₀ + 3 + r / 2 ≤ σ k.1 * (endCoordinate v k.1 (σ k.1) z).re → f z = 0) :
      (W.pieces k r).glueF (W.squares (squareVector hY f), 0) = W.squares (squareVector hY f) ∧
        (W.pieces k r).glueF (W.vector (squareVector hY f), 0) = W.vector (squareVector hY f) := by
    have h1 := W.ae_metric.2 (ae_squareVector_eq_zero (hY := hY) f)
    constructor <;> refine W.glueF_inl ?_
    · filter_upwards [h1, W.squares_apply (squareVector hY f)] with z h1 h2 hz h3
      rw [h2, h1 (hf z hz (fun h => z.2 (h ▸ k.2)) h3), mul_zero]
    · filter_upwards [h1, W.coeFn_vector (squareVector hY f)] with z h1 h2 hz h3
      rw [h2, h1 (hf z hz (fun h => z.2 (h ▸ k.2)) h3)]
  rw [W.carried_operator, W.carried_operator]
  refine borderedBy_eq_glued W.inner_jetValue_cut_fst W.inner_jetValue_cut_snd (fun i => ?_)
    (fun i => ?_) (fun i => ?_) fun i => ?_
  · exact (congrArg (fun f => W.squares (squareVector hY f)) (Fin.append_left _ _ i)).trans
      (h1 _ fun z hz hzp h => (hS z hz hzp h).1 i).1.symm
  · obtain ⟨h2, h3, h4⟩ := hℓ _ (.inl ⟨i, rfl⟩)
    exact (congrArg (fun f => W.squares (squareVector hY f)) (Fin.append_right _ _ i)).trans
      (W.squares_attach h2 h3 h4)
  · exact (congrArg (fun f => W.vector (squareVector hY f)) (Fin.append_left _ _ i)).trans
      (h1 _ fun z hz hzp h => (hS z hz hzp h).2 i).2.symm
  · obtain ⟨h2, h3, h4⟩ := hℓ _ (.inr ⟨i, rfl⟩)
    exact (congrArg (fun f => W.vector (squareVector hY f)) (Fin.append_right _ _ i)).trans
      (W.vector_attach h2 h3 h4)

/-- The further unknowns and equations of the two systems are far from the neck. -/
theorem isFar_together {S : SurfaceSystem v} {ℓ : CylinderSystem}
    (hB : IsBoundedTerm v S.term)
    (hS : ∀ z ∈ (chartAt ℂ k.1).source, z ≠ k →
      R₀ + 3 + r / 2 ≤ σ k.1 * (endCoordinate v k.1 (σ k.1) z).re →
        (∀ i, S.border.unknown i z = 0) ∧ ∀ i, S.border.equation i z = 0)
    (hℓ : ∀ f ∈ range ℓ.border.unknown ∪ range ℓ.border.equation, Continuous f ∧
      (∀ s t, f (s, t + 1) = f (s, t)) ∧ ∀ s t, (r : ℝ) / 2 ≤ |s| → f (s, t) = 0) :
    (W.pieces k r).IsFar (together (carried W.jets W.squares (S.operator hY hB)) ℓ.operator) 0 := by
  have h1 : LivesIn {z | lateTimeOn W.time (fun k => circularEnd (σ k.1) (W.mem_source k)
      (W.isIdentification k)) {k} z < r / 2} (carried W.jets W.squares (S.operator hY hB)) := by
    have h1 (z : surface v) (h : r / 2 ≤ lateTimeOn W.time (fun k => circularEnd (σ k.1)
        (W.mem_source k) (W.isIdentification k)) {k} z) : (∀ i, S.border.unknown i z = 0) ∧
          ∀ i, S.border.equation i z = 0 := by
      obtain ⟨h1, h2⟩ := (W.lt_lateTimeOn_iff k le_rfl).1 ((half_pos r.2).trans_le h)
      rw [W.lateTimeOn_eq k h1 (by linarith)] at h
      exact hS z h1 (fun h => z.2 (h ▸ k.2)) (by linarith)
    rw [W.carried_operator]
    refine livesIn_borderedBy (fun i => ?_) fun i => ?_
    · filter_upwards [W.squares_apply (squareVector hY (S.border.unknown i)),
        W.ae_metric.2 (ae_squareVector_eq_zero (S.border.unknown i))] with z h2 h3 hz
      rw [h2, h3 ((h1 z (not_lt.1 hz)).1 i), mul_zero]
    · filter_upwards [W.coeFn_vector (squareVector hY (S.border.equation i)),
        W.ae_metric.2 (ae_squareVector_eq_zero (S.border.equation i))] with z h2 h3 hz
      rw [h2, h3 ((h1 z (not_lt.1 hz)).2 i)]
  have h2 : LivesIn {p : ℝ × Circle | -((σ k.1 : ℤ) : ℝ) * p.1 < (r : ℝ) / 2} ℓ.operator := by
    have h2 {f : ℝ × ℝ → ℂ} (hf : f ∈ range ℓ.border.unknown ∪ range ℓ.border.equation) :
        ∀ᵐ p ∂circleMetric.cylinder.volume, p ∉ {p : ℝ × Circle | -((σ k.1 : ℤ) : ℝ) * p.1 <
          (r : ℝ) / 2} → cylinderVector f p = 0 := by
      obtain ⟨h2, h3, h4⟩ := hℓ f hf
      have h5 := memLp_onCylinder_of_continuous h2 h4
      rw [cylinderVector, dif_pos h5]
      filter_upwards [h5.coeFn_toLp] with p h6 h7
      rw [h6]
      refine h4 _ _ ((not_lt.1 h7).trans ?_)
      rw [← abs_sign_mul k, neg_mul]
      exact neg_le_abs _
    exact livesIn_borderedBy (fun i => h2 (.inl ⟨i, rfl⟩)) fun i => h2 (.inr ⟨i, rfl⟩)
  exact (W.isEndSystem.neck k r.2).isFar_together _ _ h1 h2 (fun _ h => h) fun _ h => h

end SurfaceEnds

end FarFloer.Taubes
