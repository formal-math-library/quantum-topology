/-
Discs between the short chords of a point near a knot.
-/
import Canon.Lemmas.KnotContact.StandardStructure
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.GradientBound
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotChords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Slices
import Canon.Lemmas.FurtherProofs.KnotContact.Point.HalfTurn

/-!
# Discs near a knot

A point near a knot has a short chord to its foot on the knot and one back.  For the standard
structure the discs with these two positive ends stay near the foot.  Their energy is the sum of the
two lengths, so in every short piece there is a half circle whose ends are near each other.  One end
is the point, and the edge on the knot does not move far between two such half circles, as its
gradient is bounded.  By the maximum principle the disc is where its boundary is.

## Main results

* `KnotContact.LinkDisc.norm_fst_sub_le`: discs stay in a ball that contains their boundary.
* `KnotContact.exists_nhds_mapsTo`: the discs stay near the foot.
-/

open Bornology Filter Metric MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

namespace Compactness

/-- A path whose velocity has a small contact part moves in space by little more than its action. -/
theorem norm_fst_sub_le {γ v : ℝ → Phase} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t)
    (h0 : MapsTo γ (Icc a b) punctured) {M : ℝ} (hM : ∀ t ∈ Icc a b, ‖(γ t).1 - (γ a).1‖ ≤ M) :
    ‖(γ b).1 - (γ a).1‖ ≤ |∫ t in a..b, ⟪‖(γ t).2‖⁻¹ • (γ t).2, (v t).1⟫| +
      (1 + 2 * M) * (∫ t in a..b, ‖contactPart (γ t) (v t)‖) *
        (1 + ∫ t in a..b, ‖contactPart (γ t) (v t)‖) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a (left_mem_Icc.2 hab))
  set I := ∫ t in a..b, ‖contactPart (γ t) (v t)‖
  -- the path moved to the origin
  let γ' (t : ℝ) : Phase := γ t - ((γ a).1, 0)
  have h2 (t : ℝ) : (γ' t).2 = (γ t).2 := sub_zero _
  have hcp (t : ℝ) : contactPart (γ' t) (v t) = contactPart (γ t) (v t) := by
    simp only [contactPart, h2]
  have hγ' : ContinuousOn γ' (Icc a b) := hγ.sub continuousOn_const
  have hd' (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt γ' (v t) t := (hd t ht).sub_const _
  have h0' : MapsTo γ' (Icc a b) punctured := fun t ht => by
    rw [punctured, mem_ofPred_eq, h2]
    exact h0 ht
  have hA : ∀ t ∈ Icc a b, ‖orientedLine (γ' t) - orientedLine (γ' a)‖ ≤ (1 + 2 * M) * I := by
    intro t ht
    have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    refine (norm_orientedLine_sub_le ht.1 (hγ'.mono hs) (hv.mono hs)
      (fun s hs => hd' s ⟨hs.1, hs.2.trans_le ht.2⟩) (h0'.mono_left hs)
      fun s h => hM s (hs h)).trans ?_
    simp only [hcp]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun _ => norm_nonneg _) ?_) (by positivity)
    exact (continuousOn_contactPart hγ hv h0).norm.intervalIntegrable_of_Icc hab
  have h3 := abs_action_sub_le hab hγ' hv hd' h0' (orientedLine (γ' a)) hA
  have h4 : (γ' a).1 = 0 := sub_self _
  have h5 : (orientedLine (γ' a)).1 = 0 := by simp [orientedLine, h4]
  simp only [hcp, h2, h4, h5, sub_zero, inner_zero_left] at h3
  set e := ‖(γ b).2‖⁻¹ • (γ b).2 with he
  have he1 : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (h0 (right_mem_Icc.2 hab))
  have h6 : (γ b).1 - (γ a).1 = (orientedLine (γ' b) - orientedLine (γ' a)).1 +
      ⟪(γ' b).1, e⟫ • e := by
    rw [Prod.fst_sub, h5, sub_zero, orientedLine, h2, ← he, sub_add_cancel]
    rfl
  have h7 := (norm_fst_le _).trans (hA b (right_mem_Icc.2 hab))
  have h8 := norm_add_le (orientedLine (γ' b) - orientedLine (γ' a)).1 (⟪(γ' b).1, e⟫ • e)
  rw [← h6, norm_smul, he1, mul_one, Real.norm_eq_abs] at h8
  have h9 := abs_sub_abs_le_abs_sub ⟪(γ' b).1, e⟫
    (∫ t in a..b, ⟪‖(γ t).2‖⁻¹ • (γ t).2, (v t).1⟫)
  rw [abs_sub_comm] at h9
  linarith

variable {L : Set Phase} {R : ℝ} {T : Target} {u : ℂ → Phase} {J : Phase → Phase →L[ℝ] Phase}

/-- The ends of a half circle of small energy are not much farther from each other than its
action. -/
theorem IsBoundedCurve.norm_fst_sub_le {x t t' a c η : ℝ} (hu : IsBoundedCurve T L R upperHalf
      {z | Real.exp t < ‖z - x‖ ∧ ‖z - x‖ < Real.exp t'} u) (ha : t < a) (ha' : a < t')
    (hJ : IsCylindrical J) (hT : T ∈ cylindricalTargets J) (hc : IsContactBound J R c) (hc0 : 0 < c)
    (hη : 0 < η) (hE : ∫ φ in (0 : ℝ)..Real.pi, T.density endStrip (fun w => u (x + Complex.exp w))
      (a + φ * Complex.I) ≤ c * (η ^ 2 / Real.pi)) :
    ‖(u (x - Real.exp a : ℝ)).1 - (u (x + Real.exp a : ℝ)).1‖ ≤
      |T.halfAction u x (Real.exp a)| + (1 + 4 * R) * η * (1 + η) := by
  have hπ := Real.pi_pos
  have hU := hu.comp_exp ((isFamily_cylindricalTargets hJ).apply_apply T hT)
  have hm {φ : ℝ} (hφ : φ ∈ Icc 0 Real.pi) := slice_mem ha ha' hφ
  set γ : ℝ → Phase := fun φ => u (x + Complex.exp (a + φ * Complex.I))
  set v : ℝ → Phase := fun φ =>
    fderivWithin ℝ (fun w => u (x + Complex.exp w)) endStrip (a + φ * Complex.I) Complex.I
  have hγ : ContinuousOn γ (Icc 0 Real.pi) := (hU.contDiffOn_slice ha ha').continuousOn
  have hv : ContinuousOn v (Icc 0 Real.pi) := hU.continuousOn_velocity ha ha'
  have h0 : MapsTo γ (Icc 0 Real.pi) punctured := fun φ hφ => hU.mapsTo (hm hφ)
  have hR (φ : ℝ) (hφ : φ ∈ Icc 0 Real.pi) : ‖(γ φ).1‖ ≤ R := hU.norm_le _ (hm hφ)
  have h1 := Compactness.norm_fst_sub_le hπ.le hγ hv (fun φ hφ => hU.hasDerivAt_slice ha ha' hφ) h0
    (M := 2 * R) fun φ hφ => by
      linarith [norm_sub_le (γ φ).1 (γ 0).1, hR φ hφ, hR 0 (left_mem_Icc.2 hπ.le)]
  -- the contact part
  have hcp := (continuousOn_contactPart hγ hv h0).norm
  have hcp2 : IntervalIntegrable (fun φ => ‖contactPart (γ φ) (v φ)‖ ^ 2) volume 0 Real.pi :=
    (hcp.pow 2).intervalIntegrable_of_Icc hπ.le
  have h2 : ∫ φ in (0 : ℝ)..Real.pi, ‖contactPart (γ φ) (v φ)‖ ≤ η := by
    have h3 := le_of_mul_le_mul_left
      ((hu.integral_contactPart_le ha ha' hJ hT hc).trans hE) hc0
    have h4 : ∫ φ in (0 : ℝ)..Real.pi, 2 * (η / Real.pi) * ‖contactPart (γ φ) (v φ)‖ ≤
        ∫ φ in (0 : ℝ)..Real.pi, ((η / Real.pi) ^ 2 + ‖contactPart (γ φ) (v φ)‖ ^ 2) :=
      intervalIntegral.integral_mono_on (μ := volume) hπ.le
        ((hcp.const_mul _).intervalIntegrable_of_Icc hπ.le)
        (intervalIntegrable_const.add hcp2) fun φ _ => two_mul_le_add_sq _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      hcp2, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h4
    have h5 : 2 * (η / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, ‖contactPart (γ φ) (v φ)‖ ≤
        2 * (η / Real.pi) * η := by
      refine (h4.trans (add_le_add_right h3 _)).trans_eq ?_
      field_simp
      ring
    exact le_of_mul_le_mul_left h5 (by positivity)
  have h3 : 0 ≤ ∫ φ in (0 : ℝ)..Real.pi, ‖contactPart (γ φ) (v φ)‖ :=
    intervalIntegral.integral_nonneg hπ.le fun _ _ => norm_nonneg _
  have h4 : T.halfAction u x (Real.exp a) =
      ∫ φ in (0 : ℝ)..Real.pi, ⟪‖(γ φ).2‖⁻¹ • (γ φ).2, (v φ).1⟫ := by
    rw [hu.halfAction_eq ha ha']
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [uIcc_of_le hπ.le] at hφ
    beta_reduce
    rw [Target.form, hT.2 (h0 hφ), real_inner_smul_left]
  have h5 : γ 0 = u (x + Real.exp a : ℝ) := by simp [γ]
  have h6 : γ Real.pi = u (x - Real.exp a : ℝ) := by
    simp [γ, Complex.exp_add, sub_eq_add_neg]
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (left_mem_Icc.2 hπ.le))
  rw [← h5, ← h6, h4]
  refine h1.trans (add_le_add_right ?_ _)
  rw [← mul_assoc]
  norm_num1
  gcongr

/-- Along an edge where the gradient is bounded a curve does not move far. -/
theorem norm_fst_sub_le_of_gradientSize {D : Set ℂ} (hu : ContDiffOn ℝ ∞ u (D ∩ upperHalf))
    (hD : IsOpen D) {a b C : ℝ} (hab : a ≤ b) (hI : ∀ s ∈ Icc a b, (s : ℂ) ∈ D)
    (hC : ∀ s ∈ Icc a b, gradientSize upperHalf u s ≤ C) :
    ‖(u b).1 - (u a).1‖ ≤ C * (b - a) := by
  have hre (s : ℝ) : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
  refine norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s : ℝ => (u s).1)
    (f' := fun s => (fderivWithin ℝ u upperHalf s 1).1) (fun s hs => ?_) (fun s hs => ?_) b
    (right_mem_Icc.2 hab)
  · have h1 : HasFDerivWithinAt u (fderivWithin ℝ u upperHalf s) upperHalf s := by
      have h := hu.differentiableOn (by simp) s ⟨hI s hs, hre s⟩
      rw [inter_comm, differentiableWithinAt_inter (hD.mem_nhds (hI s hs))] at h
      exact h.hasFDerivWithinAt
    have h2 := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => (s : ℂ)) s h1
      (Complex.ofRealCLM.hasDerivAt.hasDerivWithinAt (s := Icc a b)) fun s _ => hre s
    exact (hasFDerivAt_fst.comp_hasDerivWithinAt s h2).congr_deriv (by simp)
  · have h1 := ContinuousLinearMap.le_opNorm ((ContinuousLinearMap.fst ℝ Space Space).comp
      (fderivWithin ℝ u upperHalf s)) 1
    rw [norm_one, mul_one] at h1
    exact (h1.trans (le_add_of_nonneg_right (by positivity))).trans (hC s (Ico_subset_Icc_self hs))

section OnePoint

variable {𝒯 : Set Target} {x₀ δ : ℝ} (hu : IsBoundedCurve T L R upperHalf {(x₀ : ℂ)}ᶜ u)
  (h : IsFamily 𝒯) (hL : IsLagrangianCone L) (hT : T ∈ 𝒯)
  (hA : ∀ r > 0, |T.halfAction u x₀ r| ≤ δ)
include hu

private theorem IsBoundedCurve.annulus (t t' : ℝ) : IsBoundedCurve T L R upperHalf
    {z | Real.exp t < ‖z - x₀‖ ∧ ‖z - x₀‖ < Real.exp t'} u :=
  hu.mono (isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm)
    fun z hz (h : z = x₀) => by
      have h1 := hz.1
      rw [h, sub_self, norm_zero] at h1
      exact h1.not_gt (Real.exp_pos t)

include h hL hT hA

/-- In every short piece there is a half circle of small energy. -/
private theorem IsBoundedCurve.exists_density_le (a : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ b ∈ Ioo a (a + κ), (∫ φ in (0 : ℝ)..Real.pi,
      T.density endStrip (fun w => u (x₀ + Complex.exp w)) (b + φ * Complex.I)) ≤ 2 * δ / κ := by
  have hd (y : ℝ) := h.hasDerivAt_halfAction hL hT (hu.annulus (y - 1) (y + 1)) (a := y)
    ⟨sub_one_lt _, lt_add_one _⟩
  obtain ⟨b, hb, hE⟩ := exists_hasDerivAt_eq_slope _ _ (lt_add_of_pos_right a hκ)
    (fun y _ => (hd y).continuousAt.continuousWithinAt) fun y _ => hd y
  refine ⟨b, hb, hE.trans_le ?_⟩
  rw [add_sub_cancel_left]
  gcongr
  linarith [(abs_le.1 (hA _ (Real.exp_pos (a + κ)))).2, (abs_le.1 (hA _ (Real.exp_pos a))).1]

/-- The gradient on the edge before the point, if gradients are bounded for curves with boundary on
the part `L'` of the Lagrangian. -/
private theorem IsBoundedCurve.gradientSize_le {L' : Set Phase} {C : ℝ}
    (hL' : ∀ s : ℝ, s < x₀ → u s ∈ L')
    (hC : ∀ (z : ℂ) (r : ℝ), z ∈ upperHalf → 0 < r → IsBoundedCurve T L' R upperHalf (ball z r) u →
      T.energy upperHalf (ball z r) u ≤ ENNReal.ofReal (2 * δ) → gradientSize upperHalf u z ≤ C / r)
    {s : ℝ} (hs : s < x₀) : gradientSize upperHalf u s ≤ C / ((x₀ - s) / 2) := by
  have h0 := sub_pos.2 hs
  have hb {z : ℂ} (hz : z ∈ ball (s : ℂ) ((x₀ - s) / 2)) :
      (x₀ - s) / 2 < ‖z - x₀‖ ∧ ‖z - x₀‖ < 2 * (x₀ - s) := by
    have h1 := mem_ball_iff_norm.1 hz
    have h2 : ‖(s : ℂ) - x₀‖ = x₀ - s := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos h0]
    have h3 := norm_sub_le_norm_sub_add_norm_sub (s : ℂ) z x₀
    have h4 := norm_sub_le_norm_sub_add_norm_sub z s x₀
    rw [norm_sub_rev (s : ℂ) z] at h3
    constructor <;> linarith
  refine hC s ((x₀ - s) / 2) (by simp [upperHalf]) (half_pos h0)
    { hu.mono isOpen_ball fun z hz (h : z = x₀) => by
        have h1 := (hb hz).1
        rw [h, sub_self, norm_zero] at h1
        linarith with
      boundary := fun z hz => by
        have hz0 : z = (z.re : ℂ) := Complex.ext rfl (frontier_upperHalf.subset hz.2)
        have h1 := (Complex.abs_re_le_norm (z - s)).trans_lt (mem_ball_iff_norm.1 hz.1)
        rw [Complex.sub_re, Complex.ofReal_re] at h1
        rw [hz0]
        exact hL' _ (by linarith [le_abs_self (z.re - s)]) }
    ((lintegral_mono_set (inter_subset_inter_left _ fun z hz => ?_)).trans
      ((h.energy_eq hL hT hu.toIsCurve (κ := Unit) (x := x₀) (r := 2 * (x₀ - s)) (p := fun _ => x₀)
        (s := fun _ => (x₀ - s) / 2) (by positivity) (fun _ => by positivity)
        (fun _ => by simp; linarith) (fun _ _ h => absurd (Subsingleton.elim _ _) h)
        fun z hz hz' => hz.1.2 (mem_iUnion.2 ⟨(), by
          rw [hz']; exact mem_ball_self (half_pos h0)⟩)).2.trans_le (ENNReal.ofReal_le_ofReal ?_)))
  · exact ⟨mem_ball_iff_norm.2 (hb hz).2, fun h => (mem_iUnion.1 h).elim fun _ h =>
      (hb hz).1.not_ge (mem_closedBall_iff_norm.1 h)⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    linarith [(abs_le.1 (hA (2 * (x₀ - s)) (by positivity))).2,
      (abs_le.1 (hA ((x₀ - s) / 2) (by positivity))).1]

end OnePoint

end Compactness

open Compactness
open StructureModels (standard standard_apply isCylindrical_standard)

variable {K : SpaceKnot} {p : Space}

namespace LinkDisc

/-- **Discs stay in a ball** that contains their boundary, for the standard structure. -/
theorem norm_fst_sub_le (D : LinkDisc K p standard) (q : Space) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s : ℝ, (∀ i, s ≠ D.puncture i) → ‖(D.toFun s).1 - q‖ ≤ r)
    (htop : ‖D.top.start.1 - q‖ ≤ r ∧ ‖D.top.finish.1 - q‖ ≤ r)
    (hend : ∀ i, ‖(D.chord i).start.1 - q‖ ≤ r ∧ ‖(D.chord i).finish.1 - q‖ ≤ r) {z : ℂ}
    (hz : z ∈ puncturedHalf D.puncture) : ‖(D.toFun z).1 - q‖ ≤ r := by
  let L : Set Phase := {x | ‖x.1‖ ≤ r}
  let f (c : LinkChord K p) (hc : ‖c.start.1 - q‖ ≤ r ∧ ‖c.finish.1 - q‖ ≤ r) : Chord L :=
    ⟨(c.start.1 - q, c.start.2), c.length, c.length_pos, c.norm_start, hc.1, by
      have h1 : c.start.1 - q + c.length • c.start.2 = c.finish.1 - q := by
        rw [LinkChord.finish, reebFlow]
        module
      exact (congrArg norm h1).trans_le hc.2⟩
  have hf (c hc b w) : stripCylinder (f c hc, b) w = c.cylinder b w - (q, 0) := by
    refine Prod.ext ?_ (sub_zero _).symm
    simp only [stripCylinder, LinkChord.cylinder, flowCylinder, f, Prod.fst_sub]
    module
  have hasym {x σ : ℝ} {c : LinkChord K p} (hc) {b : Bool}
      (h : IsAsymptoticToCylinder D.toFun x σ (c.cylinder b)) :
      IsAsymptoticToCylinder (fun z => D.toFun z - (q, 0)) x σ (stripCylinder (f c hc, b)) := by
    obtain ⟨a, ha, h⟩ := h
    refine ⟨a, ha, ?_⟩
    simpa only [hf, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_sub_sub_cancel_right] using h
  have hu : IsDisc L standard D.puncture (fun z => D.toFun z - (q, 0))
      (stripCylinder (f D.top htop, false))
      fun i => stripCylinder (f (D.chord i) (hend i), D.isPositive i) :=
    { strictMono := D.puncture_strictMono
      contDiffOn := D.contDiffOn.sub contDiffOn_const
      fibre_ne_zero := fun z hz => by
        rw [Prod.snd_sub, sub_zero]
        exact D.fibre_ne_zero z hz
      holomorphic := fun z hz => by
        have h1 := D.holomorphic z hz
        simp only [standard_apply, fderivWithin_sub_const, Prod.snd_sub, sub_zero] at h1 ⊢
        exact h1
      boundary := h
      asymptotic_top := hasym htop D.asymptotic_top
      asymptotic := fun i => hasym (hend i) (D.asymptotic i) }
  refine (hasCylinderEnds_of_isDisc (T := ⟨standard, fun x => ‖x.2‖⁻¹⟩)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ hx => hx) hr (fun x _ _ v => standard_apply x v) hu
    (e' := Function.extend D.puncture (fun i => (f (D.chord i) (hend i), D.isPositive i))
      fun _ => (f D.top htop, false))
    (D.puncture_strictMono.injective.extend_apply _ _)).norm_le z ⟨fun a ha => ?_, hz.1⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  exact hz.2 i

/-- At the beginning and at the end of the boundary a disc tends to the ends of its chord at
infinity. -/
private theorem tendsto_fst_top {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J) :
    Tendsto (fun x : ℝ => (D.toFun (-Real.exp x : ℝ)).1) atTop (𝓝 D.top.finish.1) ∧
      Tendsto (fun x : ℝ => (D.toFun (Real.exp x : ℝ)).1) atTop (𝓝 D.top.start.1) := by
  obtain ⟨a, -, h⟩ := D.asymptotic_top
  have key {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
      Tendsto (fun x : ℝ => (D.toFun (Complex.exp (x + θ * Complex.I))).1) atTop
        (𝓝 (D.top.start.1 + (θ / Real.pi * D.top.length) • D.top.start.2)) := by
    have h1 : Tendsto (fun x : ℝ => (x + θ * Complex.I : ℂ)) atTop (stripEnd 1) :=
      tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_id.congr fun x => by simp),
        tendsto_principal.2 (.of_forall fun x => by simpa [endStrip] using hθ)⟩
    refine tendsto_sub_nhds_zero_iff.1 ((h.tendsto.1.comp h1).fst_nhds.congr fun x => ?_)
    simp [LinkChord.cylinder, flowCylinder]
  have hπ := Real.pi_pos
  constructor
  · have h1 := key (right_mem_Icc.2 hπ.le)
    rw [div_self hπ.ne', one_mul] at h1
    refine h1.congr fun x => ?_
    rw [Complex.exp_add, Complex.exp_pi_mul_I]
    simp
  · have h1 := key (left_mem_Icc.2 hπ.le)
    rw [zero_div, zero_mul, zero_smul, add_zero] at h1
    refine h1.congr fun x => ?_
    simp

/-- If the chord at infinity goes to the knot from the point, then the boundary begins on the knot
and ends at the point. -/
theorem boundary_of_isToKnot {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J)
    (hp : ∀ s, K 0 s ≠ p) (hD : D.top.IsToKnot) :
    (∀ t : ℝ, (∀ i, t < D.puncture i) → D.toFun t ∈ conormalCone K) ∧
      ∀ t : ℝ, (∀ i, D.puncture i < t) → (D.toFun t).1 = p := by
  have hK : IsClosed (range (K 0)) := ((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).isClosed
  have key {S : Set ℝ} (hS : S.OrdConnected) (hx : ∀ t ∈ S, ∀ i, t ≠ D.puncture i) {g : ℝ → ℝ}
      (hg : ∀ᶠ x in atTop, g x ∈ S) {y : Space}
      (hy : Tendsto (fun x => (D.toFun (g x)).1) atTop (𝓝 y)) :
      (y ∈ range (K 0) ∧ ∀ t ∈ S, (D.toFun t).1 ∈ range (K 0)) ∨
        y = p ∧ ∀ t ∈ S, (D.toFun t).1 = p := by
    have hc : ContinuousOn (fun t : ℝ => (D.toFun t).1) S :=
      continuous_fst.comp_continuousOn (D.contDiffOn.continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun t ht => ⟨by simp, fun i h =>
          hx t ht i (Complex.ofReal_injective h)⟩)
    have h := isPreconnected_iff_subset_of_disjoint_closed.1 (hS.isPreconnected.image _ hc)
      (range (K 0)) {p} hK isClosed_singleton (by
        rintro _ ⟨t, ht, rfl⟩
        exact (D.boundary t (hx t ht)).imp (fun h => h.2.imp fun s hs => hs.1) And.left) (by
        refine eq_empty_of_forall_notMem ?_
        rintro _ ⟨-, ⟨s, rfl⟩, h⟩
        exact hp s h)
    exact h.imp (fun h => ⟨hK.mem_of_tendsto hy (hg.mono fun x hx => h (mem_image_of_mem _ hx)),
      fun t ht => h (mem_image_of_mem _ ht)⟩) fun h => ⟨isClosed_singleton.mem_of_tendsto hy
        (hg.mono fun x hx => h (mem_image_of_mem _ hx)), fun t ht => h (mem_image_of_mem _ ht)⟩
  obtain ⟨⟨h1, -⟩, s, h2, -⟩ := hD
  constructor
  · intro t ht
    have h3 := (key (S := {t | ∀ i, t < D.puncture i}) ⟨fun a _ b hb c hc i =>
      hc.2.trans_lt (hb i)⟩ (fun t ht i => (ht i).ne) (eventually_all.2 fun i => by
        filter_upwards [(tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop).eventually_lt_atBot
          (D.puncture i)] with x hx using hx) D.tendsto_fst_top.1).resolve_right fun h =>
            hp s (h2.trans h.1)
    refine (D.boundary t fun i => (ht i).ne).resolve_right fun h => ?_
    obtain ⟨s, hs⟩ := h3.2 t ht
    exact hp s (hs.trans h.1)
  · refine ((key (S := {t | ∀ i, D.puncture i < t}) ⟨fun a ha b _ c hc i =>
      (ha i).trans_le hc.1⟩ (fun t ht i => (ht i).ne') (eventually_all.2 fun i =>
        Real.tendsto_exp_atTop.eventually_gt_atTop _) D.tendsto_fst_top.2).resolve_left ?_).2
    rintro ⟨⟨s, hs⟩, -⟩
    exact hp s (hs.trans h1)

/-- The half circles about the second top of a disc have small action when its two chords are
short. -/
theorem HasTwoTops.abs_halfAction_le {D : LinkDisc K p standard} {c c' : LinkChord K p}
    (h : D.HasTwoTops c c') (hp : ∀ s, K 0 s ≠ p) {T : Target}
    (hT : T ∈ cylindricalTargets standard) {R δ : ℝ}
    (hR : ∀ x ∈ conormalCone K ∪ fibreCone p, ‖x.1‖ ≤ R) (hR0 : 0 ≤ R) (hc : c.length ≤ δ)
    (hc' : c'.length ≤ δ) (i : Fin D.arity) :
    IsBoundedCurve T (conormalCone K ∪ fibreCone p) R upperHalf {(D.puncture i : ℂ)}ᶜ D.toFun ∧
      ∀ r > 0, |T.halfAction D.toFun (D.puncture i) r| ≤ δ := by
  obtain ⟨rfl, ha, h⟩ := h
  have hi (j : Fin D.arity) : j = i := Fin.ext (by omega)
  have hL := isLagrangianCone_union hp
  have hF := isFamily_cylindricalTargets isCylindrical_standard
  let e (j : Fin D.arity) : Chord (conormalCone K ∪ fibreCone p) × Bool :=
    (.ofLinkChord (D.chord j), D.isPositive j)
  have hu := hasCylinderEnds_of_isDisc hT hR hR0 (fun x _ _ v => standard_apply x v)
    (c := (.ofLinkChord D.top, false)) (e := e) D.isDisc
    (e' := Function.extend D.puncture e fun _ => (.ofLinkChord D.top, false))
    (D.puncture_strictMono.injective.extend_apply _ _)
  have hZ : Finset.univ.image D.puncture = {D.puncture i} := by
    rw [Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ i, fun j _ => hi j⟩,
      Finset.image_singleton]
  rw [hZ] at hu
  have hu' : IsBoundedCurve T (conormalCone K ∪ fibreCone p) R upperHalf {(D.puncture i : ℂ)}ᶜ
      D.toFun := by
    convert hu.toIsBoundedCurve using 1
    ext z
    simp
  refine ⟨hu', fun r hr => abs_le.2 ⟨?_, ?_⟩⟩
  · have h1 := hu.ends_action (D.puncture i) (Finset.mem_singleton_self _)
    rw [D.puncture_strictMono.injective.extend_apply] at h1
    have h2 : (chordCylinders (conormalCone K ∪ fibreCone p)).action (e i) = -c'.length := by
      simp [chordCylinders, e, h i, Chord.ofLinkChord]
    rw [h2] at h1
    refine (neg_le_neg hc').trans (le_of_tendsto h1 ?_)
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact hF.halfAction_le hL hT hu'.toIsCurve hs.1 (fun z _ hz _ => by
      rintro rfl
      simp [hs.1.not_ge] at hz) hs.2.le
  · have h1 : Tendsto (T.halfAction D.toFun 0) atTop (𝓝 D.top.length) := hu.top_action
    refine (ge_of_tendsto h1 ?_).trans hc
    filter_upwards [eventually_gt_atTop (|D.puncture i| + r)] with ρ hρ
    have h2 := (hF.energy_eq hL hT hu'.toIsCurve (κ := Unit) (x := 0) (r := ρ)
      (p := fun _ => D.puncture i) (s := fun _ => r)
      ((by positivity : 0 ≤ |D.puncture i| + r).trans_lt hρ) (fun _ => hr)
      (fun _ => by simpa using hρ) (fun _ _ h => absurd (Subsingleton.elim _ _) h)
      fun z hz hz' => hz.1.2 (mem_iUnion.2 ⟨(), by rw [hz']; exact mem_ball_self hr⟩)).1
    simpa using h2

/-- **The edge on the knot.**  When the two chords are short, the edge on the knot is near the
point. -/
theorem exists_norm_boundary_sub_le (h : HasMorseChords K) (R₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (p : Space) (D : LinkDisc K p standard) (c c' : LinkChord K p), ‖p‖ ≤ R₁ →
      (∀ t, K 0 t ≠ p) → c.IsToKnot → D.HasTwoTops c c' → c.length ≤ δ → c'.length ≤ δ →
        ∀ t : ℝ, (∀ i, t ≠ D.puncture i) → ‖(D.toFun t).1 - p‖ ≤ ε := by
  -- the bounds that do not depend on the point and the disc
  obtain ⟨R₀, hR₀⟩ := exists_norm_fst_le K 0
  set R := max (max R₀ R₁) 0
  have hRK : ∀ x ∈ conormalCone K, ‖x.1‖ ≤ R := fun x hx =>
    (hR₀ x (.inl hx)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hR0 : 0 ≤ R := le_max_right _ _
  have hJ := isCylindrical_standard
  let T : Target := ⟨standard, fun x => ‖x.2‖⁻¹⟩
  have hT : T ∈ cylindricalTargets standard := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hS := isSetting_cylindricalTargets hJ (isLagrangianCone_conormalCone K) hRK (finite_chord h)
    (Chord.isNondegenerate h)
  obtain ⟨ℓ, hℓ, hℓ'⟩ : ∃ ℓ > 0, ∀ i, ℓ < |(chordCylinders (conormalCone K)).action i| := by
    have := hS.finite
    have h1 : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ∀ i, ℓ < |(chordCylinders (conormalCone K)).action i| :=
      eventually_all.2 fun i =>
        nhdsWithin_le_nhds (gt_mem_nhds (abs_pos.2 (hS.action_ne_zero i)))
    exact (h1.and self_mem_nhdsWithin).exists.imp fun ℓ h => ⟨h.2, h.1⟩
  obtain ⟨C, hC⟩ := hS.exists_gradientSize_le (E := 0) hℓ'
  obtain ⟨c₀, hc₀, hcb⟩ := hJ.exists_le_liouvillePairing_contactPart R
  have hπ := Real.pi_pos
  set κ := min 1 (ε / (16 * (|C| + 1)))
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ : 4 * |C| * κ ≤ ε / 4 := by
    have h1 : κ * (16 * (|C| + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  set η := min 1 (ε / (8 * (1 + 4 * R)))
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη : (1 + 4 * R) * η * (1 + η) ≤ ε / 4 := by
    have h1 : η * (8 * (1 + 4 * R)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : (1 + 4 * R) * η * (1 + η) ≤ (1 + 4 * R) * η * (1 + 1) := by
      gcongr
      exact min_le_left _ _
    linarith
  set δ := min (ε / 4) (min (ℓ / 2) (κ * (c₀ * (η ^ 2 / Real.pi)) / 2))
  have hδ₁ : δ ≤ ε / 4 := min_le_left _ _
  have hδ₂ : δ ≤ ℓ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : δ ≤ κ * (c₀ * (η ^ 2 / Real.pi)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    fun p D c c' hpR hp hc hD hcδ hc'δ t ht => ?_⟩
  let i : Fin D.arity := ⟨0, by have := hD.2.1; omega⟩
  have hi (j : Fin D.arity) : j = i := Fin.ext (by have := hD.2.1; omega)
  have hRp : ∀ x ∈ conormalCone K ∪ fibreCone p, ‖x.1‖ ≤ R := fun x hx => hx.elim (hRK x) fun hx =>
    (congrArg norm hx.1).trans_le (hpR.trans ((le_max_right _ _).trans (le_max_left _ _)))
  obtain ⟨hu, hA⟩ := hD.abs_halfAction_le hp hT hRp hR0 hcδ hc'δ i
  obtain ⟨hleft, hright⟩ := D.boundary_of_isToKnot hp (hD.1 ▸ hc)
  have hL := isLagrangianCone_union hp
  have hF := isFamily_cylindricalTargets hJ
  set x₀ := D.puncture i
  rcases (ht i).lt_or_gt with ht | ht
  swap
  · rw [hright t fun j => hi j ▸ ht, sub_self, norm_zero]
    exact hε.le
  -- the gradient on the edge
  have hgrad (s : ℝ) (hs : s < x₀) := hu.gradientSize_le hF hL hT hA
    (fun s hs => hleft s fun j => hi j ▸ hs) (fun z r hz hr hu hE => hC T hT _ z r hz hr hu
      (.inl (hE.trans (ENNReal.ofReal_le_ofReal (by linarith))))) hs
  -- a half circle of small energy
  set a := Real.log (x₀ - t)
  have hat : Real.exp a = x₀ - t := Real.exp_log (sub_pos.2 ht)
  obtain ⟨a', ha', hE⟩ := hu.exists_density_le hF hL hT hA a hκ0
  have h1 := (hu.annulus (a' - 1) (a' + 1)).norm_fst_sub_le (sub_one_lt _) (lt_add_one _) hJ hT hcb
    hc₀ hη0 (hE.trans (by
      rw [div_le_iff₀' hκ0]
      linarith))
  have h2 := hA (Real.exp a') (Real.exp_pos _)
  rw [hright (x₀ + Real.exp a') fun j => hi j ▸ lt_add_of_pos_right _ (Real.exp_pos _)] at h1
  -- the edge between the two points
  have haa : Real.exp a ≤ Real.exp a' := Real.exp_le_exp.2 ha'.1.le
  have h3 := norm_fst_sub_le_of_gradientSize hu.contDiffOn hu.isOpen (a := x₀ - Real.exp a')
    (b := t) (C := 2 * |C| / Real.exp a) (by linarith)
    (fun s hs h => (hs.2.trans_lt ht).ne (Complex.ofReal_injective h))
    fun s hs => (hgrad s (hs.2.trans_lt ht)).trans (by
      rw [div_div_eq_mul_div, mul_comm C, hat]
      have := sub_pos.2 ht
      gcongr
      exacts [le_abs_self C, hs.2])
  have h4 : 2 * |C| / Real.exp a * (t - (x₀ - Real.exp a')) ≤ 4 * |C| * κ := by
    have h5 := (le_abs_self _).trans (Real.abs_exp_sub_one_le (x := a' - a)
      (abs_le.2 ⟨by linarith [ha'.1], by linarith [ha'.2, min_le_left 1 (ε / (16 * (|C| + 1)))]⟩))
    rw [abs_of_pos (sub_pos.2 ha'.1)] at h5
    have h6 : t - (x₀ - Real.exp a') = Real.exp a * (Real.exp (a' - a) - 1) := by
      rw [mul_sub, ← Real.exp_add, add_sub_cancel, hat]
      ring
    rw [h6, ← mul_assoc, div_mul_cancel₀ _ (Real.exp_pos a).ne']
    nlinarith [abs_nonneg C, ha'.2]
  linarith [norm_sub_le_norm_sub_add_norm_sub (D.toFun t).1 (D.toFun (x₀ - Real.exp a' : ℝ)).1 p]

end LinkDisc

/-- **Discs near a knot.**  The discs between the two short chords of a point near a knot stay near
the foot of the point. -/
theorem exists_nhds_mapsTo (h : HasMorseChords K) {s₀ : ℝ} {U : Set Space}
    (hU : U ∈ 𝓝 (K 0 s₀)) : ∃ V ∈ 𝓝 (K 0 s₀),
    ∀ (p : Space) (D : LinkDisc K p standard) (c c' : LinkChord K p) (s : ℝ), p ∈ V →
      (∀ t, K 0 t ≠ p) → K 0 s ∈ V → c.IsToKnot → c.finish.1 = K 0 s → c'.IsFromKnot →
      c'.start.1 = K 0 s → D.HasTwoTops c c' →
        ∀ z ∈ puncturedHalf D.puncture, (D.toFun z).1 ∈ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, H⟩ := LinkDisc.exists_norm_boundary_sub_le h (‖K 0 s₀‖ + ε) (half_pos hε)
  have hr : 0 < min (δ / 2) (ε / 4) := lt_min (by positivity) (by positivity)
  refine ⟨ball (K 0 s₀) (min (δ / 2) (ε / 4)), ball_mem_nhds _ hr,
    fun p D c c' s hp hpK hs hc hcs hc' hcs' hD z hz => hεU ?_⟩
  have h1 := min_le_left (δ / 2) (ε / 4)
  have h2 := min_le_right (δ / 2) (ε / 4)
  rw [mem_ball_iff_norm] at hp hs ⊢
  have hps := norm_sub_le_norm_sub_add_norm_sub (K 0 s) (K 0 s₀) p
  rw [norm_sub_rev (K 0 s₀)] at hps
  -- the two chords are the segment between the point and the foot
  have hlen (c : LinkChord K p) : c.length = ‖c.finish.1 - c.start.1‖ := by
    rw [LinkChord.finish, reebFlow, add_sub_cancel_left, norm_smul, c.norm_start, mul_one,
      Real.norm_of_nonneg c.length_pos.le]
  have hc1 : c.start.1 = p := hc.1.1
  have hc1' : c'.finish.1 = p := hc'.2.1
  have h3 := H p D c c' (by linarith [norm_sub_norm_le p (K 0 s₀)]) hpK hc hD
    (by rw [hlen, hcs, hc1]; linarith) (by rw [hlen, hcs', hc1', norm_sub_rev]; linarith)
  have h4 : ‖K 0 s - p‖ ≤ ε / 2 := by linarith
  have h5 := D.norm_fst_sub_le p (half_pos hε).le h3
    (by
      rw [hD.1, hcs, hc1, sub_self, norm_zero]
      exact ⟨(half_pos hε).le, h4⟩)
    (fun i => by
      rw [(hD.2.2 i).1, hcs', hc1', sub_self, norm_zero]
      exact ⟨h4, (half_pos hε).le⟩) hz
  linarith [norm_sub_le_norm_sub_add_norm_sub (D.toFun z).1 p (K 0 s₀)]

end KnotContact

end
