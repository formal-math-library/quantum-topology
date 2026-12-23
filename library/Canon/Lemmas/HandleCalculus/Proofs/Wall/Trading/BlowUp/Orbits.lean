/-
The orbits near the new saddle of a blown-up manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.BlowUp.Field
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBox
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The orbits near the new saddle

The linear box at the new saddle is a box of the flow upstairs.  An orbit from its side, followed
backwards, keeps the imaginary part of `w`, stays over a small ball of the coordinate `z`, and
reaches the level `re w = -1` inside the chart.  The curves of the model field and the orbits
upstairs correspond.

## Main results

* `HandleCalculus.Wall.BlowUp.isFlowBox_saddle`: the box.
* `HandleCalculus.Wall.BlowUp.exists_back_crossing`: the crossing of an orbit.
* `HandleCalculus.Wall.BlowUp.push_flow_curve`: orbits upstairs follow the curves of the model.
-/

open Set Function Filter Topology Canon Canon.FlowHandle
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace HandleCalculus.Wall.BlowUp

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M P : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace P] [ChartedSpace E4 P] [IsManifold (𝓡 4) ∞ P] [T2Space P]
  {Ψ : C2 → M} {π : P → M} {bA bB : C2 → P} {X : M → E4} {Y : P → E4} {φ : ℝ → P → P}

/-- A point near an interval is near one of its points. -/
theorem mem_thickening_Icc {a b ε u : ℝ} (hε : 0 < ε) (hab : a ≤ b)
    (hu : u ∈ Ioo (a - ε) (b + ε)) :
    u ∈ Metric.thickening ε (Icc a b) := by
  obtain ⟨h1, h2⟩ := hu
  refine Metric.mem_thickening_iff.2
    ⟨max a (min u b), ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  rcases le_total u b with h | h
  · rw [min_eq_left h]
    rcases le_total a u with h' | h'
    · rw [max_eq_right h']; constructor <;> linarith
    · rw [max_eq_left h']; constructor <;> linarith
  · rw [min_eq_right h, max_eq_right hab]; constructor <;> linarith

/-- An integral curve is the orbit of its point at time zero. -/
theorem flow_eq_curve (hφ : IsFlowOf φ Y)
    (hYs : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 4) P))
    {a b : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b) {c : ℝ → P}
    (hd : ∀ u ∈ Ioo a b, MDifferentiableAt 𝓘(ℝ) (𝓡 4) c u)
    (hv : ∀ u ∈ Ioo a b, differential 𝓘(ℝ) (𝓡 4) c u 1 = Y (c u)) {u : ℝ} (hu : u ∈ Ioo a b) :
    φ u (c 0) = c u := by
  refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 4) (γ := fun t => φ t (c 0))
    (γ' := c) h0 (hYs.of_le (by simp)) ((hφ.isIntegralCurve (c 0)).isMIntegralCurveOn _)
    (fun t ht => ?_) (hφ.map_zero _) hu
  refine (hd t ht).hasMFDerivAt.hasMFDerivWithinAt.congr_mfderiv
    (ContinuousLinearMap.ext_ring ?_)
  show differential 𝓘(ℝ) (𝓡 4) c t 1 = (1 : ℝ) • Y (c t)
  rw [one_smul, hv t ht]

/-- The points of the box of the saddle have small coordinates. -/
theorem saddle_small {p : C2} (hp : p ∈ boxDomain) :
    Complex.normSq (saddle p).1 ≤ 1 / 64 ∧ Complex.normSq (saddle p).2 ≤ 1 / 64 := by
  obtain ⟨h1, h2⟩ := hp
  have key : ∀ z : ℂ, ‖z‖ ≤ 4 → Complex.normSq (z / 32) ≤ 1 / 64 := fun z hz => by
    rw [Complex.normSq_eq_norm_sq, norm_div, Complex.norm_ofNat]
    nlinarith [norm_nonneg z]
  refine ⟨key _ ?_, key _ ((norm_add_le _ _).trans (by linarith))⟩
  rw [Complex.norm_conj]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Below the box the radius is small. -/
theorem rad_collapseB_saddle {p : C2} (hp : p ∈ boxDomain) : rad (collapseB (saddle p)) ≤ 8 := by
  obtain ⟨h1, h2⟩ := saddle_small hp
  rw [rad_collapseB]
  nlinarith [Complex.normSq_nonneg (saddle p).1, Complex.normSq_nonneg (saddle p).2]

omit [IsManifold (𝓡 4) ∞ M] in
/-- **The box at the new saddle.** -/
theorem isFlowBox_saddle (hbl : IsBlowUpAt Ψ π bA bB) (hY : IsBlowUpField X Ψ π bA bB Y)
    (hφ : IsFlowOf φ Y) : IsFlowBox φ (bB ∘ saddle) where
  isLocalDiffeomorphAt p _ := (saddle.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 4)
    (P := P) (g := bB) (hg := hbl.localB (saddle p))
  injOn := (hbl.injB.comp saddle.injective).injOn
  flow_eq p hp t ht := by
    let c : ℝ → P := fun u => bB (saddle (boxFlow u p))
    have hIo : IsOpen {u : ℝ | boxFlow u p ∈ (boxDomain : Set C2)} := by
      refine IsOpen.preimage (f := fun u : ℝ => boxFlow u p) ?_ (IsOpen.inter ?_ ?_)
      · simp only [boxFlow_apply]
        fun_prop
      · exact isOpen_lt continuous_fst.norm continuous_const
      · exact isOpen_lt continuous_snd.norm continuous_const
    have hmid : ∀ u ∈ uIcc 0 t, boxFlow u p ∈ (boxDomain : Set C2) := by
      intro u hu
      simp only [boxDomain, mem_ofPred_eq, boxFlow_apply, norm_smul, Real.norm_eq_abs,
        Real.abs_exp] at ht hp ⊢
      have key : ∀ {a b x : ℝ}, a ∈ uIcc 0 b → 0 ≤ x → x < 2 → Real.exp b * x < 2 →
          Real.exp a * x < 2 := fun {a b x} ha hx h1 h2 => by
        rcases (le_max_iff.1 (mem_uIcc.1 ha |>.elim (fun h => h.2.trans (le_max_right 0 b))
          fun h => h.2.trans (le_max_left 0 b))) with h | h
        · exact (mul_le_of_le_one_left hx (Real.exp_le_one_iff.2 h)).trans_lt h1
        · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) hx).trans_lt h2
      exact ⟨key (by simpa [mem_uIcc, and_comm, or_comm, neg_le, le_neg] using hu) (norm_nonneg _)
        hp.1 ht.1, key hu (norm_nonneg _) hp.2 ht.2⟩
    obtain ⟨ε, hε, hsub⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := t)).exists_thickening_subset_open
      hIo hmid
    have hI : ∀ u ∈ Ioo (min 0 t - ε) (max 0 t + ε), boxFlow u p ∈ (boxDomain : Set C2) := by
      intro u hu
      exact hsub (mem_thickening_Icc hε min_le_max hu)
    have hγ : ∀ u, HasDerivAt (fun u => saddle (boxFlow u p))
        (saddle (-(Real.exp (-u) • p.1), Real.exp u • p.2)) u := fun u => by
      have h := ((hasDerivAt_neg u).exp.smul_const p.1).prodMk
        ((Real.hasDerivAt_exp u).smul_const p.2)
      simp only [boxFlow_apply]
      refine (saddle.hasFDerivAt.comp_hasDerivAt u h).congr_deriv ?_
      simp
    have h0 := flow_eq_curve (c := c) hφ hY.contMDiff (a := min 0 t - ε) (b := max 0 t + ε)
      ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
      (fun u _ => ((hbl.localB _).mdifferentiableAt (by simp)).comp u
        (hγ u).differentiableAt.mdifferentiableAt)
      (fun u hu => ?_) (u := t) ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩
    · simpa [c, boxFlow_apply] using h0
    · rw [show c = bB ∘ fun u => saddle (boxFlow u p) from rfl, differential, mfderiv_comp u
        ((hbl.localB _).mdifferentiableAt (by simp)) (hγ u).differentiableAt.mdifferentiableAt]
      refine Eq.trans ?_ (hY.liftB _ (rad_collapseB_saddle (hI u hu))).symm
      show mfderiv 𝓘(ℝ, C2) (𝓡 4) bB _ (mfderiv 𝓘(ℝ) 𝓘(ℝ, C2)
        (fun u => saddle (boxFlow u p)) u (1 : ℝ)) = _
      congr 1
      rw [mfderiv_eq_fderiv]
      refine (DFunLike.congr_fun (hγ u).hasFDerivAt.fderiv (1 : ℝ)).trans ?_
      obtain ⟨h1, h2⟩ := saddle_small (hI u hu)
      rw [liftB_saddle (by linarith) (by linarith)]
      simp [boxFlow_apply]

omit [IsManifold (𝓡 4) ∞ M] [T2Space P] in
/-- An orbit upstairs read in the chart follows the model field. -/
theorem hasDerivAt_coord (hΨ : IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ Ψ) (hΨi : Injective Ψ)
    (hbl : IsBlowUpAt Ψ π bA bB) (hY : IsBlowUpField X Ψ π bA bB Y) (hφ : IsFlowOf φ Y) {x : P}
    {u : ℝ} {q : C2} (hq : q ≠ 0) (hq8 : rad q ≤ 8) (e : π (φ u x) = Ψ q) :
    HasDerivAt (fun s => invFun Ψ (π (φ s x))) (field q) u := by
  obtain ⟨Φ, hqs, hΦ⟩ := hΨ q
  have ht : Φ.target ∈ 𝓝 (π (φ u x)) :=
    Φ.open_target.mem_nhds (e.symm ▸ (hΦ hqs).symm ▸ Φ.map_source hqs)
  have hev : invFun Ψ =ᶠ[𝓝 (π (φ u x))] Φ.symm := by
    filter_upwards [ht] with y hy
    have e' : Ψ (Φ.symm y) = y := (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
    exact hΨi ((invFun_eq ⟨_, e'⟩).trans e'.symm)
  have hi : MDifferentiableAt (𝓡 4) 𝓘(ℝ, C2) (invFun Ψ) (π (φ u x)) :=
    ((Φ.contMDiffOn_invFun.contMDiffAt ht).congr_of_eventuallyEq hev).mdifferentiableAt (by simp)
  have h := (hi.hasMFDerivAt.comp u (((hbl.contMDiff.mdifferentiableAt (x := φ u x)
    (by simp)).hasMFDerivAt).comp u (hφ.isIntegralCurve x u)))
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  have h' : HasFDerivAt (fun s => invFun Ψ (π (φ s x)))
      ((differential (𝓡 4) 𝓘(ℝ, C2) (invFun Ψ) (π (φ u x))).comp
        ((differential (𝓡 4) (𝓡 4) π (φ u x)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (φ u x))))) u := h
  refine h'.hasDerivAt.congr_deriv ?_
  show mfderiv (𝓡 4) 𝓘(ℝ, C2) (invFun Ψ) (π (φ u x))
    (differential (𝓡 4) (𝓡 4) π (φ u x) ((1 : ℝ) • Y (φ u x))) = _
  rw [one_smul, hY.push_chart _ q hq e, weight_eq_one hq8, sub_self, zero_smul, zero_add, one_smul,
    e]
  have hc := mfderiv_comp q (e ▸ hi) ((hΨ q).mdifferentiableAt (by simp))
  rw [show invFun Ψ ∘ Ψ = id from funext (leftInverse_invFun hΨi), mfderiv_id] at hc
  exact (DFunLike.congr_fun hc (field q)).symm

/-- A curve of the model field run backwards keeps the imaginary part of `w`, stays over a small
ball, and goes down at least at a fixed speed. -/
theorem back_bounds {γ : ℝ → C2} {s : ℝ} (hne : ∀ u ∈ Icc 0 s, γ u ≠ 0)
    (hγ : ∀ u ∈ Icc 0 s, HasDerivAt γ (-field (γ u)) u) (ht0 : (γ 0).2.re < 0)
    (hz0 : Complex.normSq (γ 0).1 ≤ 1 / 8) {u : ℝ} (hu : u ∈ Icc 0 s) :
    (γ u).2.im = (γ 0).2.im ∧ Complex.normSq (γ u).1 ≤ 1 / 8 ∧
      (γ u).2.re ≤ (γ 0).2.re - min 1 (8 * (γ 0).2.re ^ 2) * u := by
  have hre : ∀ v ∈ Icc 0 s, HasDerivAt (fun r => (γ r).2.re) (-rise (γ v)) v := fun v hv =>
    ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt v
      (hγ v hv)).congr_deriv (by simp [field])
  have him : ∀ v ∈ Icc 0 s, HasDerivAt (fun r => (γ r).2.im) 0 v := fun v hv =>
    ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt v
      (hγ v hv)).congr_deriv (by simp [field])
  refine ⟨?_, ?_, ?_⟩
  · exact constant_of_has_deriv_right_zero
      (fun v hv => (him v hv).continuousAt.continuousWithinAt)
      (fun v hv => (him v (Ico_subset_Icc_self hv)).hasDerivWithinAt) u hu
  · have hn : ∀ v ∈ Icc 0 s, DifferentiableAt ℝ (fun r => Complex.normSq (γ r).1) v := fun v hv =>
      ((contDiff_normSq.differentiable (by simp)).comp differentiable_fst).differentiableAt.comp v
        (hγ v hv).differentiableAt
    let ξ : ℝ → ℝ := fun r => Real.smoothTransition (Complex.normSq (γ r).1 - 1 / 8)
    have hξ : ∀ v ∈ Icc 0 s, HasDerivAt ξ 0 v := fun v hv => by
      rcases le_or_gt (Complex.normSq (γ v).1) (1 / 8) with h | h
      · have hd : HasDerivAt Real.smoothTransition 0 (Complex.normSq (γ v).1 - 1 / 8) := by
          have hd' := (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
            (Complex.normSq (γ v).1 - 1 / 8)
          rcases h.eq_or_lt with h' | h'
          · have hmin : IsLocalMin Real.smoothTransition (Complex.normSq (γ v).1 - 1 / 8) :=
              Eventually.of_forall fun r => by
                rw [h', sub_self, Real.smoothTransition.zero]
                exact Real.smoothTransition.nonneg r
            exact hd'.hasDerivAt.congr_deriv hmin.deriv_eq_zero
          · exact (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq
              (eventually_of_mem (Iio_mem_nhds (show _ < (0 : ℝ) by linarith)) fun r hr =>
                Real.smoothTransition.zero_of_nonpos (le_of_lt hr))
        exact (hd.comp v ((hn v hv).hasDerivAt.sub_const (1 / 8))).congr_deriv (zero_mul _)
      · have h0 : HasDerivAt (fun r => Complex.normSq (γ r).1) 0 v := by
          have h1 : HasDerivAt (fun r => (γ r).1) 0 v := by
            have hf := field_of_le (q := γ v) (by
              rw [rad]; linarith [Complex.normSq_nonneg (γ v).2])
            exact ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt v
              (hγ v hv)).congr_deriv (by simp [hf])
          exact ((contDiff_normSq.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt v
            h1).congr_deriv (map_zero _)
        exact (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
          _).hasDerivAt.comp v (h0.sub_const (1 / 8))).congr_deriv (mul_zero _)
    have e := constant_of_has_deriv_right_zero (f := ξ)
      (fun v hv => (hξ v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hξ v (Ico_subset_Icc_self hv)).hasDerivWithinAt) u hu
    by_contra! h
    have := Real.smoothTransition.pos_of_pos (show 0 < Complex.normSq (γ u).1 - 1 / 8 by linarith)
    rw [show Real.smoothTransition (Complex.normSq (γ u).1 - 1 / 8) = ξ u from rfl, e] at this
    exact this.ne' (Real.smoothTransition.zero_of_nonpos (by linarith))
  · have hmono : ∀ v ∈ Icc 0 s, (γ v).2.re ≤ (γ 0).2.re := fun v hv => by
      refine image_le_of_deriv_right_le_deriv_boundary (f := fun r => (γ r).2.re)
        (B := fun _ => (γ 0).2.re) (B' := fun _ => 0)
        (fun r hr => (hre r hr).continuousAt.continuousWithinAt)
        (fun r hr => (hre r (Ico_subset_Icc_self hr)).hasDerivWithinAt) le_rfl
        continuousOn_const (fun r _ => (hasDerivAt_const r _).hasDerivWithinAt) (fun r hr => ?_) hv
      linarith [rise_pos (hne r (Ico_subset_Icc_self hr))]
    refine image_le_of_deriv_right_le_deriv_boundary (f := fun r => (γ r).2.re)
      (B := fun r => (γ 0).2.re - min 1 (8 * (γ 0).2.re ^ 2) * r)
      (B' := fun _ => -(min 1 (8 * (γ 0).2.re ^ 2)))
      (fun r hr => (hre r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hre r (Ico_subset_Icc_self hr)).hasDerivWithinAt) (by simp)
      (by fun_prop) (fun r _ => ?_) (fun r hr => ?_) hu
    · simpa using (((hasDerivAt_id r).const_mul (min 1 (8 * (γ 0).2.re ^ 2))).const_sub
        ((γ 0).2.re)).hasDerivWithinAt
    · have h1 := hmono r (Ico_subset_Icc_self hr)
      refine neg_le_neg ((min_le_min_left 1 ?_).trans (le_rise (by linarith)))
      nlinarith

/-- The compact set in which an orbit from the side runs down to the level. -/
def columnDown (t₀ : ℝ) : Set C2 :=
  {q | Complex.normSq q.1 ≤ 1 / 8 ∧ |q.2.im| ≤ 1 / 4 ∧ q.2.re ∈ Icc (-1) t₀}

/-- The column is compact, off the origin and where the weight is one. -/
theorem columnDown_spec {t₀ : ℝ} (ht : t₀ < 0) :
    IsCompact (columnDown t₀) ∧ ∀ q ∈ columnDown t₀, q ≠ 0 ∧ rad q < 8 := by
  have hs : ∀ q ∈ columnDown t₀, rad q ≤ 2 := fun q ⟨h1, h2, h3, h4⟩ => by
    have := abs_le.1 h2
    rw [rad, Complex.normSq_apply q.2]
    nlinarith
  refine ⟨Metric.isCompact_of_isClosed_isBounded ?_ ?_, fun q hq => ⟨fun e => ?_,
    (hs q hq).trans_lt (by norm_num)⟩⟩
  · exact (isClosed_le (contDiff_normSq.continuous.comp continuous_fst) continuous_const).inter
      ((isClosed_le (Complex.continuous_im.comp continuous_snd).abs continuous_const).inter
        (isClosed_Icc.preimage (Complex.continuous_re.comp continuous_snd)))
  · refine (Metric.isBounded_closedBall (x := (0 : C2)) (r := 2)).subset fun q hq => ?_
    have h := hs q hq
    rw [rad, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    constructor <;> nlinarith [norm_nonneg q.1, norm_nonneg q.2]
  · have := hq.2.2.2
    rw [e] at this
    simp only [Prod.snd_zero, Complex.zero_re] at this
    linarith

omit [IsManifold (𝓡 4) ∞ M] [T2Space P] in
/-- **An orbit from below the saddle crosses the level inside the chart**, and runs there over the
small ball. -/
theorem exists_back_crossing [T2Space M] (hΨ : IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ Ψ)
    (hΨi : Injective Ψ) (hbl : IsBlowUpAt Ψ π bA bB) (hY : IsBlowUpField X Ψ π bA bB Y)
    (hφ : IsFlowOf φ Y) {x : P} {q₀ : C2} (e : π x = Ψ q₀) (ht0 : q₀.2.re < 0)
    (ht1 : -1 < q₀.2.re) (hz0 : Complex.normSq q₀.1 ≤ 1 / 8) (hy0 : |q₀.2.im| ≤ 1 / 4) :
    ∃ τ : ℝ, 0 < τ ∧
      (∀ u ∈ Icc 0 τ, ∃ q ∈ columnDown q₀.2.re, π (φ (-u) x) = Ψ q ∧
        HasDerivAt (fun s => invFun Ψ (π (φ (-s) x))) (-field q) u) ∧
      ∃ z : ℂ, Complex.normSq z ≤ 1 / 8 ∧ π (φ (-τ) x) = Ψ (z, ⟨-1, q₀.2.im⟩) := by
  set t₀ := q₀.2.re
  set m := min 1 (8 * t₀ ^ 2)
  have hm : 0 < m := lt_min one_pos (by nlinarith)
  obtain ⟨hKc, hK⟩ := columnDown_spec ht0
  set O : Set C2 := {q | rad q < 8} ∩ {q | q ≠ 0} ∩ {q | -1 < q.2.re}
  have hO : IsOpen O := ((isOpen_lt continuous_rad continuous_const).inter isOpen_ne).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))
  set p : ℝ → M := fun u => π (φ (-u) x)
  have hp : Continuous p :=
    hbl.contMDiff.continuous.comp (hφ.continuous.comp (continuous_neg.prodMk continuous_const))
  set γ : ℝ → C2 := fun u => invFun Ψ (p u)
  have hγ : ∀ u q, q ≠ 0 → rad q ≤ 8 → p u = Ψ q → HasDerivAt γ (-field q) u := fun u q h1 h2 h3 =>
    ((hasDerivAt_coord hΨ hΨi hbl hY hφ h1 h2 h3).scomp u (hasDerivAt_neg u)).congr_deriv
      (neg_one_smul ℝ _)
  have hγeq : ∀ u q, p u = Ψ q → γ u = q := fun u q h => by
    show invFun Ψ (p u) = q
    rw [h, leftInverse_invFun hΨi q]
  have hq₀K : q₀ ∈ columnDown t₀ := ⟨hz0, hy0, ht1.le, le_rfl⟩
  have hp0 : p 0 = Ψ q₀ := by simpa [p, hφ.map_zero] using e
  have hγ0 : γ 0 = q₀ := hγeq 0 _ hp0
  -- on an interval of good points the bounds hold
  have hbd : ∀ s, (∀ u ∈ Icc 0 s, ∃ q, q ≠ 0 ∧ rad q ≤ 8 ∧ p u = Ψ q) → ∀ u ∈ Icc 0 s,
      (γ u).2.im = q₀.2.im ∧ Complex.normSq (γ u).1 ≤ 1 / 8 ∧ (γ u).2.re ≤ t₀ - m * u := by
    intro s hs u hu
    have h := back_bounds (γ := γ) (s := s)
      (fun v hv => by obtain ⟨q, h1, -, h3⟩ := hs v hv; rwa [hγeq v q h3])
      (fun v hv => by
        obtain ⟨q, h1, h2, h3⟩ := hs v hv
        rw [hγeq v q h3]
        exact hγ v q h1 h2 h3)
      (by rwa [hγ0]) (by rwa [hγ0]) hu
    rwa [hγ0] at h
  set S : Set ℝ := {s | ∀ u ∈ Icc 0 s, p u ∈ Ψ '' columnDown t₀}
  have hS0 : (0 : ℝ) ∈ S := fun u hu => by
    rw [le_antisymm hu.2 hu.1, hp0]
    exact mem_image_of_mem Ψ hq₀K
  have hgood : ∀ s ∈ S, ∀ u ∈ Icc 0 s, ∃ q, q ≠ 0 ∧ rad q ≤ 8 ∧ p u = Ψ q := fun s hs u hu => by
    obtain ⟨q, hq, h⟩ := hs u hu
    exact ⟨q, (hK q hq).1, (hK q hq).2.le, h.symm⟩
  have hub : ∀ s ∈ S, 0 ≤ s → m * s ≤ 1 + t₀ := fun s hs h0 => by
    obtain ⟨q, hq, h⟩ := hs s ⟨h0, le_rfl⟩
    have := (hbd s (hgood s hs) s ⟨h0, le_rfl⟩).2.2
    rw [hγeq s q h.symm] at this
    linarith [hq.2.2.1]
  have hbdd : BddAbove S := ⟨(1 + t₀) / m + 1, fun s hs => by
    rcases le_or_gt 0 s with h0 | h0
    · have : s ≤ (1 + t₀) / m := (le_div_iff₀ hm).2 (by linarith [hub s hs h0])
      linarith
    · have : 0 ≤ (1 + t₀) / m := div_nonneg (by linarith) hm.le
      linarith⟩
  set τ := sSup S
  have hτ0 : 0 ≤ τ := le_csSup hbdd hS0
  have hτS : τ ∈ S := by
    intro u hu
    rcases hu.2.eq_or_lt with rfl | hlt
    · have hcl : IsClosed (p ⁻¹' (Ψ '' columnDown t₀)) :=
        ((hKc.image hΨ.contMDiff.continuous).isClosed).preimage hp
      rcases hτ0.eq_or_lt with h | h
      · rw [← h]
        exact hS0 0 ⟨le_rfl, le_rfl⟩
      · refine hcl.closure_subset_iff.2 (fun v (hv : v ∈ Ico 0 τ) => ?_)
          (closure_Ico h.ne ▸ right_mem_Icc.2 hτ0)
        obtain ⟨s, hs, hvs⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ hv.2
        exact hs v ⟨hv.1, hvs.le⟩
    · obtain ⟨s, hs, hus⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ hlt
      exact hs u ⟨hu.1, hus.le⟩
  obtain ⟨qτ, hqτ, hpτ⟩ := hτS τ ⟨hτ0, le_rfl⟩
  have hend : qτ.2.re = -1 := by
    by_contra hne
    have hlt : -1 < qτ.2.re := lt_of_le_of_ne hqτ.2.2.1 (Ne.symm hne)
    have hO' : ∀ᶠ v in 𝓝 τ, p v ∈ Ψ '' O := hp.continuousAt.preimage_mem_nhds
      (hpτ ▸ (hΨ.isOpenMap O hO).mem_nhds ⟨qτ, ⟨⟨(hK _ hqτ).2, (hK _ hqτ).1⟩, hlt⟩, rfl⟩)
    obtain ⟨ε, hε, hεO⟩ := Metric.eventually_nhds_iff.1 hO'
    have hs' : τ + ε / 2 ∈ S := by
      have hg : ∀ u ∈ Icc 0 (τ + ε / 2), ∃ q, q ≠ 0 ∧ rad q ≤ 8 ∧ p u = Ψ q := fun u hu => by
        rcases le_or_gt u τ with h | h
        · exact hgood τ hτS u ⟨hu.1, h⟩
        · obtain ⟨q, hq, h'⟩ := hεO (show dist u τ < ε by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.2])
          exact ⟨q, hq.1.2, le_of_lt hq.1.1, h'.symm⟩
      intro u hu
      rcases le_or_gt u τ with h | h
      · exact hτS u ⟨hu.1, h⟩
      · obtain ⟨q, hq, h'⟩ := hεO (show dist u τ < ε by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.2])
        obtain ⟨h1, h2, h3⟩ := hbd _ hg u hu
        rw [hγeq u q h'.symm] at h1 h2 h3
        exact ⟨q, ⟨h2, h1 ▸ hy0, hq.2.le, h3.trans (by nlinarith [hu.1])⟩, h'⟩
    linarith [le_csSup hbdd hs']
  have hτpos : 0 < τ := hτ0.lt_of_ne fun h => by
    rw [← h, hp0] at hpτ
    rw [hΨi hpτ] at hend
    exact ht1.ne' hend
  refine ⟨τ, hτpos, fun u hu => ?_, qτ.1, hqτ.1, ?_⟩
  · obtain ⟨q, hq, h⟩ := hτS u hu
    exact ⟨q, hq, h.symm, hγ u q (hK q hq).1 (hK q hq).2.le h.symm⟩
  · have h := (hbd τ (hgood τ hτS) τ ⟨hτ0, le_rfl⟩).1
    rw [hγeq τ qτ hpτ.symm] at h
    show p τ = _
    rw [← hpτ]
    exact congrArg Ψ (Prod.ext rfl (Complex.ext hend h))

omit [IsManifold (𝓡 4) ∞ M] in
/-- **Orbits upstairs follow the curves of the model field.** -/
theorem push_flow_curve [T2Space M] [Nonempty P]
    (hΨ : IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ Ψ) (hΨi : Injective Ψ)
    (hbl : IsBlowUpAt Ψ π bA bB) (hY : IsBlowUpField X Ψ π bA bB Y) (hφ : IsFlowOf φ Y)
    {γ : ℝ → C2} {a b : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b)
    (hγ : ∀ u ∈ Ioo a b, γ u ≠ 0 ∧ rad (γ u) ≤ 8 ∧ HasDerivAt γ (field (γ u)) u) {x : P}
    (hx : π x = Ψ (γ 0)) {u : ℝ} (hu : u ∈ Ioo a b) : π (φ u x) = Ψ (γ u) := by
  set c : ℝ → P := fun u => invFun π (Ψ (γ u))
  have hπc : ∀ u, π (c u) = Ψ (γ u) := fun u => invFun_eq (hbl.surjective _)
  have hne : ∀ u ∈ Ioo a b, Ψ (γ u) ≠ Ψ 0 := fun u hu e => (hγ u hu).1 (hΨi e)
  have hcd : ∀ u ∈ Ioo a b, MDifferentiableAt 𝓘(ℝ) (𝓡 4) c u := fun u hu => by
    obtain ⟨Φ, hcu, hΦ⟩ := hbl.localOff (c u) (by rw [hπc]; exact hne u hu)
    have hmem : Ψ (γ u) ∈ Φ.target := by
      rw [← hπc u, hΦ hcu]
      exact Φ.map_source hcu
    have hg : MDifferentiableAt 𝓘(ℝ) (𝓡 4) (Ψ ∘ γ) u :=
      ((hΨ _).mdifferentiableAt (by simp)).comp u
        (hγ u hu).2.2.differentiableAt.mdifferentiableAt
    refine (((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp u hg).congr_of_eventuallyEq ?_
    filter_upwards [hg.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hmem),
      hg.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds
        (show (Ψ ∘ γ) u ≠ Ψ 0 from hne u hu))] with v hv hv0
    have e' : π (Φ.symm (Ψ (γ v))) = Ψ (γ v) :=
      (hΦ (Φ.map_target hv)).trans (Φ.right_inv hv)
    refine hbl.injOn ?_ ?_ ((hπc v).trans e'.symm)
    · show π (c v) ≠ Ψ 0
      rw [hπc]
      exact hv0
    · show π (Φ.symm (Ψ (γ v))) ≠ Ψ 0
      rw [e']
      exact hv0
  have h := flow_eq_curve (c := c) hφ hY.contMDiff h0 hcd (fun u hu => ?_) hu
  · have hc0 : c 0 = x := hbl.injOn (show π (c 0) ≠ Ψ 0 by rw [hπc]; exact hne 0 h0)
      (show π x ≠ Ψ 0 by rw [hx]; exact hne 0 h0) (by rw [hπc, hx])
    rw [hc0] at h
    rw [h, hπc]
  · obtain ⟨hq0, h8, hd⟩ := hγ u hu
    refine ((hbl.localOff (c u) (by rw [hπc]; exact hne u hu)).mfderivToContinuousLinearEquiv
      (by simp)).bijective.1 ?_
    have h1 := mfderiv_comp u (hbl.contMDiff.mdifferentiableAt (x := c u) (by simp)) (hcd u hu)
    rw [show π ∘ c = fun v => Ψ (γ v) from funext hπc] at h1
    have h2 := mfderiv_comp u ((hΨ _).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt
    rw [show (fun v => Ψ (γ v)) = Ψ ∘ γ from rfl, h2] at h1
    have h3 := hY.push_chart _ _ hq0 (hπc u)
    rw [weight_eq_one h8, sub_self, zero_smul, zero_add, one_smul] at h3
    refine (DFunLike.congr_fun h1 (1 : ℝ)).symm.trans (Eq.trans ?_ h3.symm)
    show mfderiv 𝓘(ℝ, C2) (𝓡 4) Ψ _ (mfderiv 𝓘(ℝ) 𝓘(ℝ, C2) γ u 1) = _
    congr 1
    rw [mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun hd.hasFDerivAt.fderiv (1 : ℝ)).trans (one_smul ℝ _)

end HandleCalculus.Wall.BlowUp

end
