/-
The solutions of the linearised equation of the strip at a fold.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndSpeeds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FreeRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldOnto

/-!
# The kernel at a fold

In the frame of the lines a solution of the linearised equation of the strip at a fold consists of
holomorphic functions on the half plane, whose values on the edge lie on given lines.  By the
theorem of Phragmén and Lindelöf there are only the velocities of the symmetries of the strip.

## Main definitions

* `KnotContact.FramedTarget.boundedSolutions`: the bounded solutions of the linearised equation.

## Main results

* `KnotContact.exists_eq_mul_of_edges`: holomorphic functions with given lines on the edge.
* `KnotContact.LineFamily.IsFold.linearIndependent_symmetryFields`
* `KnotContact.LineFamily.IsFold.mem_span_of_isSolution`: the solutions.
-/

open Set Filter Topology Metric
open scoped ContDiff ComplexConjugate

noncomputable section

namespace KnotContact

/-- A function that is holomorphic in the strip, real on its edges and grows slower than the
exponential function is a real constant. -/
theorem exists_eq_ofReal_of_exp {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (Complex.im ⁻¹' Ioo 0 Real.pi))
    (h0 : ∀ w, w.im = 0 → (f w).im = 0) (h1 : ∀ w, w.im = Real.pi → (f w).im = 0) {C κ : ℝ}
    (hκ : κ < 1) (hC : ∀ w ∈ endStrip, |(f w).im| ≤ C * Real.exp (κ * |w.re|)) :
    ∃ c : ℝ, ∀ w ∈ endStrip, f w = c := by
  have key (ε : ℝ) (hε : |ε| = 1) (w : ℂ) (hw : w ∈ endStrip) : ε * (f w).im ≤ 0 := by
    have hn (w : ℂ) : ‖Complex.exp (-(ε * Complex.I) * f w)‖ = Real.exp (ε * (f w).im) := by
      rw [Complex.norm_exp]
      simp
    have := PhragmenLindelof.horizontal_strip (a := 0) (b := Real.pi) (C := 1) (z := w)
      (f := fun w => Complex.exp (-(ε * Complex.I) * f w)) ⟨(hf.1.const_mul _).cexp,
        (continuousOn_const.mul hf.2).cexp⟩ ⟨κ, by rwa [sub_zero, div_self Real.pi_ne_zero], C, ?_⟩
      (fun w hw => by rw [hn, h0 w hw, mul_zero, Real.exp_zero])
      (fun w hw => by rw [hn, h1 w hw, mul_zero, Real.exp_zero]) hw.1 hw.2
    · rwa [hn, Real.exp_le_one_iff] at this
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      rw [eventually_inf_principal]
      refine .of_forall fun w hw => ?_
      rw [hn, one_mul, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hε, one_mul]
      exact hC w ⟨hw.1.le, hw.2.le⟩
  have him (w : ℂ) (hw : w ∈ endStrip) : (f w).im = 0 :=
    le_antisymm (by simpa using key 1 (by simp) w hw) (by simpa using key (-1) (by simp) w hw)
  exact exists_eq_ofReal hf h0 h1 (C := 0) (R := 0) fun w hw _ => by simp [him w hw]

/-- A holomorphic function on the half plane with values on the lines of `m` on its edge is a real
multiple of `m`, if it does not grow much faster than `m` at the ends. -/
theorem exists_eq_mul_of_edges {f m : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f (upperHalf \ {0}))
    (hfe : ∀ z ∈ upperHalf, z ≠ 0 →
      fderivWithin ℝ f upperHalf z 1 + Complex.I * fderivWithin ℝ f upperHalf z Complex.I = 0)
    (hm : ∀ w ∈ endStrip, DifferentiableAt ℂ m w ∧ m w ≠ 0)
    (h0 : ∀ s : ℝ, s ≠ 0 → ∃ k : ℝ, f s = k * m (halfLog s)) {C κ : ℝ} (hκ : κ < 1)
    (hC : ∀ w ∈ endStrip, ‖f (Complex.exp w)‖ ≤ C * Real.exp (κ * |w.re|) * ‖m w‖) :
    ∃ c : ℝ, ∀ w ∈ endStrip, f (Complex.exp w) = c * m w := by
  have hedge {w : ℂ} (hw : w ∈ endStrip) {s : ℝ} (hs : Complex.exp w = s) :
      (f (Complex.exp w) / m w).im = 0 := by
    obtain ⟨k, hk⟩ := h0 s fun h => Complex.exp_ne_zero w (by rw [hs, h, Complex.ofReal_zero])
    rw [hs, hk, ← hs, halfLog_exp hw.1 hw.2, mul_div_cancel_right₀ _ (hm w hw).2, Complex.ofReal_im]
  have hd {w : ℂ} (hw : w ∈ Complex.im ⁻¹' Ioo 0 Real.pi) :
      DifferentiableAt ℂ (fun w => f (Complex.exp w) / m w) w := by
    have hz : 0 < (Complex.exp w).im := by
      rw [Complex.exp_im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2)
    have hz0 := Complex.exp_ne_zero w
    have hn : upperHalf ∈ 𝓝 (Complex.exp w) := mem_of_superset
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz) fun z (h : 0 < z.im) => h.le
    have h1 := hfe _ hz.le hz0
    rw [fderivWithin_of_mem_nhds hn] at h1
    have h2 : DifferentiableAt ℂ f (Complex.exp w) :=
      differentiableAt_complex_iff_differentiableAt_real.2 ⟨(hf.contDiffAt (inter_mem hn
        (isOpen_compl_singleton.mem_nhds hz0))).differentiableAt (by simp), by
          rw [smul_eq_mul]
          linear_combination -Complex.I * h1 + fderiv ℝ f (Complex.exp w) Complex.I * Complex.I_sq⟩
    have hw' : w ∈ endStrip := ⟨hw.1.le, hw.2.le⟩
    exact (h2.comp w Complex.differentiableAt_exp).div (hm w hw').1 (hm w hw').2
  have key : ∃ c : ℝ, ∀ w ∈ endStrip, f (Complex.exp w) / m w = c := by
    refine exists_eq_ofReal_of_exp (C := C) (κ := κ) ⟨fun w hw =>
      (hd hw).differentiableWithinAt, ?_⟩ (fun w hw => ?_) (fun w hw => ?_) hκ fun w hw => ?_
    · rw [closure_strip]
      exact (hf.continuousOn.comp Complex.continuous_exp.continuousOn mapsTo_exp_sdiff).div
        (fun w hw => (hm w hw).1.continuousAt.continuousWithinAt) fun w hw => (hm w hw).2
    · refine hedge (s := Real.exp w.re) ⟨hw.ge, hw.trans_le Real.pi_pos.le⟩ ?_
      rw [Complex.ofReal_exp, show (w.re : ℂ) = w from Complex.ext rfl hw.symm]
    · refine hedge (s := -Real.exp w.re) ⟨hw ▸ Real.pi_pos.le, hw.le⟩ ?_
      rw [Complex.ofReal_neg, Complex.ofReal_exp, ← mul_neg_one, ← Complex.exp_pi_mul_I,
        ← Complex.exp_add, ← hw, Complex.re_add_im]
    · refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hm w hw).2)]
      exact hC w hw
  obtain ⟨c, hc⟩ := key
  exact ⟨c, fun w hw => by rw [← hc w hw, div_mul_cancel₀ _ (hm w hw).2]⟩

/-- The derivative of the map to the lens does not decay faster than the exponential function. -/
theorem le_norm_deriv_lensMap {ϱ a : ℝ} (ha : 0 < a) (haϱ : a < ϱ) {w : ℂ} (hw : w ∈ endStrip) :
    let κ := Real.arcsin (a / ϱ) / Real.pi
    κ * a / 2 ≤ Real.exp (κ * |w.re|) * ‖deriv (lensMap ϱ a) w‖ := by
  intro κ
  have hκ : 0 < κ := div_pos (arcsin_mem_Ioo ha haϱ).1 Real.pi_pos
  obtain ⟨h1, h2⟩ := lensMap_relations ha haϱ hw
  set Z := lensMap ϱ a w
  have h3 : ‖a + Z‖ = Real.exp (κ * w.re) * ‖a - Z‖ := by
    rw [h2, norm_mul, Complex.norm_exp]
    simp [κ]
  have h4 : 2 * a ≤ ‖a + Z‖ + ‖a - Z‖ := by
    have h4 := norm_add_le (a + Z) (a - Z)
    rw [add_add_sub_cancel, ← two_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le] at h4
    simpa using h4
  have h5 : ‖deriv (lensMap ϱ a) w‖ = κ / (2 * a) * (‖a + Z‖ * ‖a - Z‖) := by
    rw [h1.deriv, norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hκ.le]
    simp [abs_of_pos ha]
  have h6 : a ^ 2 ≤ Real.exp (κ * |w.re|) * (‖a + Z‖ * ‖a - Z‖) := by
    rcases le_total 0 w.re with h | h
    · have h7 : ‖a - Z‖ ≤ ‖a + Z‖ := h3 ▸ le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg hκ.le h))
      rw [abs_of_nonneg h, mul_left_comm, ← h3]
      nlinarith
    · have h7 : ‖a - Z‖ = Real.exp (κ * -w.re) * ‖a + Z‖ := by
        rw [h3, ← mul_assoc, ← Real.exp_add]
        simp
      have h8 : ‖a + Z‖ ≤ ‖a - Z‖ := h7 ▸ le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg hκ.le (neg_nonneg.2 h)))
      rw [abs_of_nonpos h, ← mul_assoc, ← h7]
      nlinarith
  rw [h5]
  calc κ * a / 2 = κ / (2 * a) * a ^ 2 := by field_simp
    _ ≤ κ / (2 * a) * (Real.exp (κ * |w.re|) * (‖a + Z‖ * ‖a - Z‖)) := by gcongr
    _ = _ := by ring

/-- A function on the strip that is bounded at both ends is bounded. -/
theorem exists_norm_le_of_isEndBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℂ → E} (hg : ContinuousOn g endStrip) (h : IsEndBounded 1 g) (h' : IsEndBounded (-1) g) :
    ∃ C : ℝ, ∀ w ∈ endStrip, ‖g w‖ ≤ C := by
  have key {σ : ℝ} (h : IsEndBounded σ g) :
      ∃ C R : ℝ, ∀ w ∈ endStrip, R ≤ σ * w.re → ‖g (halfLog ((0 : ℝ) + Complex.exp w))‖ ≤ C := by
    obtain ⟨R, hR⟩ := h
    obtain ⟨C, -, hC⟩ := hR.exists_norm_le
    refine ⟨C, R + 1, fun w hw hr => ?_⟩
    rw [Complex.ofReal_zero, zero_add, halfLog_exp hw.1 hw.2]
    exact hC () w ⟨hw, (lt_add_one R).trans_le hr⟩
  have hL : ContinuousOn halfLog (upperHalf \ {0}) := fun z hz =>
    (LongAxisCapping.contDiffAt_halfLog hz.1 hz.2).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := exists_norm_le_of_ends (x := fun _ : Fin 1 => 0) (f := fun z => g (halfLog z))
    (puncturedHalf_zero ▸ hg.comp hL fun z hz => halfLog_mem_endStrip hz.1) fun e => by
      cases e
      exacts [key h, key h']
  refine ⟨C, fun w hw => ?_⟩
  have := hC _ (puncturedHalf_zero ▸ mapsTo_exp_sdiff hw)
  rwa [halfLog_exp hw.1 hw.2] at this

/-- The bounded solutions of the linearised equation of a map with one finite puncture. -/
def FramedTarget.boundedSolutions (T : FramedTarget) (u : ℂ → Phase) : Submodule ℝ (ℂ → Vec) where
  carrier := {v | v ∈ T.boundarySections (fun _ : Fin 1 => 0) u ∧
    dbarOperator (fun _ : Fin 1 => 0) (T.potential u) v = 0 ∧
      ∃ C : ℝ, ∀ z ∈ puncturedHalf (fun _ : Fin 1 => 0), ‖v z‖ ≤ C}
  zero_mem' := ⟨Submodule.zero_mem _, by
    have h := dbarOperator_smul (x := fun _ : Fin 1 => 0) (B := T.potential u)
      (contDiffOn_const (c := (0 : Vec))) 0
    simpa using h, 0, by simp⟩
  add_mem' := fun ⟨h1, h2, C, hC⟩ ⟨h1', h2', C', hC'⟩ => ⟨add_mem h1 h1', by
    rw [dbarOperator_add h1.2.1 h1'.2.1, h2, h2', add_zero], C + C', fun z hz =>
      norm_add_le_of_le (hC z hz) (hC' z hz)⟩
  smul_mem' := fun c _ ⟨h1, h2, C, hC⟩ => ⟨Submodule.smul_mem _ c h1, by
    rw [dbarOperator_smul h1.2.1, h2, smul_zero], |c| * C, fun z hz => by
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC z hz) (abs_nonneg c)⟩

namespace FramedTarget.HasEndSpeeds

variable {T : FramedTarget} {u top : ℂ → Phase} {ends : Fin 1 → ℂ → Phase} {L : Set Phase}
  {r : Vec} {κ : Option (Fin 1) → ℝ} (h : T.HasEndSpeeds (fun _ : Fin 1 => 0) u r κ)

include h

/-- Solutions that move along a cylinder at the puncture and have a limit at infinity are
bounded. -/
theorem mem_boundedSolutions {v : ℂ → Vec} (hv : v ∈ T.boundarySections (fun _ : Fin 1 => 0) u)
    (h0 : dbarOperator (fun _ : Fin 1 => 0) (T.potential u) v = 0) {r' : Vec}
    (h1 : IsExpDecaying 1 fun w => v (Complex.exp w) - r') {k : ℝ}
    (h2 : IsExpDecaying (-1) fun w => v (Complex.exp w) -
      k • T.radialField (fun _ : Fin 1 => 0) u (Complex.exp w)) : v ∈ T.boundedSolutions u := by
  refine ⟨hv, h0, exists_norm_le_of_ends hv.2.1.continuousOn fun e => ?_⟩
  cases e with
  | none =>
    obtain ⟨C, R, h3⟩ := h1.exists_norm_le
    refine ⟨C + ‖r'‖, R, fun w hw hr => ?_⟩
    rw [endPoint_none]
    linarith [norm_sub_norm_le (v (Complex.exp w)) r', h3 w hw hr]
  | some i =>
    obtain ⟨C, R, h3⟩ := h2.exists_norm_le
    obtain ⟨R', h4⟩ := h.isEndBounded 0
    obtain ⟨C', -, h4⟩ := h4.exists_norm_le
    refine ⟨C + |k| * C', max R (R' + 1), fun w hw hr => ?_⟩
    have h5 := h3 w hw ((le_max_left _ _).trans hr)
    have h6 := h4 () w ⟨hw, (lt_add_one R').trans_le ((le_max_right _ _).trans hr)⟩
    have h7 := norm_sub_norm_le (v (Complex.exp w))
      (k • T.radialField (fun _ : Fin 1 => 0) u (Complex.exp w))
    rw [norm_smul, Real.norm_eq_abs] at h7
    rw [Complex.ofReal_zero, zero_add] at h6
    rw [endPoint, Option.elim_some, Complex.ofReal_zero, zero_add]
    linarith [mul_le_mul_of_nonneg_left h6 (abs_nonneg k)]

variable (hu : IsDisc L T.acs (fun _ : Fin 1 => 0) u top ends) (hT : T.IsComplex)

include hu hT

/-- Velocities of the symmetries of the domain. -/
theorem field_mem {c : ℂ → ℂ} {c' : ℂ → ℂ} (hc : ∀ z, HasDerivAt c (c' z) z)
    (him : ∀ s : ℝ, (c s).im = 0) :
    T.field (fun _ : Fin 1 => 0) u (fun z => fderivWithin ℝ u upperHalf z (c z)) ∈
        T.boundarySections (fun _ : Fin 1 => 0) u ∧
      dbarOperator (fun _ : Fin 1 => 0) (T.potential u) (T.field (fun _ : Fin 1 => 0) u
        fun z => fderivWithin ℝ u upperHalf z (c z)) = 0 := by
  have hcs : Differentiable ℂ c := fun z => (hc z).differentiableAt
  refine ⟨field_mem_boundarySections hu hT ((contDiffOn_fderivWithin hu.contDiffOn).clm_apply
    (hcs.contDiff.restrict_scalars ℝ).contDiffOn) fun s hs => h.fderivWithin_mem hs (him s),
      funext fun z => ?_⟩
  by_cases hz : z ∈ puncturedHalf fun _ : Fin 1 => 0
  exacts [hu.dbarOperator_velocity hT hz (hc z), if_neg hz]

/-- Scaling of the domain is a bounded solution. -/
theorem scalingField_mem : T.scalingField (fun _ : Fin 1 => 0) u ∈ T.boundedSolutions u := by
  obtain ⟨h1, h2⟩ := h.field_mem hu hT hasDerivAt_id fun s => Complex.ofReal_im s
  have h3 := h.decay 0
  simp only [Complex.ofReal_zero, zero_add, sub_zero] at h3
  exact h.mem_boundedSolutions h1 h2 h.decay_top h3

/-- Solutions are bounded up to a translation of the domain. -/
theorem exists_sub_mem {v : ℂ → Vec} (hv : T.IsSolution (fun _ : Fin 1 => 0) u r v) :
    ∃ c : ℝ, v - c • T.translationField (fun _ : Fin 1 => 0) u ∈ T.boundedSolutions u := by
  have hx : Function.Injective fun _ : Fin 1 => (0 : ℝ) := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨hve, c, hc⟩ := hv
  have hvm : v ∈ T.boundarySections (fun _ : Fin 1 => 0) u := by
    rw [← sub_add_cancel v (∑ j, c j • T.endVariation (fun _ : Fin 1 => 0) u j)]
    exact add_mem ⟨hc.1, hc.2.1, hc.2.2.1⟩ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (h.endVariation_mem hu hT j))
  obtain ⟨-, hcs, -, hce, a, hct⟩ := hc
  rw [sum_eq_endCombination] at hcs hce hct
  set a₀ : Fin 1 → ℝ := fun i => c (finProdFinEquiv (i, 0))
  set a₁ : Fin 1 → ℝ := fun i => c (finProdFinEquiv (i, 1))
  obtain ⟨hτ, hτe⟩ : T.translationField (fun _ : Fin 1 => 0) u ∈
      T.boundarySections (fun _ : Fin 1 => 0) u ∧ dbarOperator (fun _ : Fin 1 => 0) (T.potential u)
        (T.translationField (fun _ : Fin 1 => 0) u) = 0 :=
    h.field_mem hu hT (fun z => hasDerivAt_const z (1 : ℂ)) fun _ => rfl
  refine ⟨a₁ 0, h.mem_boundedSolutions (sub_mem hvm (Submodule.smul_mem _ _ hτ)) ?_ (r' := a • r) ?_
    (k := a₀ 0) ?_⟩
  · rw [sub_eq_add_neg, ← neg_smul, dbarOperator_add hvm.2.1 (Submodule.smul_mem _ _ hτ).2.1,
      dbarOperator_smul hτ.2.1, hve, hτe, smul_zero, add_zero]
  · obtain ⟨R, hR⟩ := exists_endCombination_eq_zero (T := T) (u := u) hx a₀ a₁
    obtain ⟨R', hR'⟩ := exists_contDiffOn_top hcs
    have h1 : (fun w => (v - T.endCombination u _ a₀ a₁) (Complex.exp w) - a • r) ∈
      decayingSpace 1 := ⟨hct, R', hR'.sub contDiffOn_const⟩
    refine (sub_mem h1 (Submodule.smul_mem _ (a₁ 0)
      (h.translation_mem_decayingSpace_top hu hT))).1.congr (R := R) fun w _ hw => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, hR w hw, sub_zero]
    abel
  · obtain ⟨R, hR⟩ := exists_endCombination_eq (T := T) (u := u) hx a₀ a₁ 0
    refine (hce (0 : Fin 1)).congr (R := R) fun w _ hw => ?_
    have h1 := hR w hw
    simp only [Complex.ofReal_zero, zero_add] at h1
    change _ = (v - T.endCombination u _ a₀ a₁) ((0 : ℝ) + Complex.exp w)
    rw [Complex.ofReal_zero, zero_add, Pi.sub_apply, Pi.sub_apply, h1, Pi.smul_apply]
    abel

end FramedTarget.HasEndSpeeds

namespace LineFamily

variable {F : LineFamily} {r b ϱ a ε : ℝ} {h : ℝ → ℝ} {J : Phase → Phase →L[ℝ] Phase}
  {u : ℂ → Phase} {G : ℂ → ℂ} {K : SpaceKnot} {p : Space} {x y : LinkChord K p}

theorem IsFold.exists_coordinate (hF : F.IsFold (conormalCone K ∪ fibreCone p) r b ϱ a ε h)
    (ha : 0 < a) (hp : ∀ s, K 0 s ≠ p) (hJ : IsCylindrical J) (hs : F.IsSplit J r b)
    (hG : F.IsOverLens r b ϱ a u G)
    (hu : IsDisc (conormalCone K ∪ fibreCone p) J (fun _ : Fin 1 => 0) u (x.cylinder false)
      fun _ => y.cylinder false) {v : ℂ → Vec} (hv : v ∈ (linkTarget K p J).boundedSolutions u) :
    ∃ α : ℝ, (∀ w ∈ endStrip, (F.gauge (linkTarget K p J) ((lensMap ϱ a w, 0), (G w).im)).inverse
        (v (Complex.exp w)) 0 = α * deriv (lensMap ϱ a) w) ∧
      (α = 0 → ∃ β : ℝ, v = β • (linkTarget K p J).radialField (fun _ : Fin 1 => 0) u) := by
  obtain ⟨⟨hv0, hvs, hvb⟩, hve, C₂, h2⟩ := hv
  have hT : (linkTarget K p J).IsComplex := isComplex_linkTarget hJ
  have hi : (linkTarget K p J).IsInvariant := isInvariant_linkTarget hJ
  have haϱ := hF.lt.trans hF.lt_radius
  have hF' := hF.toIsContact
  let A (w : ℂ) : Vec →L[ℝ] Vec := F.gauge (linkTarget K p J) ((lensMap ϱ a w, 0), (G w).im)
  have hAi {w : ℂ} (hw : w ∈ endStrip) : (A w).IsInvertible :=
    hF'.isInvertible_gauge hT (hF.lensMap_mem_ball ha hw)
  have hinv := hF'.contDiffOn_inverse_gauge hT
  have hAs : ContDiffOn ℝ ∞ (fun w => (A w).inverse) endStrip := hF.contDiffOn_comp ha hG hinv
  have hL : ContDiffOn ℝ ∞ halfLog (upperHalf \ {0}) := fun z hz =>
    (LongAxisCapping.contDiffAt_halfLog hz.1 hz.2).contDiffWithinAt
  let η (z : ℂ) : Vec := (A (halfLog z)).inverse (v z)
  have hηs : ContDiffOn ℝ ∞ η (upperHalf \ {0}) :=
    (hAs.comp hL fun z hz => halfLog_mem_endStrip hz.1).clm_apply (puncturedHalf_zero ▸ hvs)
  have hηe {w : ℂ} (hw : w ∈ endStrip) : η (Complex.exp w) = (A w).inverse (v (Complex.exp w)) := by
    simp only [η, halfLog_exp hw.1 hw.2]
  have hvη : F.lensField (linkTarget K p J) ϱ a G η = v := by
    ext1 z
    by_cases hz : z ∈ puncturedHalf fun _ : Fin 1 => 0
    · rw [lensField, if_pos hz]
      exact (hAi (halfLog_mem_endStrip hz.1)).self_apply_inverse (v z)
    · rw [lensField, if_neg hz, hv0 z hz]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ w ∈ endStrip, ‖η (Complex.exp w)‖ ≤ C := by
    obtain ⟨C₁, h1⟩ := exists_norm_le_of_isEndBounded hAs.continuousOn
      (hF.isEndBounded_comp ha hG (.inl rfl) (x.isCylinderMap false) hu.asymptotic_top hinv)
      (hF.isEndBounded_comp ha hG (.inr rfl) (y.isCylinderMap false)
        (by simpa using hu.asymptotic 0) hinv)
    refine ⟨C₁ * C₂, fun w hw => ?_⟩
    rw [hηe hw]
    exact ((A w).inverse.le_opNorm _).trans (mul_le_mul (h1 w hw)
      (h2 _ (puncturedHalf_zero ▸ mapsTo_exp_sdiff hw)) (norm_nonneg _)
        ((norm_nonneg _).trans (h1 w hw)))
  have hd {z : ℂ} (hz : z ∈ upperHalf) (hz0 : z ≠ 0) : DifferentiableWithinAt ℝ η upperHalf z :=
    ((hηs z ⟨hz, hz0⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hz0))
  have hηi {z : ℂ} (hz : z ∈ upperHalf) (hz0 : z ≠ 0) (i : Fin 3) (v : ℂ) :
      fderivWithin ℝ (fun z => η z i) upperHalf z v = fderivWithin ℝ η upperHalf z v i := by
    rw [((hasFDerivWithinAt_pi'.1 (hd hz hz0).hasFDerivWithinAt) i).fderivWithin
      (uniqueDiffOn_upperHalf z hz)]
    rfl
  -- the equation
  have heq {z : ℂ} (hz : z ∈ upperHalf) (hz0 : z ≠ 0) : fderivWithin ℝ η upperHalf z 1 +
      Complex.I • fderivWithin ℝ η upperHalf z Complex.I =
        Pi.single 2 (F.density (lensMap ϱ a (halfLog z)).re *
          conj (deriv (lensMap ϱ a) (halfLog z) * z⁻¹) * η z 0) := by
    have hz' : z ∈ puncturedHalf fun _ : Fin 1 => 0 := puncturedHalf_zero ▸ ⟨hz, hz0⟩
    have h1 := hF.dbarOperator_lensField ha hT hi hJ hs hG hu hz' (hd hz hz0)
    rw [hvη, hve, Pi.zero_apply] at h1
    exact sub_eq_zero.1
      ((hAi (halfLog_mem_endStrip hz)).injective (h1.symm.trans (map_zero _).symm))
  have hbd (s : ℝ) (hs0 : s ≠ 0) := (hF.lensField_mem_range_iff (η := η) ha hp hJ hG hu hs0).1
    (by rw [hvη]; exact hvb s fun _ => hs0)
  have heqi {z : ℂ} (hz : z ∈ upperHalf) (hz0 : z ≠ 0) (i : Fin 3) (h : i = 2 → η z 0 = 0) :
      fderivWithin ℝ (fun z => η z i) upperHalf z 1 +
        Complex.I * fderivWithin ℝ (fun z => η z i) upperHalf z Complex.I = 0 := by
    rw [hηi hz hz0, hηi hz hz0]
    refine (congrFun (heq hz hz0) i).trans ?_
    by_cases h2 : i = 2
    · rw [h h2, mul_zero, Pi.single_zero, Pi.zero_apply]
    · exact Pi.single_eq_of_ne h2 _
  -- the first coordinate
  have hκ : 0 < Real.arcsin (a / ϱ) / Real.pi := div_pos (arcsin_mem_Ioo ha haϱ).1 Real.pi_pos
  have hκ1 : Real.arcsin (a / ϱ) / Real.pi < 1 := by
    rw [div_lt_one Real.pi_pos]
    linarith [(arcsin_mem_Ioo ha haϱ).2, Real.pi_pos]
  obtain ⟨⟨O, hO, hOs, hOd⟩, -, -, -, hl0, -⟩ := lensMap_spec ha haϱ
  obtain ⟨α, hα⟩ := exists_eq_mul_of_edges (f := fun z => η z 0) (m := deriv (lensMap ϱ a))
    (contDiffOn_pi.1 hηs 0) (fun z hz hz0 => heqi hz hz0 0 (by simp)) (fun w hw =>
      ⟨((hOd.deriv hO).differentiableAt (hO.mem_nhds (hOs hw))), hl0 w hw⟩)
      (fun s hs0 => (hbd s hs0).1) (C := C / (Real.arcsin (a / ϱ) / Real.pi * a / 2)) hκ1
        fun w hw => by
          have h1 := (norm_le_pi_norm (η (Complex.exp w)) 0).trans (hC w hw)
          rw [mul_assoc]
          refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (le_norm_deriv_lensMap ha haϱ hw)
            (div_nonneg ((norm_nonneg _).trans h1) (by positivity))))
          rw [div_mul_cancel₀ _ (by positivity)]
  refine ⟨α, fun w hw => by rw [← hα w hw, hηe hw], ?_⟩
  rintro rfl
  -- the second coordinate
  have hε := abs_le.1 hF.abs_eq_one.le
  set κ := 1 / 2 - ε / 4 with hκd
  obtain ⟨γ, hγ⟩ := exists_eq_mul_of_edges (f := fun z => η z 1) (m := fun w => Complex.exp (κ * w))
    (contDiffOn_pi.1 hηs 1) (fun z hz hz0 => heqi hz hz0 1 (by simp)) (fun w hw =>
      ⟨by fun_prop, Complex.exp_ne_zero _⟩) (fun s hs0 => (hbd s hs0).2.1) (C := C) (κ := κ)
        (by linarith) fun w hw => by
          have h1 := (norm_le_pi_norm (η (Complex.exp w)) 1).trans (hC w hw)
          have h2 : 0 ≤ κ * |w.re| + κ * w.re := by nlinarith [neg_abs_le w.re]
          have h3 : Real.exp (κ * |w.re|) * ‖Complex.exp (κ * w)‖ =
              Real.exp (κ * |w.re| + κ * w.re) := by
            rw [Complex.norm_exp, Real.exp_add]
            simp
          rw [mul_assoc, h3]
          exact h1.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h1) (Real.one_le_exp h2))
  have hγ0 : γ = 0 := by
    by_contra hne
    have hpos : 0 < |γ| * κ := mul_pos (abs_pos.2 hne) (by linarith)
    set X := (|C| + 1) / (|γ| * κ)
    have hw : (X : ℂ) ∈ endStrip := by simp [endStrip, Real.pi_pos.le]
    have h1 := (norm_le_pi_norm (η (Complex.exp X)) 1).trans (hC X hw)
    rw [hγ X hw, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : |γ| * (κ * X) ≤ C := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)) h1
      simpa using (Real.add_one_le_exp (κ * X)).trans' (by linarith)
    rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne'] at h2
    linarith [le_abs_self C]
  -- the third coordinate
  have h00 {z : ℂ} (hz : z ∈ upperHalf) (hz0 : z ≠ 0) : η z 0 = 0 := by
    have := hα _ (halfLog_mem_endStrip hz)
    rwa [exp_halfLog hz hz0, Complex.ofReal_zero, zero_mul] at this
  obtain ⟨β, hβ⟩ := exists_eq_mul_of_edges (f := fun z => η z 2) (m := fun w => 1)
    (contDiffOn_pi.1 hηs 2) (fun z hz hz0 => heqi hz hz0 2 fun _ => h00 hz hz0) (fun w hw =>
      ⟨by fun_prop, one_ne_zero⟩) (fun s hs0 => by simpa using (hbd s hs0).2.2) (C := C)
        (κ := 0) one_pos fun w hw => by
          simpa using (norm_le_pi_norm (η (Complex.exp w)) 2).trans (hC w hw)
  refine ⟨β, funext fun z => ?_⟩
  by_cases hz : z ∈ puncturedHalf fun _ : Fin 1 => 0
  · have hz0 : z ≠ 0 := by simpa using hz.2 0
    have hw := halfLog_mem_endStrip hz.1
    have h1 : η z = β • (Pi.single 2 1 : Vec) := by
      have h2 := hγ _ hw
      have h3 := hβ _ hw
      rw [exp_halfLog hz.1 hz0] at h2 h3
      ext i
      fin_cases i
      · simpa using h00 hz.1 hz0
      · simpa [hγ0] using h2
      · simpa using h3
    rw [← hvη, Pi.smul_apply, ← hF.lensField_single ha hJ hG, lensField, if_pos hz, lensField,
      if_pos hz, h1, map_smul]
  · rw [hv0 z hz, Pi.smul_apply, FramedTarget.radialField, FramedTarget.field, if_neg hz,
      smul_zero]

section Fields

variable (hF : F.IsFold (conormalCone K ∪ fibreCone p) r b ϱ a ε h) (ha : 0 < a)
  (hp : ∀ s, K 0 s ≠ p) (hJ : IsCylindrical J) (hG : F.IsOverLens r b ϱ a u G)
  (hu : IsDisc (conormalCone K ∪ fibreCone p) J (fun _ : Fin 1 => 0) u (x.cylinder false)
    fun _ => y.cylinder false)

include hF ha hJ hG

/-- The first coordinate of the velocity of scaling. -/
theorem IsFold.inverse_gauge_scalingField {w : ℂ} (hw : w ∈ endStrip) :
    (F.gauge (linkTarget K p J) ((lensMap ϱ a w, 0), (G w).im)).inverse
      ((linkTarget K p J).scalingField (fun _ : Fin 1 => 0) u (Complex.exp w)) 0 =
        deriv (lensMap ϱ a) w := by
  have hT : (linkTarget K p J).IsComplex := isComplex_linkTarget hJ
  have hb := hF.lensMap_mem_ball ha hw
  have hF' := hF.toIsContact
  have hl := (lensMap_relations ha (hF.lt.trans hF.lt_radius) hw).1.differentiableAt.hasDerivAt
  have hq : HasFDerivWithinAt (fun w => ((lensMap ϱ a w, (0 : ℂ)), G w)) _ endStrip w :=
    ((hl.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt.prodMk
      (hasFDerivWithinAt_const (0 : ℂ) w endStrip)).prodMk
        ((hG.contDiffOn w hw).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hc := ((hF'.contDiffOn_chart.contDiffAt (x := ((lensMap ϱ a w, 0), G w))
    ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hb, mem_univ _⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasFDerivWithinAt w hq
  have hc' : HasFDerivWithinAt (fun w => u ((0 : ℝ) + Complex.exp w)) _ endStrip w :=
    hc.congr (fun w hw => by rw [Complex.ofReal_zero, zero_add, hG.eq_chart w hw]; rfl)
      (by rw [Complex.ofReal_zero, zero_add, hG.eq_chart w hw]; rfl)
  have h1 := fderivWithin_comp_exp hw hc'.differentiableWithinAt 1
  rw [hc'.fderivWithin (uniqueDiffOn_endStrip w hw), Complex.ofReal_zero, zero_add, mul_one] at h1
  rw [FramedTarget.scalingField, FramedTarget.field,
    if_pos (puncturedHalf_zero ▸ mapsTo_exp_sdiff hw), ← h1, ContinuousLinearMap.comp_apply,
    hF'.fderiv_chart_eq_frame hb, hG.eq_chart w hw, chart]
  dsimp only
  rw [hF'.inverse_frame hT (isInvariant_linkTarget hJ) hb (Real.exp_pos _),
    (hF'.isInvertible_gauge hT hb).inverse_apply_self]
  simp [toFrame]

include hu in
/-- **The velocities of the symmetries** are independent. -/
theorem IsFold.linearIndependent_symmetryFields :
    LinearIndependent ℝ ((linkTarget K p J).symmetryFields (fun _ : Fin 1 => 0) u) := by
  have hT : (linkTarget K p J).IsComplex := isComplex_linkTarget hJ
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  set τ := (linkTarget K p J).translationField (fun _ : Fin 1 => 0) u with hτ
  have hτσ : (linkTarget K p J).scalingField (fun _ : Fin 1 => 0) u = fun z => z • τ z :=
    hu.field_fderivWithin hT _
  obtain ⟨-, -, -, -, hl, -⟩ := lensMap_spec ha (hF.lt.trans hF.lt_radius)
  have key (t : ℝ) : g 0 + g 1 * Real.exp t = 0 ∧ g 2 = 0 := by
    have hw : (t : ℂ) ∈ endStrip := by simp [endStrip, Real.pi_pos.le]
    have hA := hF.toIsContact.isInvertible_gauge hT (hF.lensMap_mem_ball ha hw) (y := (G t).im)
    set A := F.gauge (linkTarget K p J) ((lensMap ϱ a t, 0), (G t).im)
    have h1 := hF.inverse_gauge_scalingField ha hJ hG hw
    have h2 := hF.lensField_single ha hJ hG (z := Complex.exp t)
    rw [lensField_exp hw] at h2
    have h3 : (∑ i, g i • (linkTarget K p J).symmetryFields (fun _ : Fin 1 => 0) u i)
      (Complex.exp t) = 0 := congrFun hg _
    have h4 (v : Vec) : Complex.exp t • v = Real.exp t • v := by
      rw [← Complex.ofReal_exp]
      rfl
    simp only [hτσ, h4, map_smul, Pi.smul_apply] at h1
    have h5 : A.inverse (τ (Complex.exp t)) 0 ≠ 0 := fun h5 => hl t hw (by rw [← h1, h5, smul_zero])
    have h6 : (g 0 + g 1 * Real.exp t) • A.inverse (τ (Complex.exp t)) +
        g 2 • (Pi.single 2 1 : Vec) = 0 := by
      rw [← hA.inverse_apply_self (Pi.single 2 1), h2, ← map_smul, ← map_smul, ← map_add,
        ← map_zero A.inverse, ← h3]
      simp only [Fin.sum_univ_three, FramedTarget.symmetryFields, Matrix.cons_val, hτσ,
        Pi.add_apply, Pi.smul_apply, h4, add_smul, mul_smul]
      rfl
    have h7 := congrFun h6 0
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_of_ne (by simp), smul_zero,
      add_zero, Pi.zero_apply, smul_eq_zero_iff_left h5] at h7
    refine ⟨h7, ?_⟩
    have h8 := congrFun h6 2
    simpa [h7] using h8
  have h1 := (key 0).1
  have h2 := (key (Real.log 2)).1
  rw [Real.exp_zero] at h1
  rw [Real.exp_log two_pos] at h2
  have h3 : g 1 = 0 := by linarith
  intro i
  fin_cases i
  exacts [by simpa [h3] using h1, h3, (key 0).2]

include hu hp in
/-- **The solutions of the linearised equation of the strip at a fold** are the velocities of the
symmetries. -/
theorem IsFold.mem_span_of_isSolution (hs : F.IsSplit J r b) {v : ℂ → Vec}
    (hv : (linkTarget K p J).IsSolution (fun _ : Fin 1 => 0) u (x.radial J) v) :
    v ∈ Submodule.span ℝ (range ((linkTarget K p J).symmetryFields (fun _ : Fin 1 => 0) u)) := by
  have hT : (linkTarget K p J).IsComplex := isComplex_linkTarget hJ
  have hE := IsDisc.hasEndSpeeds (T := linkTarget K p J) hu hT
    (IsDisc.hasInvariantEnds (T := linkTarget K p J) (b := fun _ => false) hu rfl hJ subset_rfl
      (fun _ _ => rfl) hp)
  have hσ := hE.scalingField_mem hu hT
  obtain ⟨c, hv⟩ := hE.exists_sub_mem hu hT hv
  obtain ⟨α, hα, -⟩ := hF.exists_coordinate ha hp hJ hs hG hu hv
  obtain ⟨α', hα', h0⟩ :=
    hF.exists_coordinate ha hp hJ hs hG hu (sub_mem hv (Submodule.smul_mem _ α hσ))
  have hw : (0 : ℂ) ∈ endStrip := by simp [endStrip, Real.pi_pos.le]
  have h1 := hα' 0 hw
  rw [Pi.sub_apply, map_sub, Pi.sub_apply, hα 0 hw, Pi.smul_apply, map_smul, Pi.smul_apply,
    hF.inverse_gauge_scalingField ha hJ hG hw, Complex.real_smul, sub_self, eq_comm, mul_eq_zero,
    Complex.ofReal_eq_zero] at h1
  obtain ⟨-, -, -, -, hl, -⟩ := lensMap_spec ha (hF.lt.trans hF.lt_radius)
  obtain ⟨β, hβ⟩ := h0 (h1.resolve_right (hl 0 hw))
  have h2 : v = c • (linkTarget K p J).translationField (fun _ : Fin 1 => 0) u +
      α • (linkTarget K p J).scalingField (fun _ : Fin 1 => 0) u +
        β • (linkTarget K p J).radialField (fun _ : Fin 1 => 0) u := by
    rw [← hβ]
    abel
  have hmem (i : Fin 3) := Submodule.subset_span (R := ℝ)
    (mem_range_self (f := (linkTarget K p J).symmetryFields (fun _ : Fin 1 => 0) u) i)
  rw [h2]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (hmem 0)) (Submodule.smul_mem _ _ (hmem 1)))
    (Submodule.smul_mem _ _ (hmem 2))

end Fields

end LineFamily

end KnotContact

end
