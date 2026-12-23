/-
An auxiliary pair of disjoint curve families for a bordered diagram of the torus.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.PunctureChart
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.SmoothedArcs
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists

/-!
# The auxiliary pair

Outside a small disc about the puncture the α-curves are those of one disjoint family, the
α-circles with the smoothed arcs.  The upper family gets, besides the β-circles, the circle of
radius `3/4` about the puncture, where the rays then end at crossings.

## Main definitions

* `FloerTheory.BorderedUniqueness.NiceCode.rim`: the circle of radius `3/4`.
* `FloerTheory.BorderedUniqueness.NiceCode.IsAuxPair`: what is used of the pair.

## Main results

* `FloerTheory.BorderedUniqueness.NiceCode.exists_auxPair`: the pair exists.
-/

open Set Filter Topology Metric HeegaardFloer BorderedFloer BorderedFloer.AnalyticDiagramTest
  BorderedFloer.Gluing
open FloerAnalysis FloerAnalysis.Cells
open scoped Real ComplexConjugate Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.NiceCode

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The circle of radius `3/4` about the puncture. -/
def rim : Set H.Surface := H.endChart.symm '' sphere 0 (3 / 4)

/-- The pair agrees with the diagram off the disc of radius `1/4`, with the rim added to the upper
curves. -/
structure IsAuxPair {d : ℕ} (P : CurvePair H.Surface d) : Prop where
  /-- The upper curves are the β-circles and the rim. -/
  union_true : P.union true = H.betaSet ∪ rim H
  /-- Off the disc of radius `1/4` the lower curves are the α-curves. -/
  union_false_iff : ∀ x ∉ disc H (1 / 4), x ∈ P.union false ↔ x ∈ H.alphaSet

/-- A round circle about the puncture is a smoothly embedded circle. -/
theorem exists_roundCircle {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∃ c : Circle → H.Surface, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
      range c = H.endChart.symm '' sphere 0 ρ := by
  have := SmoothEmbedding.isManifold_real H.Surface
  have hn : ∀ t, ‖polar ρ t‖ < 1 := fun t => (norm_polar hρ.1.le t).trans_lt hρ.2
  refine (exists_circle_of_period (E := ℂ) (g := fun t => H.endChart.symm (polar ρ t))
    Real.two_pi_pos (fun t _ => ?_) ?_ fun s hs t ht he => ?_).imp fun c hc =>
      ⟨hc.1, hc.2.trans (subset_antisymm ?_ ?_)⟩
  · have hc : HasDerivAt (fun u : ℝ => polar ρ u)
        ((ρ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)) t := by
      simpa [polar] using
        ((((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).cexp.const_mul (ρ : ℂ))
    exact symm_regular H
      ((contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)).contDiffAt)
      (Surface.CircleImmersion.mfderiv_ne_zero_of_hasDerivAt hc
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.1.ne')
          (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero))) (hn t)
  · exact Eventually.of_forall fun t => congrArg H.endChart.symm (by
      simpa using polar_add_int ρ t 1)
  · obtain ⟨-, n, hn'⟩ := (polar_eq_iff hρ.1 hρ.1).1 (H.endChart.symm.injOn
      (mem_endChart_target H (hn s)) (mem_endChart_target H (hn t)) he)
    obtain rfl : n = 0 := by
      have h2 : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := by
        constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, Real.pi_pos]
      have h3 : (-1 : ℤ) < n := by exact_mod_cast h2.1
      have h4 : n < (1 : ℤ) := by exact_mod_cast h2.2
      omega
    simpa using hn'
  · rintro _ ⟨t, -, rfl⟩
    exact ⟨_, mem_sphere_zero_iff_norm.2 (norm_polar hρ.1.le t), rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨toIcoMod Real.two_pi_pos 0 z.arg,
      by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 z.arg, ?_⟩
    show H.endChart.symm (polar ρ (toIcoMod Real.two_pi_pos 0 z.arg)) = _
    rw [toIcoMod, zsmul_eq_mul, sub_eq_add_neg,
      show -((toIcoDiv Real.two_pi_pos 0 z.arg : ℝ) * (2 * π)) =
        ((-toIcoDiv Real.two_pi_pos 0 z.arg : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      polar_add_int, ← hz, polar_norm_arg]

/-- The velocity of a circle in the chart at the puncture. -/
theorem exists_endVelocity (H : AnalyticBorderedDiagram torusCircle) {x : H.Surface}
    (hx : x ∈ H.endChart.source) :
    ∃ L : ℂ →L[ℝ] ℂ, 0 < area L ∧ ∀ (c : Circle → H.Surface) (s : Circle),
      ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s → c s = x →
      HasDerivAt (fun θ : ℝ => H.endChart (c (s * Circle.exp θ))) (L (velocity c s)) 0 := by
  obtain ⟨L, hL, hLpos⟩ := isPositive_endChart H x hx
  refine ⟨L, hLpos, fun c s hc hcs => ?_⟩
  have hd : HasDerivAt (fun θ : ℝ => chartAt ℂ x (c (s * Circle.exp θ))) (velocity c s) 0 :=
    hcs ▸ Gluing.hasDerivAt_velocity hc
  have h0 : chartAt ℂ x x = chartAt ℂ x (c (s * Circle.exp 0)) := by simp [hcs]
  refine (hL.comp_hasDerivAt_of_eq (0 : ℝ) hd h0).congr_of_eventuallyEq ?_
  have hcont : Tendsto (fun θ : ℝ => c (s * Circle.exp θ)) (𝓝 0) (𝓝 x) := by
    rw [← hcs]
    exact hc.continuousAt.tendsto.comp
      ((continuous_const.mul Circle.exp.continuous).tendsto' 0 s (by simp))
  filter_upwards [hcont.eventually
    ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))] with θ hθ
  simp only [Function.comp_apply]
  rw [(chartAt ℂ x).left_inv hθ]

/-- A circle along a ray crosses a round circle transversely. -/
theorem crosses_round (H : AnalyticBorderedDiagram torusCircle) {c C : Circle → H.Surface}
    {s t : Circle} {ρ θ₀ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hC : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ C)
    (hCr : range C = H.endChart.symm '' sphere 0 ρ) (h : c s = C t)
    (hcs : c s = H.endChart.symm (polar ρ θ₀))
    (hray : ∀ᶠ w in 𝓝 s, ∃ r : ℝ, c w = H.endChart.symm (polar r θ₀) ∧ ‖polar r θ₀‖ < 1) :
    (conj (velocity c s) * velocity C t).im ≠ 0 := by
  have hn : ‖polar ρ θ₀‖ < 1 := (norm_polar hρ.1.le θ₀).trans_lt hρ.2
  obtain ⟨L, hLpos, hL⟩ :=
    exists_endVelocity H (hcs ▸ H.endChart.map_target (mem_endChart_target H hn) : c s ∈ _)
  have h1 := hL c s (hc.contMDiff s) rfl
  have h2 := hL C t (hC.contMDiff t) h.symm
  set u := polar 1 θ₀ with hu
  set a := L (velocity c s) with ha
  set b := L (velocity C t) with hb
  have hto : ∀ w : Circle, Tendsto (fun θ : ℝ => w * Circle.exp θ) (𝓝 0) (𝓝 w) := fun w =>
    (continuous_const.mul Circle.exp.continuous).tendsto' 0 w (by simp)
  have hau : (conj u * a).im = 0 := by
    have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.const_mul (conj u))
    refine hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(hto s).eventually hray] with θ ⟨r, hr, hr1⟩
    simp only [Function.comp_apply, Complex.imCLM_apply]
    rw [hr, H.endChart.right_inv (mem_endChart_target H hr1), hu, polar, polar,
      Complex.ofReal_one, one_mul, mul_left_comm, ← Complex.normSq_eq_conj_mul_self]
    simp
  have hbu : (conj u * b).re = 0 := by
    have hval : H.endChart (C (t * Circle.exp 0)) = polar ρ θ₀ := by
      rw [Circle.exp_zero, mul_one, ← h, hcs, H.endChart.right_inv (mem_endChart_target H hn)]
    have hd := h2.norm_sq
    rw [hval] at hd
    have hconst : HasDerivAt (fun θ : ℝ => ‖H.endChart (C (t * Circle.exp θ))‖ ^ 2) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (ρ ^ 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun θ => ?_)
      obtain ⟨z, hz, hze⟩ := hCr.subset (mem_range_self (t * Circle.exp θ))
      rw [mem_sphere_zero_iff_norm] at hz
      simp only
      rw [← hze, H.endChart.right_inv (mem_endChart_target H (hz.trans_lt hρ.2)), hz]
    have h0 := hd.unique hconst
    rw [Complex.inner] at h0
    have hp : conj (polar ρ θ₀) = (ρ : ℂ) * conj u := by
      simp [hu, polar]
    rw [mul_comm, hp, mul_left_comm, Complex.re_ofReal_mul, mul_comm b] at h0
    simpa [hρ.1.ne'] using h0
  have hne : ∀ {v : ℂ}, v ≠ 0 → L v ≠ 0 := fun {v} hv h0 => by
    have e1 := im_conj_mul_map L v (Complex.I * v)
    rw [h0, map_zero, zero_mul, Complex.zero_im, mul_left_comm,
      ← Complex.normSq_eq_conj_mul_self] at e1
    simp [hLpos.ne', hv] at e1
  have ha0 := hne (DomainFiniteness.velocity_ne_zero hc s)
  have hb0 := hne (DomainFiniteness.velocity_ne_zero hC t)
  intro h0
  have hab : (conj a * b).im = 0 := by rw [ha, hb, im_conj_mul_map, h0, mul_zero]
  have hu1 : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, norm_polar zero_le_one]; simp
  have key : conj a * b = conj (conj u * a) * (conj u * b) := by
    rw [map_mul, Complex.conj_conj]
    linear_combination -(conj a * b) * hu1
  rw [key, Complex.mul_im, Complex.conj_re, Complex.conj_im, hau, hbu] at hab
  simp only [neg_zero, zero_mul, add_zero, mul_eq_zero] at hab
  rcases hab with hab | hab
  · exact ha0 ((mul_eq_zero.1 (Complex.ext hab hau : conj u * a = 0)).resolve_left
      (by simp [hu, polar]))
  · exact hb0 ((mul_eq_zero.1 (Complex.ext hbu hab : conj u * b = 0)).resolve_left
      (by simp [hu, polar]))

/-- **The auxiliary pair exists.** -/
theorem exists_auxPair (H : AnalyticBorderedDiagram torusCircle) :
    ∃ P : CurvePair H.Surface (H.alphaCount + 2), IsAuxPair H P := by
  obtain ⟨c, hc, hcsmall, hciff⟩ := exists_smoothedArcs H
  obtain ⟨C, hC, hCr⟩ := exists_roundCircle H (ρ := 3 / 4) (by norm_num)
  obtain ⟨D, hD, hDr⟩ := exists_roundCircle H (ρ := 1 / 32) (by norm_num)
  set A : Fin H.alphaCount ⊕ Fin 2 → Circle → H.Surface := Sum.elim H.alpha ![c, D] with hA
  set B : Fin (1 + H.alphaCount) ⊕ Fin 1 → Circle → H.Surface :=
    Sum.elim H.beta fun _ => C with hB
  let eA : Fin (H.alphaCount + 2) ≃ Fin H.alphaCount ⊕ Fin 2 := finSumFinEquiv.symm
  let eB : Fin (H.alphaCount + 2) ≃ Fin (1 + H.alphaCount) ⊕ Fin 1 :=
    (finCongr (by omega : H.alphaCount + 2 = 1 + H.alphaCount + 1)).trans finSumFinEquiv.symm
  have hαs : ∀ i, Disjoint (range (H.alpha i)) H.endChart.source := fun i => (H.circle_spec.2.1 i).2
  have hβs : ∀ j, Disjoint (range (H.beta j)) H.endChart.source := fun j => (H.circle_spec.1 j).2
  have hCs : range C ⊆ H.endChart.source ∧ range D ⊆ H.endChart.source ∧
      range D ⊆ disc H (1 / 16) := by
    rw [hCr, hDr]
    exact ⟨(image_mono sphere_subset_closedBall).trans (disc_subset_source H (by norm_num)),
      (image_mono sphere_subset_closedBall).trans (disc_subset_source H (by norm_num)),
      image_mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))⟩
  -- where the smoothed arcs meet other things
  have hcα : ∀ i, Disjoint (range (H.alpha i)) (range c) := fun i =>
    disjoint_left.2 fun x hx hx' => by
    have hns : x ∉ H.endChart.source := disjoint_left.1 (hαs i) hx
    obtain ⟨a, ha⟩ := (hciff x fun h => hns (disc_subset_source H (by norm_num) h)).1 hx'
    exact disjoint_left.1 ((H.arc_spec.1 a).2.2.2 i) ha hx
  have hAe : ∀ a, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A a) := by
    rintro (i | j)
    · exact (H.circle_spec.2.1 i).1
    · fin_cases j
      exacts [hc, hD]
  have hBe : ∀ b, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B b) := by
    rintro (j | j)
    exacts [(H.circle_spec.1 j).1, hC]
  have hAd : Pairwise fun a a' => Disjoint (range (A a)) (range (A a')) := by
    have h01 : Disjoint (range c) (range D) := hcsmall.mono_right hCs.2.2
    rintro (i | j) (i' | j') hne
    · exact H.circle_spec.2.2.2 fun e => hne (congrArg _ e)
    · fin_cases j'
      exacts [hcα i, (hαs i).mono_right hCs.2.1]
    · fin_cases j
      exacts [(hcα i').symm, ((hαs i').mono_right hCs.2.1).symm]
    · fin_cases j <;> fin_cases j'
      exacts [absurd rfl hne, h01, h01.symm, absurd rfl hne]
  have hBd : Pairwise fun b b' => Disjoint (range (B b)) (range (B b')) := by
    rintro (j | j) (j' | j') hne
    · exact H.circle_spec.2.2.1 fun e => hne (congrArg _ e)
    · exact (hβs j).mono_right hCs.1
    · exact ((hβs j').mono_right hCs.1).symm
    · exact absurd (congrArg Sum.inr (Subsingleton.elim j j')) hne
  have hcont := hc.isEmbedding.continuous
  have hnear : ∀ {s : Circle}, c s ∉ disc H (1 / 4) → ∃ a, c s ∈ range (H.arc a) ∧
      ∀ᶠ w in 𝓝 s, c w ∈ range (H.arc a) := by
    intro s hs
    obtain ⟨a, ha⟩ := (hciff _ hs).1 (mem_range_self s)
    refine ⟨a, ha, ?_⟩
    have h2 : ∀ a' ≠ a, c s ∉ range (H.arc a') := fun a' hne h => hs <| by
      rw [mem_singleton_iff.1 ((H.arc_spec.2 a' a hne).le ⟨h, ha⟩)]
      exact puncture_mem_disc H (by norm_num)
    have hev : ∀ᶠ w in 𝓝 s, ∀ a' ∈ {a' | a' ≠ a}, c w ∉ range (H.arc a') :=
      (toFinite {a' : Fin (2 * 1) | a' ≠ a}).eventually_all.2 fun a' ha' =>
        hcont.continuousAt.eventually ((isCompact_range
          (H.arc_spec.1 a').1.continuous).isClosed.isOpen_compl.mem_nhds (h2 a' ha'))
    filter_upwards [hev, hcont.continuousAt.eventually
      ((isClosed_disc H (by norm_num)).isOpen_compl.mem_nhds hs)] with w hw hwd
    obtain ⟨a', ha'⟩ := (hciff _ hwd).1 (mem_range_self w)
    by_cases he : a' = a
    · exact he ▸ ha'
    · exact absurd ha' (hw a' he)
  have hcross : ∀ a b s t, A a s = B b t →
      (conj (velocity (A a) s) * velocity (B b) t).im ≠ 0 := by
    rintro (i | j) (j' | j') s t h
    · exact H.transverse.1 i j' s t h
    · have h' : H.alpha i s = C t := h
      exact absurd (hCs.1 (mem_range_self t)) (h' ▸ disjoint_left.1 (hαs i) (mem_range_self s))
    · have hx : B (.inl j') t ∉ H.endChart.source := disjoint_left.1 (hβs j') (mem_range_self t)
      fin_cases j
      · have hcs : c s = B (.inl j') t := h
        obtain ⟨a, ⟨v, hv⟩, hev⟩ := hnear (s := s)
          (hcs ▸ fun h' => hx (disc_subset_source H (by norm_num) h'))
        have hv1 : v ≠ 1 := fun e => hx (by
          rw [← h]; show c s ∈ _
          rw [← hv, e, (H.arc_spec.1 a).2.1]; exact H.endChart_spec.1)
        obtain ⟨hva, hv0⟩ := (H.arc_spec.1 a).2.2.1 v hv1
        obtain ⟨r, hr⟩ := exists_real_mul_velocity (H.arc_spec.1 a).1 hva hv0 (hc.contMDiff s)
          hv.symm hev
        have hr0 : r ≠ 0 := fun h0 => DomainFiniteness.velocity_ne_zero hc s (by
          rw [hr, h0, Complex.ofReal_zero, zero_mul])
        show (conj (velocity c s) * velocity (H.beta j') t).im ≠ 0
        rw [hr, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul]
        exact mul_ne_zero hr0 (H.transverse.2 a j' v t (hv.trans h))
      · have hDs : D s = B (.inl j') t := h
        exact absurd (hCs.2.1 (mem_range_self s)) (hDs ▸ hx)
    · obtain ⟨z, hz, hze⟩ := hCr.subset (mem_range_self t)
      rw [mem_sphere_zero_iff_norm] at hz
      have hq : C t ∉ disc H (1 / 4) := by
        rw [← hze, symm_mem_disc_iff H (by norm_num) (by rw [hz]; norm_num), hz]; norm_num
      fin_cases j
      · have hcC : c s = C t := h
        obtain ⟨a, ha, hev⟩ := hnear (s := s) (hcC ▸ hq)
        have hsrc : c s ∈ H.endChart.source := hcC ▸ hCs.1 (mem_range_self t)
        have hne : c s ≠ H.puncture := fun e => hq (hcC ▸ e ▸ puncture_mem_disc H (by norm_num))
        obtain ⟨q, -, hr, hq'⟩ := exists_rayPoint H ha hsrc hne
        have hn34 : ‖H.endChart (c s)‖ = 3 / 4 := by
          rw [hcC, ← hze, H.endChart.right_inv (mem_endChart_target H (by rw [hz]; norm_num)), hz]
        rw [hn34] at hq'
        refine crosses_round H (θ₀ := H.angle q) (by norm_num) hc hC hCr hcC hq' ?_
        -- nearby the circle stays on the ray of `q`
        have hq0 : H.endChart (c s) = polar (3 / 4) (H.angle q) := by
          rw [hq']; exact (rayPoint_spec H q ⟨by norm_num, by norm_num⟩).2.2.1
        have hnot : ∀ q' ≠ q, H.endChart (c s) ≠ (‖H.endChart (c s)‖ : ℂ) *
            Complex.exp ((H.angle q' : ℂ) * Complex.I) := fun q' hne' he => by
          rw [hn34, hq0] at he
          exact hne' (H.angle_spec.1.injective (eq_of_exp_eq (H.angle_spec.2 q')
            (H.angle_spec.2 q) (mul_left_cancel₀ (by norm_num) he.symm)))
        have hev2 : ∀ᶠ w in 𝓝 s, ∀ q' ∈ {q' | q' ≠ q}, H.endChart (c w) ≠
            (‖H.endChart (c w)‖ : ℂ) * Complex.exp ((H.angle q' : ℂ) * Complex.I) :=
          (toFinite {q' : Fin (4 * 1) | q' ≠ q}).eventually_all.2 fun q' hne' => by
            have h1 : ContinuousAt (fun w => H.endChart (c w)) s :=
              (H.endChart.continuousAt hsrc).comp hcont.continuousAt
            exact (h1.sub ((Complex.continuous_ofReal.continuousAt.comp h1.norm).mul
              continuousAt_const)).eventually_ne (sub_ne_zero.2 (hnot q' hne')) |>.mono
                fun w hw => sub_ne_zero.1 hw
        filter_upwards [hev, hev2, hcont.continuousAt.eventually
          (H.endChart.open_source.mem_nhds hsrc), hcont.continuousAt.eventually
          ((isClosed_disc H (by norm_num)).isOpen_compl.mem_nhds (hcC ▸ hq : c s ∉ _))]
          with w hw1 hw2 hw3 hw4
        obtain ⟨q', -, hr', hw'⟩ := exists_rayPoint H hw1 hw3
          fun e => hw4 (e ▸ puncture_mem_disc H (by norm_num))
        obtain rfl : q' = q := by
          by_contra he
          refine hw2 q' he ?_
          conv_lhs => rw [hw', (rayPoint_spec H q' hr').2.2.1]
        exact ⟨_, hw', (norm_polar hr'.1.le _).trans_lt hr'.2⟩
      · obtain ⟨w, hw, hwe⟩ := hDr.subset (mem_range_self s)
        rw [mem_sphere_zero_iff_norm] at hw
        refine absurd ?_ hq
        have hDs : D s = C t := h
        rw [← hDs, ← hwe, symm_mem_disc_iff H (by norm_num) (by rw [hw]; norm_num), hw]
        norm_num
  refine ⟨⟨fun b => if b then B ∘ eB else A ∘ eA, fun b => ?_, fun i j s t h => ?_⟩, ?_, ?_⟩
  · cases b
    · exact Diag.isCurveFamily_of_isSmoothEmbedding (fun i => hAe (eA i))
        fun i i' hne => hAd (eA.injective.ne hne)
    · exact Diag.isCurveFamily_of_isSmoothEmbedding (fun i => hBe (eB i))
        fun i i' hne => hBd (eB.injective.ne hne)
  · exact hcross (eA i) (eB j) s t h
  · show curveUnion (fun i => range ((B ∘ eB) i)) = _
    simp only [curveUnion, Function.comp_apply]
    rw [eB.surjective.iUnion_comp fun b => range (B b), iUnion_sum]
    simp [hB, AnalyticBorderedDiagram.betaSet, rim, hCr, iUnion_const]
  · intro x hx
    show x ∈ curveUnion (fun i => range ((A ∘ eA) i)) ↔ _
    simp only [curveUnion, Function.comp_apply]
    rw [eA.surjective.iUnion_comp fun a => range (A a), iUnion_sum]
    have hD' : x ∉ range D := fun h => hx (disc_mono H (by norm_num) (hCs.2.2 h))
    have hp : x ≠ H.puncture := fun e => hx (e ▸ puncture_mem_disc H (by norm_num))
    have hxc := hciff x hx
    simp only [hA, Sum.elim_inl, Sum.elim_inr, AnalyticBorderedDiagram.alphaSet, mem_union,
      mem_iUnion, mem_singleton_iff, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hD', or_false, hp, false_or, hxc]

end FloerTheory.BorderedUniqueness.NiceCode
