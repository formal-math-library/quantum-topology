/-
The coefficients of the periodic domain of a wound longitude along the lower circles.
-/
import Canon.Lemmas.FloerAnalysis.ISO.PeriodicBridge
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.WindingBound
import Canon.Lemmas.FurtherNotions.SteinFillable.TurnDomain

/-!
# The coefficients of the domain of a wound longitude

The domain of a wound longitude changes across the lower circle of angle one as the angle does, and
across no other lower circle.  So its coefficients along the lower circles are those of any map to
the circle that reads the angle backwards on the surface.  It changes across the wound longitude.

## Main results

* `FurtherNotions.SteinFillable.coeff_turnDomain`: the coefficients.
* `FurtherNotions.SteinFillable.not_eventually_turnDomain`: the change across the longitude.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Isotopy
open FloerAnalysis.SpinAdmissible
open Manifold3 (circleSet)
open FurtherProofs.ContactClass (IsFrameAngle)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherNotions.SteinFillable

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] {d : ℕ}
  {F : WindingFrame S d} {i₀ : Fin d} {A : C(S, Circle)} {δ : ℝ} {h : ℝ → ℝ}

/-- The part of an angle between zero and one whole turn. -/
def turnPart (u : Circle) : ℝ :=
  Complex.arg u / (2 * π) - ⌊Complex.arg u / (2 * π)⌋

/-- The angle is that of this part. -/
theorem exp_turnPart (u : Circle) : Circle.exp (2 * π * turnPart u) = u := by
  conv_rhs => rw [← Circle.exp_arg u]
  refine Circle.exp_eq_exp.2 ⟨-⌊Complex.arg u / (2 * π)⌋, ?_⟩
  rw [turnPart]
  have := Real.two_pi_pos.ne'
  push_cast
  field_simp
  ring

/-- It is that of every real number with this angle. -/
theorem turnPart_exp (s : ℝ) : turnPart (Circle.exp s) = s / (2 * π) - ⌊s / (2 * π)⌋ := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
  rw [turnPart, hk, floor_add_int_mul_div, add_div, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  push_cast
  ring

/-- It is continuous off the point `1`. -/
theorem continuousAt_turnPart {u : Circle} (hu : u ≠ 1) : ContinuousAt turnPart u := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  have hq : IsOpenQuotientMap Circle.exp :=
    ⟨Circle.exp_surjective, Circle.exp.continuous, Circle.isCoveringMap_exp.isOpenMap⟩
  refine hq.continuousAt_comp_iff.1 ?_
  have h1 : ∀ k : ℤ, s / (2 * π) ≠ k := fun k hk => hu (Circle.exp_eq_one.2 ⟨k, by
    rw [← hk, div_mul_cancel₀ _ Real.two_pi_pos.ne']⟩)
  refine (show ContinuousAt (fun r : ℝ => r / (2 * π) - ⌊s / (2 * π)⌋) s by fun_prop).congr ?_
  filter_upwards [(show ContinuousAt (fun r : ℝ => r / (2 * π)) s by fun_prop).eventually
    (eventually_floor_eq h1)] with r hr
  rw [comp_apply, turnPart_exp, hr]

/-- The multiplicity of the arc less this part is continuous at `1`. -/
theorem continuousAt_sheet_sub {s₀ : ℝ} (hs : s₀ ∈ Ioo 0 (2 * π)) :
    ContinuousAt (fun u => sheet s₀ u - turnPart u) 1 := by
  have hq : IsOpenQuotientMap Circle.exp :=
    ⟨Circle.exp_surjective, Circle.exp.continuous, Circle.isCoveringMap_exp.isOpenMap⟩
  rw [← Circle.exp_zero]
  refine hq.continuousAt_comp_iff.1 ?_
  have h1 : ∀ k : ℤ, (0 - s₀) / (2 * π) ≠ k := fun k hk => by
    have hk' : 0 - s₀ = k * (2 * π) := by rw [← hk, div_mul_cancel₀ _ Real.two_pi_pos.ne']
    have hπ := Real.two_pi_pos
    have h2 : (k : ℝ) < 0 := by nlinarith [hs.1]
    have h3 : (-1 : ℝ) < k := by nlinarith [hs.2]
    have h4 : k < 0 := by exact_mod_cast h2
    have h5 : -1 < k := by exact_mod_cast h3
    omega
  refine (show ContinuousAt (fun r : ℝ => 1 + ⌊(0 - s₀) / (2 * π)⌋ - r / (2 * π)) 0 by
    fun_prop).congr ?_
  filter_upwards [(show ContinuousAt (fun r : ℝ => (r - s₀) / (2 * π)) 0 by fun_prop).eventually
    (eventually_floor_eq h1)] with r hr
  rw [comp_apply, turnPart_exp, sheet_exp, hr]
  push_cast
  ring

/-- The domain less the part of the angle is continuous off the wound longitude on every lower
circle. -/
theorem continuousAt_turnDomain_sub (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) (hh : IsShift δ h)
    (h0 : ∀ t, δ ≤ |t| → h t = 0) {p : S} (hp : p ∉ circleSet (F.wound h)) :
    ContinuousAt (fun y => turnDomain F A h y - turnPart (A y)) p := by
  by_cases hi : p ∈ range (F.lower i₀)
  · have hlong : p ∉ range F.long := fun ⟨u, hu⟩ => hA.long_notMem u (hu ▸ hi)
    have h1 : ContinuousAt (fun y => (turnCount F h y : ℝ)) p :=
      (continuous_of_discreteTopology (f := ((↑) : ℤ → ℝ))).continuousAt.comp
        (continuousAt_turnCount hh h0 hlong hp)
    have h2 : ContinuousAt (fun y => (sheet F.s₀ (A y) : ℝ) - turnPart (A y)) p := by
      have := continuousAt_sheet_sub hA.s₀_mem
      rw [← (hA.eq_one_iff p).2 hi] at this
      exact this.comp (f := A) A.continuous.continuousAt
    refine (h1.add h2).congr (Eventually.of_forall fun y => ?_)
    simp only [turnDomain, Pi.add_apply]
    push_cast
    ring
  · refine ContinuousAt.sub ((continuous_of_discreteTopology (f := ((↑) : ℤ → ℝ))).continuousAt.comp
      (continuousAt_turnDomain hA hl hh h0 hi hp)) ?_
    exact (continuousAt_turnPart (mt (hA.eq_one_iff p).1 hi)).comp (f := A)
      A.continuous.continuousAt

/-- **The coefficients of the domain of a wound longitude** along the lower circles are those of a
map to the circle that reads the angle backwards. -/
theorem coeff_turnDomain (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) (hh : IsShift δ h)
    (h0 : ∀ t, δ ≤ |t| → h t = 0) {C W : CutFamily S (Fin d)}
    (hC : ∀ i, C.curve i = range (F.lower i)) (hW : W.union = circleSet (F.wound h))
    (hX : ∀ i, C.curve i ⊆ closure (C.curve i \ W.union)) {Y : Type} [TopologicalSpace Y]
    {ι : S → Y} {ρ : Y → ℂ} (hρ : ∀ p, (A p : ℂ) = -conj (ρ (ι p))) {κ : ℤ}
    (hκ : HasCoefficient ι C ρ (Pi.single i₀ κ)) {v u : Fin d → ℤ} {L : C(S, ℝ)} {m : ℤ}
    (hL : ∀ x ∉ C.union ∪ W.union, liftValue C W v u L x = (turnDomain F A h x - m : ℤ)) :
    v = Pi.single i₀ κ := by
  obtain ⟨g, hg⟩ := hκ
  have hπ := Real.two_pi_pos.ne'
  have hCu : C.union = circleSet F.lower := by simp only [circleSet, CutFamily.union, hC]
  -- the part of the angle from the combination of the cuts
  set N : S → ℝ := fun x => 1 / 2 - turnPart (A x) - g x - C.combo (Pi.single i₀ κ) x with hN
  have hint : ∀ x, ∃ n : ℤ, N x = n := fun x => by
    have h1 : Circle.exp (2 * π * (g x + C.combo (Pi.single i₀ κ) x)) =
        Circle.exp (π - 2 * π * turnPart (A x)) := by
      refine Circle.coe_injective ((hg x).symm.trans ?_)
      have h2 := congrArg (fun z => -conj z) (hρ x)
      simp only [map_neg, Complex.conj_conj, neg_neg] at h2
      rw [← h2, Circle.exp_sub, exp_turnPart, Circle.coe_div, ← Circle.coe_inv_eq_conj]
      simp [div_eq_mul_inv]
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
    refine ⟨-n, ?_⟩
    have h2 : g x + C.combo (Pi.single i₀ κ) x = 1 / 2 - turnPart (A x) + n :=
      mul_left_cancel₀ hπ (by linear_combination hn)
    simp only [hN]
    push_cast
    linarith
  choose n hn using hint
  have hcont : ContinuousOn n C.unionᶜ := by
    refine Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2
      (ContinuousOn.congr (f := N) (fun x hx => ?_) fun x _ => (hn x).symm)
    have hxi : A x ≠ 1 := fun h1 => hx (C.mem_union.2 ⟨i₀, by
      rw [hC]
      exact (hA.eq_one_iff x).1 h1⟩)
    exact (((continuousAt_const.sub ((continuousAt_turnPart hxi).comp (f := A)
      A.continuous.continuousAt)).sub g.continuous.continuousAt).sub
        (C.continuousAt_combo_of_notMem _ hx)).continuousWithinAt
  have hpre : IsPreconnected C.unionᶜ := hCu ▸ F.lower_isPreconnected
  funext j
  obtain ⟨p, hp⟩ := (C.isConnected j).nonempty
  obtain ⟨q, -, hq, hqW⟩ := mem_closure_iff.1 (hX j hp) univ isOpen_univ (mem_univ p)
  obtain ⟨y, hy⟩ := C.dense_compl_union.nonempty_iff.2 ⟨p⟩
  have hq' : q ∉ circleSet (F.wound h) := hW ▸ hqW
  have hc : ContinuousAt (fun x => L x - W.combo u x - (turnDomain F A h x - turnPart (A x)) + m -
      1 / 2 + g x + n y) q :=
    (((((L.continuous.continuousAt.sub (W.continuousAt_combo_of_notMem _ hqW)).sub
      (continuousAt_turnDomain_sub hA hl hh h0 hq')).add continuousAt_const).sub
        continuousAt_const).add g.continuous.continuousAt).add continuousAt_const
  refine sub_eq_zero.1 (C.eq_zero_of_tendsto_combo (v - Pi.single i₀ κ) hq W.isClosed_union hqW
    ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h1 := hL x hx
  have h2 : n x = n y := hpre.constant hcont (fun h => hx (Or.inl h)) hy
  have h3 := hn x
  simp only [hN, h2] at h3
  rw [liftValue] at h1
  push_cast at h1
  rw [C.combo_sub]
  linarith

/-- The multiplicities less a constant split into jumps across all lower circles and across the
wound longitudes. -/
theorem isSplit_turnDomain_sub (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) (hh : IsShift δ h)
    (h0 : ∀ t, δ ≤ |t| → h t = 0) (m : ℤ) :
    IsSplit (circleSet F.lower) (circleSet (F.wound h)) fun p => turnDomain F A h p - m := by
  intro p
  obtain ⟨U, hU, hpU, f₁, f₂, hf₁, hf₂, hf⟩ := isSplit_turnDomain hA hl hh h0 p
  have hsub : range (F.lower i₀) ⊆ circleSet F.lower := fun y hy => mem_iUnion.2 ⟨_, hy⟩
  refine ⟨U, hU, hpU, f₁, fun y => f₂ y - m, hf₁.mono (sdiff_subset_sdiff_right hsub),
    hf₂.sub continuousOn_const, fun y hy => ?_⟩
  simp only [hf y ⟨hy.1, fun h => hy.2 (h.imp_left fun h => hsub h)⟩]
  ring

/-- Less than one whole turn. -/
theorem floor_div_eq_zero {x : ℝ} (hx : x ∈ Ioo 0 (2 * π)) : ⌊x / (2 * π)⌋ = 0 :=
  Int.floor_eq_zero_iff.2 ⟨(div_pos hx.1 Real.two_pi_pos).le, (div_lt_one Real.two_pi_pos).2 hx.2⟩

/-- Less than one whole turn back. -/
theorem floor_div_eq_neg_one {x : ℝ} (hx : x ∈ Ioo (-(2 * π)) 0) : ⌊x / (2 * π)⌋ = -1 := by
  have h1 := floor_div_eq_zero (x := x + 2 * π) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2 := floor_add_int_mul_div x 1
  rw [Int.cast_one, one_mul, h1] at h2
  omega

omit [T2Space S] in
/-- The multiplicity in the tip of a longitude that is wound once. -/
theorem turnDomain_half (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) {x : ℝ} (hx : x ∈ Ioo (F.s₀ - 2 * π) 0) :
    turnDomain F A (bumpShift 1) (F.band F.μ (x, 1 / 2)) = 2 := by
  have hs := hA.s₀_mem
  have h2 : bumpShift 1 (1 / 2) = -(2 * π) := by
    rw [bumpShift, bumpTurns_half]
    simp
  rw [turnDomain_band hA hl _ (show |((x, 1 / 2) : ℝ × ℝ).2| < 1 by norm_num [abs_lt]), h2,
    floor_div_eq_zero ⟨by linarith [hx.1], by linarith [hx.2, hs.1]⟩,
    floor_div_eq_neg_one ⟨by linarith [hx.1, hs.1], hx.2⟩]
  rfl

omit [T2Space S] in
/-- The multiplicities between the turns of the returning longitude. -/
theorem turnDomain_bumpPoint (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) {n j : ℕ} (hj : j < n) :
    turnDomain F A (bumpShift n) (F.bumpPoint n j) = j + 1 := by
  have hπ := Real.two_pi_pos
  obtain ⟨h1, h2⟩ := WindingFrame.bumpPoint_height hj
  rw [WindingFrame.bumpPoint, turnDomain_band hA hl _ (show |((F.s₀, returnHeight n (j + 1 / 2)) :
      ℝ × ℝ).2| < 1 from abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩),
    floor_div_eq_zero hA.s₀_mem, bumpShift, h2]
  have h3 : (F.s₀ - -(2 * π * ((j : ℝ) + 1 / 2)) - F.s₀) / (2 * π) = j + 1 / 2 := by
    field_simp
    ring
  have h4 : ⌊(j : ℝ) + 1 / 2⌋ = j := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [h3, h4]
  ring

/-- **The change across the longitude.**  Where the longitude is not shifted, the multiplicities
take two values near it. -/
theorem not_eventually_turnDomain (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) (hh : IsShift δ h) {t : ℝ} (ht : |t| < 1)
    (ht0 : h t = 0) (l : ℤ) : ¬ ∀ᶠ y in 𝓝 (F.band F.μ (F.s₀, t)),
      y ∉ circleSet F.lower ∪ circleSet (F.wound h) → turnDomain F A h y = l := by
  intro hev
  have hπ := Real.two_pi_pos
  have hc : ContinuousAt (fun r : ℝ => F.band F.μ (r, t)) F.s₀ :=
    ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousAt
  have hlow : F.band F.μ (F.s₀, t) ∉ circleSet F.lower := fun hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact F.radius_notMem i 0 (by simpa using ((F.isRadial F.μ).mem_iff i _ ht).1 hi)
  have hcl : IsClosed (circleSet F.lower) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (F.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed
  have hs := hA.s₀_mem
  have key : ∀ᶠ r in 𝓝 F.s₀, r ≠ F.s₀ → turnDomain F A h (F.band F.μ (r, t)) = l := by
    filter_upwards [hc.eventually hev, hc.eventually (hcl.isOpen_compl.mem_nhds hlow),
      Ioo_mem_nhds hs.1 hs.2] with r hr hr1 hr2 hne
    refine hr fun hm => hm.elim hr1 fun hm => ?_
    obtain ⟨k, hk⟩ := (F.band_mem_wound_iff hh ht).1 hm
    simp only [ht0] at hk
    have h1 : (k : ℝ) < 1 := by nlinarith [hr2.2, hs.1]
    have h2 : (-1 : ℝ) < k := by nlinarith [hr2.1, hs.2]
    have h3 : k < 1 := by exact_mod_cast h1
    have h4 : -1 < k := by exact_mod_cast h2
    obtain rfl : k = 0 := by omega
    exact hne (by simpa [sub_eq_zero] using hk)
  obtain ⟨r, hr, hr1, hr2⟩ := ((key.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT hs.2 : ∀ᶠ r in 𝓝[>] F.s₀, r ∈ Ioo F.s₀ (2 * π))).exists
  obtain ⟨r', hr', hr1', hr2'⟩ := ((key.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT hs.1 : ∀ᶠ r in 𝓝[<] F.s₀, r ∈ Ioo 0 F.s₀)).exists
  have e1 := hr hr1.ne'
  have e2 := hr' hr2'.ne
  rw [turnDomain_band hA hl h ht] at e1 e2
  simp only [ht0, sub_zero] at e1 e2
  rw [floor_div_eq_zero ⟨by linarith, by linarith [hs.1]⟩,
    floor_div_eq_zero ⟨by linarith [hs.1], hr2⟩] at e1
  rw [floor_div_eq_neg_one ⟨by linarith [hs.2], by linarith⟩,
    floor_div_eq_zero ⟨hr1', by linarith [hs.2]⟩] at e2
  omega

end FurtherNotions.SteinFillable

end
