/-
The parity of the passages of a sweep.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.SimpleZeros
import Canon.Lemmas.Lasagna.CableBraid.Slide.Sweep

/-!
# The parity of the passages

While the arc of a sweep lives, its moving end runs once round the component, and it lies over or
under another parallel exactly at the zeros of one periodic function, the product of the radial
gaps between the centre of the pair and the parallels on all their sheets.  These zeros are
simple, and the fixed end meets none of them, so the passages of a sweep are even in number.

## Main definitions

* `Lasagna.CableBraid.Exchange.Sweep.sheetGap`: the radial gap to one sheet of a parallel.
* `Lasagna.CableBraid.Exchange.Sweep.gapProd`: the product of the gaps.

## Main results

* `Lasagna.CableBraid.Profile.exists_contacts`: the times of the birth and of the death.
* `Lasagna.CableBraid.Exchange.Sweep.IsFine.finite_passages`, `even_ncard_passages`.
-/

open scoped ContDiff Topology
open Diagram Set Filter

noncomputable section

namespace Lasagna.CableBraid

namespace Profile

variable (P : Profile)

/-- The level falls strictly on the unit interval. -/
theorem strictAntiOn_level : StrictAntiOn P.level (Icc 0 1) := fun x hx y hy h => by
  have := Real.smoothTransition_lt_of_lt hx.1 hy.2 h
  rw [level, level]
  nlinarith [P.ramp_pos]

/-- **The arc lives between two times.** -/
theorem exists_contacts : ∃ ub ud, 0 < ub ∧ ub < ud ∧ ud < 1 ∧ P.level ub = 1 ∧ P.level ud = -1 ∧
    {u | |P.level u| = 1} = {ub, ud} ∧ ∀ u, |P.level u| < 1 ↔ u ∈ Ioo ub ud := by
  have h0 : P.level 0 = 1 + P.ramp := by
    rw [level, Real.smoothTransition.zero]
    ring
  have h1 : P.level 1 = -(1 + P.ramp) := by
    rw [level, Real.smoothTransition.one]
    ring
  have hivt := intermediate_value_Icc' zero_le_one P.contDiff_level.continuous.continuousOn
  obtain ⟨ub, hub, eb⟩ := hivt (show (1 : ℝ) ∈ Icc (P.level 1) (P.level 0) from
    ⟨by linarith [P.ramp_pos], (le_add_of_nonneg_right P.ramp_pos.le).trans_eq h0.symm⟩)
  obtain ⟨ud, hud, ed⟩ := hivt (show (-1 : ℝ) ∈ Icc (P.level 1) (P.level 0) from
    ⟨by linarith [P.ramp_pos], by linarith [P.ramp_pos]⟩)
  have hb := P.mem_Ioo_of_abs_level_le (u := ub) (by rw [eb, abs_one])
  have hd := P.mem_Ioo_of_abs_level_le (u := ud) (by rw [ed, abs_neg, abs_one])
  have hanti := P.strictAntiOn_level
  have hlt : ub < ud := (hanti.lt_iff_gt hud hub).1 (by rw [eb, ed]; norm_num)
  refine ⟨ub, ud, hb.1, hlt, hd.2, eb, ed, Set.ext fun u => ⟨fun hu => ?_, ?_⟩, fun u => ?_⟩
  · have hI := Ioo_subset_Icc_self (P.mem_Ioo_of_abs_level_le (le_of_eq hu))
    rcases (abs_eq zero_le_one).1 hu with e | e
    · exact Or.inl (hanti.injOn hI hub (e.trans eb.symm))
    · exact Or.inr (hanti.injOn hI hud (e.trans ed.symm))
  · rintro (rfl | rfl) <;> simp [eb, ed]
  · constructor
    · intro hu
      have hI := Ioo_subset_Icc_self (P.mem_Ioo_of_abs_level_le hu.le)
      rw [abs_lt] at hu
      exact ⟨(hanti.lt_iff_gt hI hub).1 (by rw [eb]; exact hu.2),
        (hanti.lt_iff_gt hud hI).1 (by rw [ed]; exact hu.1)⟩
    · intro hu
      have hI : u ∈ Icc (0 : ℝ) 1 := ⟨hub.1.trans hu.1.le, hu.2.le.trans hud.2⟩
      rw [abs_lt]
      exact ⟨ed ▸ hanti hI hud hu.2, eb ▸ hanti hub hI hu.1⟩

/-- The moving end goes forward. -/
theorem strictMonoOn_movingEnd : StrictMonoOn P.movingEnd {u | |P.level u| ≤ 1} :=
  fun x hx y hy h => by
    have hl := P.strictAntiOn_level (Ioo_subset_Icc_self (P.mem_Ioo_of_abs_level_le hx))
      (Ioo_subset_Icc_self (P.mem_Ioo_of_abs_level_le hy)) h
    have hm := fun u => abs_le.1 (P.abs_lag_mul_level_lt u).le
    have h1 := Real.strictAntiOn_arccos (hm y) (hm x) (mul_lt_mul_of_pos_left hl P.lag_pos)
    have h2 := Real.strictAntiOn_arccos (abs_le.1 hy) (abs_le.1 hx) hl
    simp only [movingEnd, middle]
    linarith

theorem continuous_movingEnd : Continuous P.movingEnd :=
  P.contDiff_middle.continuous.add (Real.continuous_arccos.comp P.contDiff_level.continuous)

theorem continuous_fixedEnd : Continuous P.fixedEnd :=
  P.contDiff_middle.continuous.sub (Real.continuous_arccos.comp P.contDiff_level.continuous)

end Profile

namespace Exchange.Sweep

variable {m n : ℕ} {W : Winding m} {X : Exchange W n} (S : X.Sweep)

/-- The radial gap at one angle between the centre of the pair and a sheet of a parallel, the
parallels being beside each other. -/
def sheetGap (k : Fin n) (l : ℤ) (τ : ℝ) : ℝ :=
  W.radius (X.comp X.fst) τ + X.centre - ((S.state 0).offset k 0).re -
    W.radius (X.comp k)
      ((W.turns (X.comp X.fst) * τ + l * (2 * Real.pi)) / W.turns (X.comp k))

/-- The product of the gaps over the sheets of all parallels. -/
def gapProd (τ : ℝ) : ℝ :=
  ∏ x : Σ k : Fin n, Fin (W.turns (X.comp k)).natAbs, S.sheetGap x.1 (x.2 : ℕ) τ

theorem periodic_sheetGap (k : Fin n) (τ : ℝ) :
    Function.Periodic (fun l => S.sheetGap k l τ) ((W.turns (X.comp k)).natAbs : ℤ) := by
  intro l
  have hM : (W.turns (X.comp k) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (W.turns_ne _)
  obtain ⟨e, he⟩ : W.turns (X.comp k) ∣ ((W.turns (X.comp k)).natAbs : ℤ) := Int.dvd_natAbs_self
  show S.sheetGap k (l + _) τ = _
  simp only [sheetGap, he, Int.cast_add, Int.cast_mul]
  rw [show (W.turns (X.comp X.fst) * τ + ((l : ℝ) + W.turns (X.comp k) * e) * (2 * Real.pi)) /
      W.turns (X.comp k) = (W.turns (X.comp X.fst) * τ + l * (2 * Real.pi)) /
        W.turns (X.comp k) + e * (2 * Real.pi) by field_simp; ring,
    (W.periodic_radius _).int_mul]

theorem sheetGap_add_two_pi (k : Fin n) (l : ℤ) (τ : ℝ) :
    S.sheetGap k l (τ + 2 * Real.pi) = S.sheetGap k (l + W.turns (X.comp X.fst)) τ := by
  simp only [sheetGap, W.periodic_radius (X.comp X.fst) τ, Int.cast_add]
  congr 2
  ring

/-- The sheets of a parallel are permuted round the component. -/
theorem periodic_gapProd : Function.Periodic S.gapProd (2 * Real.pi) := fun τ => by
  simp only [gapProd, Fintype.prod_sigma, sheetGap_add_two_pi]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => S.sheetGap k (i + W.turns (X.comp X.fst)) τ),
    Fin.prod_univ_eq_prod_range (fun i : ℕ => S.sheetGap k i τ)]
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 (W.turns_ne (X.comp k)))
  set f := fun l : ℤ => S.sheetGap k l τ with hf
  have hper : Function.Periodic f ((r + 1 : ℕ) : ℤ) := by
    have := S.periodic_sheetGap k τ
    rwa [hr] at this
  have hstep : Function.Periodic (fun a : ℤ => ∏ i ∈ Finset.range (r + 1), f (i + a)) 1 := by
    intro a
    show ∏ i ∈ Finset.range (r + 1), f (i + (a + 1)) = ∏ i ∈ Finset.range (r + 1), f (i + a)
    rw [Finset.prod_range_succ, Finset.prod_range_succ']
    congr 1
    · exact Finset.prod_congr rfl fun i _ => congrArg f (by push_cast; ring)
    · rw [show (r : ℤ) + (a + 1) = a + ((r + 1 : ℕ) : ℤ) by push_cast; ring, hper a]
      exact congrArg f (by simp)
  rw [hr]
  have := hstep.int_mul (W.turns (X.comp X.fst)) 0
  simpa [f] using this

variable {S} {η σ γ d : ℝ}

theorem eq_of_offset_zero_eq {k l : Fin n} (hc : X.comp k = X.comp l)
    (h : ((S.state 0).offset k 0).re = ((S.state 0).offset l 0).re) : k = l := by
  by_contra hne
  obtain ⟨h0, -⟩ := (S.state 0).eq_of_re_offset_eq hc hne h
  rw [show (S.state 0).turn 0 = S.profile.turn 0 0 from rfl,
    S.profile.turn_of_nonpos le_rfl] at h0
  norm_num at h0

theorem offset_zero_ne_centre {k : Fin n} (hc : X.comp k = X.comp X.fst) :
    ((S.state 0).offset k 0).re ≠ X.centre := by
  have ht : (S.state 0).turn 0 = -1 := S.profile.turn_of_nonpos le_rfl 0
  have hw := (S.state 0).width_pos 0
  by_cases h1 : k = X.fst
  · subst h1
    rw [State.re_offset_fst, ht]
    intro h
    linarith
  by_cases h2 : k = X.snd
  · subst h2
    rw [State.re_offset_snd, ht]
    intro h
    linarith
  rw [State.offset_of_ne _ h1 h2, Complex.ofReal_re]
  intro h
  have := X.outside k hc h1 h2
  rw [h, sub_self, abs_zero] at this
  exact this.not_gt X.half_pos

theorem IsFine.abs_centre_sub_lt (h : S.IsFine η σ γ d) (k : Fin n) :
    |X.centre - ((S.state 0).offset k 0).re| < γ := by
  have hlt : ∀ a, |((S.state 0).offset a 0).re| < γ / 2 := fun a =>
    (Complex.abs_re_le_norm _).trans_lt ((h.isSmall 0).norm_lt a 0)
  have h1 := abs_lt.1 (hlt X.fst)
  have h2 := abs_lt.1 (hlt X.snd)
  have h3 := abs_lt.1 (hlt k)
  rw [State.re_offset_fst] at h1
  rw [State.re_offset_snd] at h2
  rw [abs_lt]
  constructor <;> linarith

/-- Where a gap closes the centre is in the window of a crossing with the sheet. -/
theorem IsFine.nearMeet_of_sheetGap_eq_zero (h : S.IsFine η σ γ d) {k : Fin n} {l : ℤ} {τ : ℝ}
    (h0 : S.sheetGap k l τ = 0) : W.NearMeet η (X.comp X.fst) (X.comp k) τ
      ((W.turns (X.comp X.fst) * τ + l * (2 * Real.pi)) / W.turns (X.comp k)) := by
  have hM : (W.turns (X.comp k) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (W.turns_ne _)
  set v := (W.turns (X.comp X.fst) * τ + l * (2 * Real.pi)) / W.turns (X.comp k) with hv
  rw [sheetGap, ← hv] at h0
  have hf : W.SameFibre (X.comp X.fst) (X.comp k) τ v :=
    ⟨-l, by rw [hv, mul_div_cancel₀ _ hM]; push_cast; ring⟩
  refine (h.windows.gap _ _ _ _ hf ?_).resolve_left fun ⟨e, p, hp⟩ => ?_
  · rw [show W.radius (X.comp X.fst) τ - W.radius (X.comp k) v =
      -(X.centre - ((S.state 0).offset k 0).re) by linarith, abs_neg]
    exact h.abs_centre_sub_lt k
  · rw [show τ = v + p * (2 * Real.pi) by linarith, (W.periodic_radius _).int_mul, ← e] at h0
    exact offset_zero_ne_centre e.symm (by linarith)

/-- Only one gap closes at a place. -/
theorem IsFine.sheet_eq (h : S.IsFine η σ γ d) {x y : Σ k : Fin n, Fin (W.turns (X.comp k)).natAbs}
    {τ : ℝ} (hx : S.sheetGap x.1 (x.2 : ℕ) τ = 0) (hy : S.sheetGap y.1 (y.2 : ℕ) τ = 0) :
    x = y := by
  obtain ⟨k, l, hl⟩ := x
  obtain ⟨k', l', hl'⟩ := y
  obtain ⟨s₀, t₀, hm, hs, -, he⟩ := h.nearMeet_of_sheetGap_eq_zero hx
  obtain ⟨s₁, t₁, hm', hs', -, he'⟩ := h.nearMeet_of_sheetGap_eq_zero hy
  obtain ⟨rfl, hc, p, hp⟩ := h.windows.unique _ _ _ _ _ _ _ hm hm' (by
    rw [abs_lt] at hs hs'
    rw [abs_le]
    constructor <;> linarith [h.windows.width_pos])
  simp only at he he' hc hx hy
  simp only [sheetGap] at hx hy
  rw [← hc] at he' hy
  set M := W.turns (X.comp k) with hM'
  have hM : (M : ℝ) ≠ 0 := Int.cast_ne_zero.2 (W.turns_ne _)
  set v := ((W.turns (X.comp X.fst) : ℝ) * τ + ((l : ℤ) : ℝ) * (2 * Real.pi)) / M with hv
  set v' := ((W.turns (X.comp X.fst) : ℝ) * τ + ((l' : ℤ) : ℝ) * (2 * Real.pi)) / M with hv'
  have hvv : v = v' + p * (2 * Real.pi) := by
    have := mul_left_cancel₀ hM (he.symm.trans he')
    linarith
  rw [hvv, (W.periodic_radius _).int_mul] at hx
  obtain rfl := eq_of_offset_zero_eq (S := S) hc (by linarith)
  have hmul : ((l : ℤ) : ℝ) - ((l' : ℤ) : ℝ) = ((M * p : ℤ) : ℝ) := by
    have h2 := congrArg (fun z => (M : ℝ) * z) hvv
    simp only [hv, hv', mul_add, mul_div_cancel₀ _ hM] at h2
    refine mul_right_cancel₀ Real.two_pi_pos.ne' ?_
    push_cast
    linear_combination h2
  have hdvd : M ∣ (l : ℤ) - (l' : ℤ) := ⟨p, by exact_mod_cast hmul⟩
  have hz : (l : ℤ) - (l' : ℤ) = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by
    simp only [hM'] at *
    omega)
  obtain rfl : l = l' := by omega
  rfl

theorem IsFine.hasDerivAt_sheetGap_zero (h : S.IsFine η σ γ d) {k : Fin n} {l : ℤ} {τ : ℝ}
    (h0 : S.sheetGap k l τ = 0) : ∃ c ≠ 0, HasDerivAt (S.sheetGap k l) c τ := by
  obtain ⟨s₀, t₀, hm, hs, ht, -⟩ := h.nearMeet_of_sheetGap_eq_zero h0
  set M := (W.turns (X.comp k) : ℝ)
  have hM : M ≠ 0 := Int.cast_ne_zero.2 (W.turns_ne _)
  refine ⟨W.slope (X.comp X.fst) (X.comp k) τ
    ((W.turns (X.comp X.fst) * τ + l * (2 * Real.pi)) / M) / M, ?_, ?_⟩
  · refine div_ne_zero ?_ hM
    rcases h.windows.slope _ _ _ _ hm τ _ hs.le ht.le with h4 | h4
    · exact (h.windows.bound_pos.trans_le h4.1).ne'
    · exact (h4.1.trans_lt (neg_neg_of_pos h.windows.bound_pos)).ne
  have hr := fun i t => ((W.contDiff_radius i).differentiable (by simp) t).hasDerivAt
  refine HasDerivAt.congr_deriv ((((hr (X.comp X.fst) τ).add_const X.centre).sub_const
    ((S.state 0).offset k 0).re).sub ((hr (X.comp k) _).comp τ
      ((((hasDerivAt_id τ).const_mul (W.turns (X.comp X.fst) : ℝ)).add_const
        ((l : ℝ) * (2 * Real.pi))).div_const M))) ?_
  rw [Winding.slope]
  field_simp
  simp only [M]

theorem differentiable_sheetGap (k : Fin n) (l : ℤ) : Differentiable ℝ (S.sheetGap k l) := by
  have hr := fun i => (W.contDiff_radius i).differentiable (by simp)
  exact (((hr _).add_const _).sub_const _).sub
    ((hr _).comp (((differentiable_id.const_mul _).add_const _).div_const _))

theorem differentiable_gapProd : Differentiable ℝ S.gapProd :=
  Differentiable.fun_finsetProd fun x _ => differentiable_sheetGap x.1 _

/-- **The zeros of the product are simple.** -/
theorem IsFine.deriv_gapProd_ne_zero (h : S.IsFine η σ γ d) {τ : ℝ} (h0 : S.gapProd τ = 0) :
    deriv S.gapProd τ ≠ 0 := by
  classical
  obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 h0
  obtain ⟨c, hc, hd⟩ := h.hasDerivAt_sheetGap_zero hx
  have hrest : Differentiable ℝ fun t =>
      ∏ y ∈ Finset.univ.erase x, S.sheetGap y.1 (y.2 : ℕ) t :=
    Differentiable.fun_finsetProd fun y _ => differentiable_sheetGap y.1 _
  have heq : S.gapProd = fun t => S.sheetGap x.1 (x.2 : ℕ) t *
      ∏ y ∈ Finset.univ.erase x, S.sheetGap y.1 (y.2 : ℕ) t :=
    funext fun t => (Finset.mul_prod_erase _ _ (Finset.mem_univ x)).symm
  rw [heq, (hd.fun_mul (hrest τ).hasDerivAt).deriv, hx, zero_mul, add_zero]
  refine mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun y hy e => ?_)
  exact Finset.ne_of_mem_erase hy (h.sheet_eq e hx)

theorem IsFine.finite_zeros_gapProd (h : S.IsFine η σ γ d) (a b : ℝ) :
    {x ∈ Icc a b | S.gapProd x = 0}.Finite := by
  by_contra hfin
  obtain ⟨z, -, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hfin isCompact_Icc
    (fun x hx => hx.1)
  rw [accPt_iff_frequently] at hz
  have h0 : S.gapProd z = 0 :=
    (isClosed_eq differentiable_gapProd.continuous continuous_const).mem_of_frequently_of_tendsto
      (hz.mono fun x hx => hx.2.2) tendsto_id
  have hne : ∀ᶠ x in 𝓝[≠] z, S.gapProd x ≠ 0 :=
    (differentiable_gapProd z).hasDerivAt.eventually_ne (h.deriv_gapProd_ne_zero h0)
  exact hz ((eventually_nhdsWithin_iff.1 hne).mono fun x hx hx' => hx hx'.1 hx'.2.2)

theorem IsFine.gapProd_fixedEnd_ne_zero (h : S.IsFine η σ γ d) {u : ℝ}
    (hu : |S.profile.level u| ≤ 1) : S.gapProd (S.profile.fixedEnd u) ≠ 0 := by
  intro h0
  obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 h0
  obtain ⟨s₀, t₀, hm, hs, -, -⟩ := h.nearMeet_of_sheetGap_eq_zero hx
  have := h.fixed_far u hu _ _ _ hm _ hs.le
  rw [sub_self, Real.cos_zero] at this
  exact this.not_gt h.cos_lt_one

/-- In the windows of the moving end a parallel is at the place of one beside it. -/
theorem IsFine.exists_offset_eq (h : S.IsFine η σ γ d) {u : ℝ} (hu : |S.profile.level u| ≤ 1)
    {k : Fin n} {υ : ℝ}
    (hn : W.NearMeet η (X.comp X.fst) (X.comp k) (S.profile.movingEnd u) υ) :
    ∃ k', X.comp k' = X.comp k ∧ ((S.state u).offset k' υ).re = ((S.state 0).offset k 0).re ∧
      ((S.state 0).offset k' 0).re = ((S.state u).offset k υ).re := by
  by_cases hk : k = X.fst ∨ k = X.snd
  swap
  · rw [not_or] at hk
    refine ⟨k, rfl, ?_⟩
    simp [State.offset_of_ne _ hk.1 hk.2]
  have hc := comp_eq_fst hk
  rw [hc] at hn ⊢
  obtain ⟨s₀, t₀, hm, hs, ht, -⟩ := hn
  have h1 : |(S.state u).turn υ| = 1 :=
    S.profile.abs_turn_eq_one_of_cos_le h.ramp_lt (h.fixed_far u hu _ t₀ s₀ hm.symm υ ht.le)
      (h.branches_far s₀ t₀ hm _ υ hs.le ht.le) hu
  have h0 : (S.state 0).turn 0 = -1 := S.profile.turn_of_nonpos le_rfl 0
  have hw : ∀ u τ, (S.state u).width τ = S.width := fun _ _ => rfl
  rcases (abs_eq zero_le_one).1 h1 with e | e <;> rcases hk with rfl | rfl
  · refine ⟨X.snd, X.comp_snd, ?_, ?_⟩ <;>
      simp [State.re_offset_fst, State.re_offset_snd, e, h0, hw, sub_eq_add_neg]
  · refine ⟨X.fst, rfl, ?_, ?_⟩ <;>
      simp [State.re_offset_fst, State.re_offset_snd, e, h0, hw, sub_eq_add_neg]
  · refine ⟨X.fst, rfl, ?_, ?_⟩ <;> simp [State.re_offset_fst, e, h0, hw]
  · refine ⟨X.snd, X.comp_snd, ?_, ?_⟩ <;> simp [State.re_offset_snd, e, h0, hw, sub_eq_add_neg]

/-- **The passages are the zeros at the moving end.** -/
theorem IsFine.exists_isPassage_iff (h : S.IsFine η σ γ d) {u : ℝ}
    (hu : |S.profile.level u| ≤ 1) :
    (∃ k υ, S.IsPassage η u k υ) ↔ S.gapProd (S.profile.movingEnd u) = 0 := by
  set τ := S.profile.movingEnd u
  have h0 : (S.state u).turn τ = 0 := (S.profile.turn_ends_eq_zero hu).2
  have hc : ((S.state u).offset X.fst τ).re = X.centre := by simp [State.re_offset_fst, h0]
  constructor
  · rintro ⟨k, υ, -, ⟨⟨p, hp⟩, hr, -⟩, hn⟩
    obtain ⟨k', hk', -, he⟩ := h.exists_offset_eq hu hn
    simp only [show ∀ a, (S.state u).parallels.comp a = X.comp a from fun a => rfl,
      show (S.state u).parallels.offset = (S.state u).offset from rfl] at hp hr
    rw [← hk'] at hp hr
    set M := W.turns (X.comp k') with hMk
    have hM : M ≠ 0 := W.turns_ne _
    have hlt : ((-p) % M).toNat < M.natAbs := by
      have := Int.emod_nonneg (-p) hM
      have := Int.emod_lt (-p) hM
      omega
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨k', _, hlt⟩) ?_
    have hM' : (M : ℝ) ≠ 0 := Int.cast_ne_zero.2 hM
    have hl : (((-p) % M).toNat : ℤ) = -p - M * ((-p) / M) := by
      have := Int.emod_nonneg (-p) hM
      have := Int.emod_add_mul_ediv (-p) M
      omega
    simp only [sheetGap, hl, ← hMk]
    rw [show ((W.turns (X.comp X.fst) : ℝ) * τ +
        ((-p - M * ((-p) / M) : ℤ) : ℝ) * (2 * Real.pi)) / M =
          υ + (-((-p) / M) : ℤ) * (2 * Real.pi) by
      rw [div_eq_iff hM']; push_cast; linear_combination hp,
      (W.periodic_radius _).int_mul, he]
    linarith
  · intro hP
    obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 hP
    have hn := h.nearMeet_of_sheetGap_eq_zero hx
    obtain ⟨k', hk', he, -⟩ := h.exists_offset_eq hu hn
    set v := (W.turns (X.comp X.fst) * τ + ((x.2 : ℕ) : ℤ) * (2 * Real.pi)) /
      (W.turns (X.comp x.1) : ℝ) with hv
    have hn' : W.NearMeet η (X.comp X.fst) (X.comp k') τ v := by rwa [hk']
    refine ⟨k', v, hu, ⟨⟨-((x.2 : ℕ) : ℤ), ?_⟩, ?_, ?_⟩, hn'⟩
    · show (W.turns (X.comp X.fst) : ℝ) * τ - W.turns (X.comp k') * v = _
      rw [hk', hv, mul_div_cancel₀ _ (Int.cast_ne_zero.2 (W.turns_ne _))]
      push_cast
      ring
    · show W.radius (X.comp X.fst) τ + ((S.state u).offset X.fst τ).re =
        W.radius (X.comp k') v + ((S.state u).offset k' v).re
      rw [sheetGap, ← hv, sub_eq_zero] at hx
      rw [hc, he, hk']
      exact le_antisymm (sub_le_iff_le_add.1 hx.le) (le_sub_iff_add_le.1 hx.ge)
    · rintro ⟨rfl, p, hp⟩
      refine offset_zero_ne_centre hk'.symm (he.symm.trans ?_)
      rw [show v = τ + (-p : ℤ) * (2 * Real.pi) by push_cast; linarith,
        show (S.state u).offset = (S.state u).parallels.offset from rfl,
        ((S.state u).parallels.periodic_offset X.fst).int_mul]
      exact hc

theorem IsFine.image_passages (h : S.IsFine η σ γ d) :
    ∃ a b, a ≤ b ∧ S.profile.movingEnd '' {u | ∃ k υ, S.IsPassage η u k υ} =
        {x ∈ Icc a b | S.gapProd x = 0} ∧
      S.gapProd a ≠ 0 ∧ S.gapProd b ≠ 0 ∧ 0 < S.gapProd a * S.gapProd b := by
  obtain ⟨ub, ud, -, hlt, -, eb, ed, heq, hiff⟩ := S.profile.exists_contacts
  have hlife : ∀ u, |S.profile.level u| ≤ 1 ↔ u ∈ Icc ub ud := fun u => by
    rw [le_iff_lt_or_eq, hiff, show |S.profile.level u| = 1 ↔ u ∈ ({ub, ud} : Set ℝ) from
      Set.ext_iff.1 heq u, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (hu | rfl | rfl)
      exacts [Ioo_subset_Icc_self hu, left_mem_Icc.2 hlt.le, right_mem_Icc.2 hlt.le]
    · intro hu
      rcases hu.1.eq_or_lt with e | e
      · exact Or.inr (Or.inl e.symm)
      rcases hu.2.eq_or_lt with e' | e'
      exacts [Or.inr (Or.inr e'), Or.inl ⟨e, e'⟩]
  have hb := (hlife ub).2 (left_mem_Icc.2 hlt.le)
  have hd := (hlife ud).2 (right_mem_Icc.2 hlt.le)
  have e1 : S.profile.movingEnd ub = S.profile.fixedEnd ub := by
    simp [Profile.movingEnd, Profile.fixedEnd, eb]
  have e2 : S.profile.movingEnd ud = S.profile.fixedEnd ud + 2 * Real.pi := by
    rw [Profile.movingEnd, Profile.fixedEnd, ed, Real.arccos_neg_one]
    ring
  have hmono := S.profile.strictMonoOn_movingEnd
  refine ⟨S.profile.movingEnd ub, S.profile.movingEnd ud, (hmono hb hd hlt).le, ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, ⟨k, υ, hp⟩, rfl⟩
      have hI := (hlife u).1 hp.1
      exact ⟨⟨hmono.monotoneOn hb hp.1 hI.1, hmono.monotoneOn hp.1 hd hI.2⟩,
        (h.exists_isPassage_iff hp.1).1 ⟨k, υ, hp⟩⟩
    · rintro x ⟨hx, h0⟩
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hlt.le
        S.profile.continuous_movingEnd.continuousOn hx
      exact ⟨u, (h.exists_isPassage_iff ((hlife u).2 hu)).2 h0, rfl⟩
  · rw [e1]
    exact h.gapProd_fixedEnd_ne_zero hb
  · rw [e2, S.periodic_gapProd]
    exact h.gapProd_fixedEnd_ne_zero hd
  · rw [e1, e2, S.periodic_gapProd]
    exact BorderedFloer.CurveFloer.mul_pos_of_ne_zero (h := S.gapProd ∘ S.profile.fixedEnd)
      (differentiable_gapProd.continuous.comp S.profile.continuous_fixedEnd) hlt.le
      fun u hu => h.gapProd_fixedEnd_ne_zero ((hlife u).2 hu)

theorem injOn_movingEnd_passages :
    InjOn S.profile.movingEnd {u | ∃ k υ, S.IsPassage η u k υ} :=
  S.profile.strictMonoOn_movingEnd.injOn.mono fun _ ⟨_, _, hp⟩ => hp.1

/-- **There are finitely many passages.** -/
theorem IsFine.finite_passages (h : S.IsFine η σ γ d) :
    {u | ∃ k υ, S.IsPassage η u k υ}.Finite := by
  obtain ⟨a, b, -, he, -⟩ := h.image_passages
  exact Set.Finite.of_finite_image (he ▸ h.finite_zeros_gapProd a b) injOn_movingEnd_passages

/-- **The passages are even in number.** -/
theorem IsFine.even_ncard_passages (h : S.IsFine η σ γ d) :
    Even {u | ∃ k υ, S.IsPassage η u k υ}.ncard := by
  obtain ⟨a, b, hab, he, ha, hb, hpos⟩ := h.image_passages
  rw [← injOn_movingEnd_passages.ncard_image, he]
  exact (BorderedFloer.CurveFloer.even_ncard_zeros_iff differentiable_gapProd
    (fun _ => h.deriv_gapProd_ne_zero) hab ha hb (h.finite_zeros_gapProd a b)).2 hpos

end Exchange.Sweep

end Lasagna.CableBraid

end
