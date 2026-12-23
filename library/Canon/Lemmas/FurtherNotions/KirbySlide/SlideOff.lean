/-
A framed link slides off a box over a band that runs through the box.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherNotions.KirbySlide.StrandSlide
import Canon.Lemmas.Skein.BandLengthwise

/-!
# A framed link slides off a box

A band `k` runs once through a box in a 3-manifold, and the other components of a framed link run
straight through the box at finitely many places.  All their strands slide over the band, one after
the other, and then they do not meet the box any more.

## Main results

* `FurtherNotions.KirbySlide.exists_clearSlice`: the slides, for a thin slice of the box.
* `FurtherNotions.KirbySlide.exists_slideOff`: the slides, for the box.
-/

open Set Function Metric Skein FurtherNotions.RelativeHandlebody
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbySlide

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] {q : (ℝ × ℝ) × ℝ → M} {J : Set ℝ}
  {r h h' d w c : ℝ} {k : ℝ × ℝ → M}

/-- A thinner slice of a box lies in the box. -/
theorem box_subset (J : Set ℝ) (r : ℝ) (hh : h' ≤ h) : box J r h' ⊆ box J r h :=
  prod_mono_right (Ioo_subset_Ioo (neg_le_neg hh) hh)

/-- A parametrisation by a box is one by every thinner slice of the box. -/
theorem IsBox.of_le (hq : IsBox q J r h) (hh : h' ≤ h) : IsBox q J r h' :=
  { hq with
    isLocalDiffeomorphAt := fun p hp => hq.isLocalDiffeomorphAt p (box_subset J r hh hp)
    injOn := hq.injOn.mono (box_subset J r hh) }

omit [TopologicalSpace M] [ChartedSpace Space M] in
/-- Making bands thinner twice multiplies the two factors. -/
theorem thinBand_thinBand {n : ℕ} (m m' : ℝ) (b : Fin n → ℝ × ℝ → M) :
    thinBand m (thinBand m' b) = thinBand (m' * m) b := by
  funext i ⟨s, t⟩
  rw [thinBand_apply, thinBand_apply, thinBand_apply, mul_assoc]

/-- A thinner band runs through a thinner slice of the box in the same way. -/
theorem IsThrough.thin (hq : IsBox q J r h) (hk : IsThrough q J r h d w c k) (h0 : 0 < h')
    (hh : h' ≤ h) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) :
    IsThrough q J r h' d (m * w) c (thinBand m (fun _ : Fin 1 => k) 0) := by
  have ht : ∀ t : ℝ, |t| ≤ 1 → |m * t| ≤ 1 := fun t ht => by
    rw [abs_mul, abs_of_pos hm]
    exact mul_le_one₀ hm1 (abs_nonneg t) ht
  refine ⟨hk.isBandFamily.thinBand hm hm1, hk.mem, mul_pos hm hk.width_pos,
    (mul_le_of_le_one_left hk.width_pos.le hm1).trans_lt hk.width_lt, h0,
    by linarith [hk.two_mul_lt], fun s t hs ht' => ?_, fun s t ht' hp => ?_⟩
  · rw [thinBand_apply, hk.eq s _ (hs.trans_le hh) (ht t ht')]
    congr 3
    ring
  · obtain ⟨p, hp, e⟩ := hp
    rw [thinBand_apply] at e
    obtain ⟨n, hn⟩ := hk.exists_int s _ (ht t ht') ⟨p, box_subset J r hh hp, e⟩
    have h1 := apply_add_int_of_periodic (hk.isBandFamily.2.1 0) n (s - n) (m * t)
    rw [sub_add_cancel, ← e, hk.eq _ _ hn (ht t ht')] at h1
    have h2 : p.2 = c * (s - n) :=
      congrArg Prod.snd (hq.injOn (box_subset J r hh hp) (hk.band_mem_box hn (ht t ht')) h1)
    exact ⟨n, h2 ▸ abs_lt.2 hp.2⟩

/-- The strand next to the band. -/
theorem exists_nearest {D : Finset ℝ} (hD : D.Nonempty) (d : ℝ) :
    ∃ b ∈ D, ∀ x ∈ D, x ∈ uIcc d b → x = b := by
  obtain ⟨b, hb, hmin⟩ := D.exists_min_image (fun x => |x - d|) hD
  refine ⟨b, hb, fun x hx h => ?_⟩
  have h1 := hmin x hx
  obtain h2 | h2 := le_total d b
  · rw [uIcc_of_le h2] at h
    rw [abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (sub_nonneg.2 h.1)] at h1
    linarith [h.2]
  · rw [uIcc_of_ge h2] at h
    rw [abs_of_nonpos (sub_nonpos.2 h2), abs_of_nonpos (sub_nonpos.2 h.2)] at h1
    linarith [h.1]

/-- **A framed link slides off a thin slice of a box**, over a band that runs through the box. -/
theorem exists_clearSlice (hq : IsBox q J r h) (hk : IsThrough q J r h d w c k)
    {C : FramedLink (𝓡 3) M} {D : Finset ℝ} (hDJ : ↑D ⊆ J) (hd : d ∉ D) {ε : ℝ} (hε : 0 < ε)
    (hεr : ε < r) (hC : ∀ p ∈ box J r h, q p ∈ (C : Set M) ↔ p.1.1 ∈ D ∧ |p.1.2| ≤ ε)
    (hCk : Disjoint (C : Set M) (bandSet fun _ : Fin 1 => k)) {L : FramedLink (𝓡 3) M}
    (hL : (L : Set M) = (C : Set M) ∪ bandSet fun _ : Fin 1 => k) :
    ∃ (C' L' : FramedLink (𝓡 3) M) (m : ℝ), 0 < m ∧ m ≤ 1 ∧ IsLinkEquivalent L L' ∧
      (L' : Set M) = (C' : Set M) ∪ bandSet (thinBand m fun _ : Fin 1 => k) ∧
      Disjoint (C' : Set M) (bandSet (thinBand m fun _ : Fin 1 => k)) ∧
      (∀ p ∈ box J r (h / 16 ^ D.card), q p ∉ (C' : Set M)) ∧
      ∀ x, x ∉ q '' box J r h → x ∉ bandSet (fun _ : Fin 1 => k) →
        (x ∈ (C' : Set M) ↔ x ∈ (C : Set M)) := by
  induction hn : D.card generalizing D h w k C L with
  | zero =>
    rw [Finset.card_eq_zero] at hn
    subst hn
    refine ⟨C, L, 1, one_pos, le_rfl, .refl _, by rw [thinBand_one, hL], by rwa [thinBand_one],
      fun p hp h1 => ?_, fun _ _ _ => Iff.rfl⟩
    rw [pow_zero, div_one] at hp
    exact Finset.notMem_empty _ ((hC p hp).1 h1).1
  | succ n ih =>
    obtain ⟨b, hb, hbD⟩ := exists_nearest (D := D) (Finset.card_pos.1 (by omega)) d
    obtain ⟨C₁, L₁, h1, h2, h3, h4, h5⟩ := exists_strandSlide hq hk hDJ hb
      (fun h => hd (h ▸ hb)) hbD hε hεr hC hCk hL
    have hh : h / 16 ≤ h := by linarith [hk.pos]
    obtain ⟨C', L', m, h6, h7, h8, h9, h10, h11, h12⟩ := ih (hq.of_le hh)
      (hk.thin hq (by linarith [hk.pos]) hh (m := 1 / 4) (by norm_num) (by norm_num))
      (D := D.erase b) (fun x hx => hDJ (Finset.mem_of_mem_erase hx))
      (fun h => hd (Finset.mem_of_mem_erase h)) h4 h3 h2
      (by rw [Finset.card_erase_of_mem hb]; omega)
    have e : thinBand m (thinBand (1 / 4) fun _ : Fin 1 => k) =
      thinBand (1 / 4 * m) fun _ : Fin 1 => k := thinBand_thinBand _ _ _
    refine ⟨C', L', 1 / 4 * m, by positivity, by linarith, h1.trans _ _ _ h8, e ▸ h9, e ▸ h10,
      fun p hp => h11 p ?_, fun x hx hx' => (h12 x (fun h => hx (image_mono (box_subset J r hh) h))
        fun h => hx' (bandSet_thinBand_subset _ (by norm_num) (by norm_num) h)).trans (h5 x hx hx')⟩
    rwa [div_div, ← pow_succ']

/-! ### Another speed -/

/-- An increasing function of the line that preserves an interval and is steep at its midpoint. -/
theorem exists_steep {a : ℝ} (ha : 0 < a) (h0 : 0 < h) (hh : h' < h) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ z, 0 < deriv ψ z) ∧ (∀ z, ψ (-z) = -ψ z) ∧ ψ h = h ∧
      h' < ψ a := by
  have key : ∀ x : ℝ, 0 < x → Filter.Tendsto (fun m => Real.arctan (m * x)) Filter.atTop
      (𝓝 (Real.pi / 2)) := fun x hx => (tendsto_nhds_of_tendsto_nhdsWithin
    Real.tendsto_arctan_atTop).comp (Filter.tendsto_id.atTop_mul_const hx)
  have h1 : Filter.Tendsto (fun m => h * Real.arctan (m * a) / Real.arctan (m * h)) Filter.atTop
      (𝓝 h) := by
    have := ((key a ha).const_mul h).div (key h h0) (by positivity)
    rwa [mul_div_cancel_right₀ _ (by positivity)] at this
  obtain ⟨m, hm, hm0⟩ := ((h1.eventually_mem (Ioi_mem_nhds hh)).and
    (Filter.eventually_gt_atTop 0)).exists
  have h2 : 0 < Real.arctan (m * h) := Real.arctan_pos.2 (mul_pos hm0 h0)
  have hd : ∀ z, HasDerivAt (fun z => h * Real.arctan (m * z) / Real.arctan (m * h))
      (h * (1 / (1 + (m * z) ^ 2) * (m * 1)) / Real.arctan (m * h)) z := fun z =>
    ((((hasDerivAt_id z).const_mul m).arctan).const_mul h).div_const _
  refine ⟨fun z => h * Real.arctan (m * z) / Real.arctan (m * h), ?_, fun z => ?_, fun z => ?_, ?_,
    hm⟩
  · exact ContDiff.div_const
      (contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id))) _
  · rw [(hd z).deriv]
    positivity
  · show h * Real.arctan (m * -z) / _ = -(h * Real.arctan (m * z) / _)
    rw [mul_neg, Real.arctan_neg]
    ring
  · exact mul_div_cancel_right₀ _ h2.ne'

variable {ψ : ℝ → ℝ}

/-- An odd strictly increasing function that fixes `h` has a value less than `h` in absolute value
exactly at the points less than `h` in absolute value. -/
theorem abs_lt_iff_of_odd (hψ : StrictMono ψ) (ho : ∀ z, ψ (-z) = -ψ z) (hh : ψ h = h) (z : ℝ) :
    |ψ z| < h ↔ |z| < h := by
  rw [abs_lt, abs_lt]
  nth_rewrite 1 [← hh]
  nth_rewrite 2 [← hh]
  rw [← ho, hψ.lt_iff_lt, hψ.lt_iff_lt]

/-- A box may be run through with another speed. -/
theorem IsBox.comp (hq : IsBox q J r h) (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ z, 0 < deriv ψ z)
    (ho : ∀ z, ψ (-z) = -ψ z) (hh : ψ h = h) : IsBox (fun p => q (p.1, ψ p.2)) J r h := by
  have hm := strictMono_of_deriv_pos hd
  have hbox : ∀ p ∈ box J r h, (p.1, ψ p.2) ∈ box J r h := fun p hp =>
    ⟨hp.1, abs_lt.1 ((abs_lt_iff_of_odd hm ho hh _).2 (abs_lt.2 hp.2))⟩
  refine ⟨hq.isOpen, hq.ordConnected, fun p hp => ?_, fun p hp p' hp' e => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => (p.1, ψ p.2) :=
      contDiff_fst.prodMk (hψ.comp contDiff_snd)
    have h2 : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => (p.1, ψ p.2))
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod
          ((ContinuousLinearMap.toSpanSingleton ℝ (deriv ψ p.2)).comp (.snd ℝ (ℝ × ℝ) ℝ))) p :=
      hasFDerivAt_fst.prodMk (((hψ.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p
        hasFDerivAt_snd)
    refine IsLocalDiffeomorphAt.comp (𝓡 3) M (Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Filter.Eventually.of_forall fun _ => h1.contDiffAt) h2 ⟨?_, fun v => ?_⟩)
      (hq.isLocalDiffeomorphAt _ (hbox p hp))
    · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨h3, h4⟩ := Prod.mk.inj hv
      exact Prod.ext h3 ((smul_eq_zero.1 h4).resolve_right (hd p.2).ne')
    · exact ⟨(v.1, v.2 / deriv ψ p.2), Prod.ext rfl (div_mul_cancel₀ _ (hd p.2).ne')⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (hq.injOn (hbox p hp) (hbox p' hp') e)
    exact Prod.ext h1 (hm.injective h2)

/-- A band that runs through a box, with another speed. -/
theorem IsThrough.exists_comp (hk : IsThrough q J r h d w c k) (hψ : ContDiff ℝ ∞ ψ)
    (hd : ∀ z, 0 < deriv ψ z) (ho : ∀ z, ψ (-z) = -ψ z) (hh : ψ h = h) :
    ∃ k', IsThrough (fun p => q (p.1, ψ p.2)) J r h d w c k' ∧
      ∀ m, bandSet (thinBand m fun _ : Fin 1 => k') = bandSet (thinBand m fun _ : Fin 1 => k) := by
  have hm := strictMono_of_deriv_pos hd
  have hc := hk.speed_pos
  have h0 := hk.window_pos
  have h1 : h / c < 1 / 2 := by
    rw [div_lt_iff₀ hc]
    linarith [hk.two_mul_lt]
  have h2 : ψ (c * (h / c)) / c = h / c := by rw [mul_div_cancel₀ _ hc.ne', hh]
  have h3 : ψ (c * -(h / c)) / c = -(h / c) := by rw [mul_neg, ho, neg_div, h2]
  have hd' : ∀ s, HasDerivAt (fun s => ψ (c * s) / c) (deriv ψ (c * s) * (c * 1) / c) s := fun s =>
    (HasDerivAt.comp s (hψ.differentiable (by simp) (c * s)).hasDerivAt
      ((hasDerivAt_id s).const_mul c)).div_const c
  obtain ⟨ρ, h4, h5, h6, h7, -, h8, -⟩ := hk.isBandFamily.exists_lengthwise_window
    (φ := fun _ s => ψ (c * s) / c) (lo := fun _ => -(h / c)) (hi := fun _ => h / c)
    (c := fun _ => -(1 / 2)) (d := fun _ => 1 / 2)
    (fun _ => (hψ.comp (contDiff_const.mul contDiff_id)).div_const c)
    (fun _ s _ => by
      rw [(hd' s).deriv]
      have := hd (c * s)
      positivity) (fun _ => by linarith) (fun _ => by linarith) (fun _ => h1) (fun _ => by norm_num)
    (fun _ => by rw [h3]; linarith) (fun _ => by rw [h2]; linarith)
  have h9 := strictMono_of_deriv_pos (h5 0)
  have h10 : ∀ s, |c * s| < h → c * ρ 0 s = ψ (c * s) := fun s hs => by
    rw [abs_mul, abs_of_pos hc, mul_comm, ← lt_div_iff₀ hc] at hs
    rw [h7 0 s ⟨(abs_lt.1 hs).1.le, (abs_lt.1 hs).2.le⟩, mul_div_cancel₀ _ hc.ne']
  refine ⟨fun p => k (ρ 0 p.1, p.2), ⟨?_, hk.mem, hk.width_pos, hk.width_lt, hk.pos, hk.two_mul_lt,
    fun s t hs ht => ?_, fun s t ht hp => ?_⟩, fun m => ?_⟩
  · convert h8 using 3 with i
    rw [Subsingleton.elim i 0]
  · have h11 := h10 s hs
    show k (ρ 0 s, t) = q ((d, w * t), ψ (c * s))
    rw [← h11, hk.eq _ _ (by rwa [h11, abs_lt_iff_of_odd hm ho hh]) ht]
  · obtain ⟨p, hp, e⟩ := hp
    obtain ⟨n, hn⟩ := hk.exists_int (ρ 0 s) t ht ⟨(p.1, ψ p.2), ⟨hp.1, abs_lt.1
      ((abs_lt_iff_of_odd hm ho hh _).2 (abs_lt.2 hp.2))⟩, e⟩
    have h11 := SmoothReparam.apply_add_intCast (h6 0) s (-n)
    have h12 := (h7 0 (h / c) ⟨by linarith, le_rfl⟩).trans h2
    have h13 := (h7 0 (-(h / c)) ⟨le_rfl, by linarith⟩).trans h3
    refine ⟨n, ?_⟩
    rw [abs_mul, abs_of_pos hc, mul_comm, ← lt_div_iff₀ hc, abs_lt] at hn ⊢
    rw [Int.cast_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h11
    exact ⟨h9.lt_iff_lt.1 (by rw [h11, h13]; exact hn.1),
      h9.lt_iff_lt.1 (by rw [h11, h12]; exact hn.2)⟩
  · exact bandSet_comp_lengthwise (thinBand m fun _ : Fin 1 => k) (ρ := fun _ => ρ 0)
      (fun _ => (h4 0).continuous) fun _ => h6 0

/-- **A framed link slides off a box**, over a band that runs through the box.  The band stays in
its place and becomes thinner; outside the box the other components change only near the band. -/
theorem exists_slideOff (hq : IsBox q J r h) (hk : IsThrough q J r h d w c k)
    {C : FramedLink (𝓡 3) M} {D : Finset ℝ} (hDJ : ↑D ⊆ J) (hd : d ∉ D) {ε : ℝ} (hε : 0 < ε)
    (hεr : ε < r) (hh : h' < h)
    (hC : ∀ p ∈ box J r h, q p ∈ (C : Set M) ↔ p.1.1 ∈ D ∧ |p.1.2| ≤ ε)
    (hCk : Disjoint (C : Set M) (bandSet fun _ : Fin 1 => k)) {L : FramedLink (𝓡 3) M}
    (hL : (L : Set M) = (C : Set M) ∪ bandSet fun _ : Fin 1 => k) :
    ∃ (C' L' : FramedLink (𝓡 3) M) (m : ℝ), 0 < m ∧ m ≤ 1 ∧ IsLinkEquivalent L L' ∧
      (L' : Set M) = (C' : Set M) ∪ bandSet (thinBand m fun _ : Fin 1 => k) ∧
      Disjoint (C' : Set M) (bandSet (thinBand m fun _ : Fin 1 => k)) ∧
      (∀ p ∈ box J r h', q p ∉ (C' : Set M)) ∧
      ∀ x, x ∉ q '' box J r h → x ∉ bandSet (fun _ : Fin 1 => k) →
        (x ∈ (C' : Set M) ↔ x ∈ (C : Set M)) := by
  obtain ⟨ψ, hψ, hψd, hψo, hψh, hψa⟩ := exists_steep (a := h / 16 ^ D.card)
    (div_pos hk.pos (by positivity)) hk.pos hh
  have hm := strictMono_of_deriv_pos hψd
  obtain ⟨k', hk', e⟩ := hk.exists_comp hψ hψd hψo hψh
  have e1 := e 1
  rw [thinBand_one, thinBand_one] at e1
  have hbox : ∀ p ∈ box J r h, (p.1, ψ p.2) ∈ box J r h := fun p hp =>
    ⟨hp.1, abs_lt.1 ((abs_lt_iff_of_odd hm hψo hψh _).2 (abs_lt.2 hp.2))⟩
  obtain ⟨C', L', m, h1, h2, h3, h4, h5, h6, h7⟩ := exists_clearSlice
    (hq.comp hψ hψd hψo hψh) hk' hDJ hd hε hεr (fun p hp => hC _ (hbox p hp)) (e1 ▸ hCk)
    (e1 ▸ hL)
  refine ⟨C', L', m, h1, h2, h3, e m ▸ h4, e m ▸ h5, fun p hp => ?_, fun x hx hx' =>
    h7 x (fun ⟨p, hp, hpx⟩ => hx ⟨_, hbox p hp, hpx⟩) (e1 ▸ hx')⟩
  set a := h / 16 ^ D.card
  have ha : 0 ≤ a := by have := hk.pos; positivity
  obtain ⟨z, hz, hzp⟩ := intermediate_value_Ioo (show -a ≤ a by linarith) hψ.continuous.continuousOn
    (show p.2 ∈ Ioo (ψ (-a)) (ψ a) from
      ⟨by rw [hψo]; linarith [hp.2.1], by linarith [hp.2.2]⟩)
  have := h6 (p.1, z) ⟨hp.1, hz⟩
  rwa [hzp] at this

end FurtherNotions.KirbySlide

end
