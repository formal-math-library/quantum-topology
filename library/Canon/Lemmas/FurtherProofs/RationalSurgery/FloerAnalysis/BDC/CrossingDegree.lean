/-
The degree of a self-map of the circle as a signed count of the points over -1.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surface.TwistTransvection.Crossing

/-!
# Degree as a signed count

Let a self-map of the circle take the value `-1` at finitely many points, and pass it at each of
them in one of the two directions.  Then its degree is the number of passages in the positive
direction minus the number in the negative one: over one period the integer part of a lift,
shifted by half a turn, jumps by the sign at each of the points and is constant elsewhere.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, proof of
Corollary 1.2, where intersection numbers of circles are sums of local signs.

## Main results

* `FloerAnalysis.BDC.degree_eq_sum_of_crossings`.
-/

noncomputable section

open Set Filter Topology Real Function

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BDC

/-- A continuous real function without integer values on an interval has constant integer part. -/
theorem floor_eq_of_forall_ne {G : ℝ → ℝ} (hG : Continuous G) {x y : ℝ} (hxy : x ≤ y)
    (hne : ∀ t ∈ Icc x y, ∀ n : ℤ, G t ≠ n) : ⌊G x⌋ = ⌊G y⌋ := by
  by_contra hcon
  rcases lt_or_gt_of_ne hcon with h | h
  · obtain ⟨t, ht, htn⟩ := intermediate_value_Icc hxy hG.continuousOn
      (show (⌊G y⌋ : ℝ) ∈ Icc (G x) (G y) from
        ⟨(Int.lt_floor_add_one _).le.trans (by exact_mod_cast h), Int.floor_le _⟩)
    exact hne t ht _ htn
  · obtain ⟨t, ht, htn⟩ := intermediate_value_Icc' hxy hG.continuousOn
      (show (⌊G x⌋ : ℝ) ∈ Icc (G y) (G x) from
        ⟨(Int.lt_floor_add_one _).le.trans (by exact_mod_cast h), Int.floor_le _⟩)
    exact hne t ht _ htn

/-- The sine of a full turn times a small nonzero number has its sign. -/
theorem pos_of_mul_sin_pos {x e : ℝ} (hx : |x| < 1 / 2) (h : 0 < e * Real.sin (2 * π * x)) :
    0 < e * x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have hπ := Real.pi_pos
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · have : Real.sin (2 * π * x) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
    nlinarith
  · simp at h
  · have : 0 < Real.sin (2 * π * x) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    nlinarith

/-- **Degree as a signed count.**  If a self-map of the circle is `-1` exactly at the points
`z i` and, run counterclockwise, passes it there upwards for `σ i = 1` and downwards for
`σ i = -1`, then its degree is the sum of the `σ i`. -/
theorem degree_eq_sum_of_crossings {φ : C(Circle, Circle)} {ι : Type*} [Fintype ι]
    (z : ι → Circle) (hz : Injective z) (hroot : ∀ w, φ w = -1 ↔ w ∈ range z) (σ : ι → ℤˣ)
    (hr : ∀ i t, Circle.exp t = z i →
      ∀ᶠ u in 𝓝[>] t, ((σ i : ℤ) : ℝ) * (φ (Circle.exp u) : ℂ).im < 0)
    (hl : ∀ i t, Circle.exp t = z i →
      ∀ᶠ u in 𝓝[<] t, 0 < ((σ i : ℤ) : ℝ) * (φ (Circle.exp u) : ℂ).im) :
    Circle.degree φ = ∑ i, (σ i : ℤ) := by
  classical
  obtain ⟨F, hF⟩ := Circle.exists_lift φ
  have hπ := Real.pi_pos
  let G : ℝ → ℝ := fun t => (F t - π) / (2 * π)
  have hG : Continuous G := (F.continuous.sub continuous_const).div_const _
  have hint : ∀ t, φ (Circle.exp t) = -1 ↔ ∃ n : ℤ, G t = n := fun t => by
    rw [← hF t, Circle.exp_eq_neg_one_iff]
    refine exists_congr fun n => ?_
    simp only [G]
    rw [div_eq_iff (by positivity)]
    constructor <;> intro h <;> linarith
  have him : ∀ t, (φ (Circle.exp t) : ℂ).im = -Real.sin (2 * π * G t) := fun t => by
    rw [← hF t, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      show 2 * π * G t = F t - π by simp only [G]; field_simp, Real.sin_sub_pi, neg_neg]
  -- a period that starts off the points, and the parameters of the points in it
  obtain ⟨a, ha⟩ : ∃ a : ℝ, Circle.exp a ∉ range z := by
    by_contra hall
    push Not at hall
    have hinf : (Circle.exp '' Ioo 0 π).Infinite :=
      (Ioo_infinite hπ).image fun x hx y hy hxy => by
        obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hxy
        have h1 : (n : ℝ) < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
        have h2 : (-1 : ℝ) < n := by nlinarith [hx.1, hx.2, hy.1, hy.2]
        obtain rfl : n = 0 := by
          have : n < 1 := by exact_mod_cast h1
          have : -1 < n := by exact_mod_cast h2
          omega
        simpa using hn
    exact hinf ((finite_range z).subset fun _ ⟨t, _, ht⟩ => ht ▸ hall t)
  have hper : ∀ i, ∃ t ∈ Ioo a (a + 2 * π), Circle.exp t = z i := fun i => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective (z i)
    refine ⟨toIcoMod (by positivity : (0 : ℝ) < 2 * π) a t, ?_, ?_⟩
    · have h1 := toIcoMod_mem_Ico (by positivity : (0 : ℝ) < 2 * π) a t
      refine ⟨lt_of_le_of_ne h1.1 fun h => ha ⟨i, ?_⟩, h1.2⟩
      rw [← ht, h, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Circle.periodic_exp.sub_int_mul_eq]
    · rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Circle.periodic_exp.sub_int_mul_eq, ht]
  choose T hT hTz using hper
  have hTi : Injective T := fun i i' h => hz (by rw [← hTz, h, hTz])
  have hG0 : ∀ i, ∃ n : ℤ, G (T i) = n := fun i => (hint _).1 ((hroot _).2 ⟨i, (hTz i).symm⟩)
  have honly : ∀ t ∈ Icc a (a + 2 * π), ∀ n : ℤ, G t = n → ∃ i, t = T i := by
    intro t ht n hn
    obtain ⟨i, hi⟩ := (hroot _).1 ((hint t).2 ⟨n, hn⟩)
    refine ⟨i, ?_⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hi.symm.trans (hTz i).symm)
    have h1 : (k : ℝ) < 1 := by nlinarith [ht.2, (hT i).1]
    have h2 : (-1 : ℝ) < k := by nlinarith [ht.1, (hT i).2]
    obtain rfl : k = 0 := by
      have : k < 1 := by exact_mod_cast h1
      have : -1 < k := by exact_mod_cast h2
      omega
    simpa using hk
  -- the jumps
  have key : ∀ s : Finset ι, ∀ b ∈ Icc a (a + 2 * π), (∀ i, i ∈ s ↔ T i < b) →
      (∀ i, T i ≠ b) → ⌊G b⌋ - ⌊G a⌋ = ∑ i ∈ s, (σ i : ℤ) := by
    intro s
    induction s using Finset.strongInduction with | _ s ih => ?_
    intro b hb hs hbT
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.sum_empty, sub_eq_zero]
      refine (floor_eq_of_forall_ne hG hb.1 fun t ht n hn => ?_).symm
      obtain ⟨i, rfl⟩ := honly t ⟨ht.1, ht.2.trans hb.2⟩ n hn
      simpa using (hs i).2 (lt_of_le_of_ne ht.2 (hbT i))
    obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image T hne
    have hlt : T i₀ < b := (hs i₀).1 hi₀
    obtain ⟨n, hn⟩ := hG0 i₀
    have hnear : ∀ᶠ u in 𝓝 (T i₀), |G u - n| < 1 / 2 := by
      have h := hG.continuousAt (x := T i₀)
      rw [ContinuousAt, hn] at h
      exact h.eventually (eventually_abs_sub_lt _ (by norm_num : (0 : ℝ) < 1 / 2))
    have hoth : ∀ᶠ u in 𝓝 (T i₀), ∀ i, T i < T i₀ → T i < u := by
      refine eventually_all.2 fun i => ?_
      by_cases h : T i < T i₀
      · exact (eventually_gt_nhds h).mono fun u hu _ => hu
      · exact Eventually.of_forall fun u h' => absurd h' h
    obtain ⟨u, ⟨⟨hul, hua⟩, hun, huo⟩, hu0⟩ := (((((hl i₀ _ (hTz i₀)).and
      ((eventually_gt_nhds (hT i₀).1).filter_mono nhdsWithin_le_nhds))).and
      ((hnear.and hoth).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    obtain ⟨v, ⟨⟨hvr, hvb⟩, hvn⟩, hv0⟩ := ((((hr i₀ _ (hTz i₀)).and
      ((eventually_lt_nhds hlt).filter_mono nhdsWithin_le_nhds))).and
      (hnear.filter_mono nhdsWithin_le_nhds) |>.and self_mem_nhdsWithin).exists
    replace hu0 : u < T i₀ := hu0
    replace hv0 : T i₀ < v := hv0
    have htail : ⌊G v⌋ = ⌊G b⌋ := floor_eq_of_forall_ne hG hvb.le fun t ht m hm => by
      obtain ⟨i, rfl⟩ := honly t ⟨by linarith [ht.1, (hT i₀).1], ht.2.trans hb.2⟩ m hm
      have := hmax i ((hs i).2 (lt_of_le_of_ne ht.2 (hbT i)))
      linarith [ht.1]
    have hu' : ∀ i, i ∈ s.erase i₀ ↔ T i < u := fun i => by
      rw [Finset.mem_erase, hs]
      refine ⟨fun ⟨hii, hib⟩ => huo i ?_, fun h => ⟨?_, by linarith⟩⟩
      · exact lt_of_le_of_ne (hmax i ((hs i).2 hib)) fun e => hii (hTi e)
      · rintro rfl
        linarith
    have hhead := ih _ (Finset.erase_ssubset hi₀) u ⟨hua.le, by linarith [hb.2]⟩ hu'
      fun i e => by
        rcases lt_trichotomy (T i) (T i₀) with h | h | h
        · exact absurd e (huo i h).ne
        · linarith
        · linarith
    have hsin : ∀ t : ℝ, Real.sin (2 * π * (G t - n)) = -(φ (Circle.exp t) : ℂ).im := fun t => by
      rw [him, neg_neg, show 2 * π * (G t - n) = 2 * π * G t - n * (2 * π) by ring,
        Real.sin_sub_int_mul_two_pi]
    have hsu := pos_of_mul_sin_pos hun (e := -((σ i₀ : ℤ) : ℝ)) (by rw [hsin]; linarith)
    have hsv := pos_of_mul_sin_pos hvn (e := ((σ i₀ : ℤ) : ℝ)) (by rw [hsin]; linarith)
    have hjump : ⌊G v⌋ - ⌊G u⌋ = (σ i₀ : ℤ) := by
      obtain ⟨hu1, hu2⟩ := abs_lt.1 hun
      obtain ⟨hv1, hv2⟩ := abs_lt.1 hvn
      rcases Int.units_eq_one_or (σ i₀) with e | e <;> rw [e] at hsu hsv ⊢ <;> simp at hsu hsv
      · have e1 : ⌊G v⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
        have e2 : ⌊G u⌋ = n - 1 :=
          Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
        rw [e1, e2]
        simp
      · have e1 : ⌊G v⌋ = n - 1 :=
          Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
        have e2 : ⌊G u⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
        rw [e1, e2]
        simp
    rw [← Finset.sum_erase_add s _ hi₀, ← hhead, ← hjump, htail]
    ring
  have hend : G (a + 2 * π) = G a + Circle.degree φ := by
    simp only [G, Circle.lift_add_two_pi F.continuous hF a]
    field_simp
    ring
  have h := key Finset.univ (a + 2 * π) ⟨by linarith, le_rfl⟩
    (fun i => iff_of_true (Finset.mem_univ i) (hT i).2) fun i => (hT i).2.ne
  rw [hend, Int.floor_add_intCast, add_sub_cancel_left] at h
  exact h

end FurtherProofs.RationalSurgery.FloerAnalysis.BDC
