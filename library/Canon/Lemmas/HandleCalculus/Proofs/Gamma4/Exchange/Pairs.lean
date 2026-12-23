/-
Values on the two sides of a time with pairs of tangencies on common levels correspond.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.PairShifts
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Crossing

/-!
# Passing a bad time

At times near one with non-degenerate pairs on some levels, and no two tangencies on one level at
other times, each pair has an order. Shifts increase it and then do not depend on the time; all
orders correspond at the middle time. So the values at any two nearby times correspond.

## Main results

* `HandleCalculus.Gamma4.exists_between`
* `HandleCalculus.Gamma4.exists_markingEquiv_of_pairs`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- Two disjoint sets of at most one height each, near a level, are parted by a level near it, in
one of the two orders. -/
theorem exists_between {c e : ℝ} (he : 0 < e) {P N : Set ℝ} (hP : ∀ p ∈ P, |p - c| < e)
    (hN : ∀ q ∈ N, |q - c| < e) (hP1 : P.Subsingleton) (hN1 : N.Subsingleton)
    (hd : ∀ p ∈ P, p ∉ N) :
    ∃ m o : ℝ, |m - c| < 2 * e ∧ (o = 1 ∨ o = -1) ∧ (∀ p ∈ P, 0 < (p - m) * o) ∧
      ∀ q ∈ N, (q - m) * o < 0 := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · rcases N.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · exact ⟨c, 1, by simpa using he, .inl rfl, fun _ h => h.elim, fun _ h => h.elim⟩
    · refine ⟨q + e, 1, ?_, .inl rfl, fun _ h => h.elim, fun q' hq' => ?_⟩
      · have := abs_lt.1 (hN q hq)
        rw [abs_lt]
        constructor <;> linarith
      · rw [hN1 hq' hq, mul_one]
        linarith
  obtain ⟨hp1, hp2⟩ := abs_lt.1 (hP p hp)
  rcases N.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · refine ⟨p - e, 1, ?_, .inl rfl, fun p' hp' => ?_, fun _ h => h.elim⟩
    · rw [abs_lt]
      constructor <;> linarith
    · rw [hP1 hp' hp, mul_one]
      linarith
  obtain ⟨hq1, hq2⟩ := abs_lt.1 (hN q hq)
  have hpq : p ≠ q := fun e => hd p hp (e ▸ hq)
  have hm : |(p + q) / 2 - c| < 2 * e := by rw [abs_lt]; constructor <;> linarith
  rcases hpq.lt_or_gt with h | h
  · refine ⟨(p + q) / 2, -1, hm, .inr rfl, fun p' hp' => ?_, fun q' hq' => ?_⟩
    · rw [hP1 hp' hp]; linarith
    · rw [hN1 hq' hq]; linarith
  · refine ⟨(p + q) / 2, 1, hm, .inl rfl, fun p' hp' => ?_, fun q' hq' => ?_⟩
    · rw [hP1 hp' hp]; linarith
    · rw [hN1 hq' hq]; linarith

/-- **Passing a time with pairs on common levels.** -/
theorem exists_markingEquiv_of_pairs {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ)
    (hpos : ∀ t, IsPositive (Φ t)) (t₀ : ℝ)
    (hfin : {x | ∃ τ, IsTangency (Φ t₀ '' unitBall) x τ}.Finite)
    (htwo : ∀ x τ y υ z ρ, IsTangency (Φ t₀ '' unitBall) x τ →
      IsTangency (Φ t₀ '' unitBall) y υ → IsTangency (Φ t₀ '' unitBall) z ρ →
      x.2 = y.2 → x.2 = z.2 → x = y ∨ x = z ∨ y = z)
    (hnd : ∀ x τ y υ, IsTangency (Φ t₀ '' unitBall) x τ → IsTangency (Φ t₀ '' unitBall) y υ →
      x.2 = y.2 → x ≠ y → ∀ w : ℂ × ℝ, fderiv ℝ (ballFun (Φ t₀)) x w = 0 →
        (∀ v : ℂ, fderiv ℝ (fderiv ℝ (ballFun (Φ t₀))) x w (v, 0) = 0) → w = 0)
    (hev : ∀ᶠ t in 𝓝[≠] t₀, ∀ x τ y υ, IsTangency (Φ t '' unitBall) x τ →
      IsTangency (Φ t '' unitBall) y υ → x.2 = y.2 → x = y)
    (hnone : ∀ A, ¬ IsValid A (Φ t₀ '' unitBall)) :
    ∃ ε > 0, ∀ t t' : ℝ, |t - t₀| < ε → |t' - t₀| < ε → ∀ (B B' : Finset ℝ)
      (φ φ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)), IsValid B (Φ t '' unitBall) →
      IsValid B' (Φ t' '' unitBall) → IsValueOn B (Φ t '' unitBall) φ →
      IsValueOn B' (Φ t' '' unitBall) φ' →
      MarkingEquiv (φ.trans ((Φ t).symm.trans (Φ t'))) φ' := by
  classical
  obtain ⟨T, r, σ₀, V, hT, hr, hσ₀, -, hsep, hV, hVi, hV0, -, -, -, hshift, hcls⟩ :=
    exists_shifts hΦ hfin isOpen_univ fun _ _ _ => mem_univ _
  obtain ⟨G, η, hη, hmargin⟩ := exists_margin hfin
  have hm := hmargin η hη le_rfl
  set sg : T → ℝ := fun i =>
    if ∃ τ, 0 < τ ∧ IsTangency (Φ t₀ '' unitBall) (i : ℂ × ℝ) τ then 1 else -1
  set O : Finset ℝ := (T.filter fun i => ∃ τ j υ, IsTangency (Φ t₀ '' unitBall) i τ ∧
    IsTangency (Φ t₀ '' unitBall) j υ ∧ i.2 = j.2 ∧ τ * υ < 0).image Prod.snd
  set W := min σ₀ (η / 8)
  have hW : 0 < W := lt_min hσ₀ (by linarith)
  have hsame : ∀ {i j : ℂ × ℝ}, i ∈ T → j ∈ T → dist i j < 2 * r → i = j := fun hi hj hd =>
    by_contra fun hne => (hsep _ hi _ hj hne).not_gt hd
  have hsign : ∀ (i : T) τ, IsTangency (Φ t₀ '' unitBall) (i : ℂ × ℝ) τ → 0 < sg i * τ := by
    intro i τ hi
    simp only [sg]
    split
    · next h =>
      obtain ⟨τ', hτ', hi'⟩ := h
      rw [one_mul]
      exact (mul_pos_iff_of_pos_left hτ').1 (hi'.mul_pos hi)
    · next h =>
      rcases (left_ne_zero_of_mul (hi.mul_pos hi).ne').lt_or_gt with h' | h'
      · linarith
      · exact absurd ⟨τ, h', hi⟩ h
  have hP : IsPairShifts (Φ t₀) V G O η sg W := by
    refine ⟨hpos t₀, hm, hV, hVi, hV0, hW, by linarith [min_le_right σ₀ (η / 8)],
      fun i => by simp only [sg]; split <;> simp, hsign,
      fun i τ j υ hi hj hij hneg => Finset.mem_image.2
        ⟨i, Finset.mem_filter.2 ⟨(hT i).2 ⟨τ, hi⟩, τ, j, υ, hi, hj, hij, hneg⟩, rfl⟩,
      fun c hc => ?_, fun s hs z τ => ?_, fun s hs i => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨-, τ, j, υ, hiτ, hjυ, hij, hneg⟩ := Finset.mem_filter.1 hi
      obtain ⟨x, τx, y, τy, hx, hy, hτx, hτy, hxc, hyc⟩ : ∃ x τx y τy,
          IsTangency (Φ t₀ '' unitBall) x τx ∧ IsTangency (Φ t₀ '' unitBall) y τy ∧
          0 < τx ∧ τy < 0 ∧ x.2 = i.2 ∧ y.2 = i.2 := by
        rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [⟨i, τ, j, υ, hiτ, hjυ, h1, h2, rfl, hij.symm⟩,
          ⟨j, υ, i, τ, hjυ, hiτ, h2, h1, hij.symm, rfl⟩]
      have hxy : x ≠ y := fun e => by
        have := (e ▸ hx).mul_pos hy
        nlinarith
      refine ⟨x, y, hxc, hyc, ⟨τx, hτx, hx⟩, ⟨τy, hτy, hy⟩, fun z ρ hz hzc => ?_, ?_⟩
      · rcases htwo x τx y τy z ρ hx hy hz (hxc.trans hyc.symm) (hxc.trans hzc.symm) with e | e | e
        · exact absurd e hxy
        · subst e
          exact .inl ⟨(mul_pos_iff_of_pos_left hτx).1 (hx.mul_pos hz), rfl⟩
        · subst e
          exact .inr ⟨neg_of_mul_pos_right (hy.mul_pos hz) hτy.le, rfl⟩
      · rintro z (rfl | rfl)
        exacts [hnd z τx y τy hx hy (hxc.trans hyc.symm) hxy,
          hnd z τy x τx hy hx (hyc.trans hxc.symm) hxy.symm]
    · rw [hcls.self_of_nhds s (hs.trans (min_le_left _ _)) z τ]
      refine ⟨fun ⟨i, y, hy, hyi, e⟩ => ?_, fun ⟨i, hi, e⟩ => ⟨i, i, hi, by simpa using hr, e⟩⟩
      have hyi' : y = (i : ℂ × ℝ) := hsame ((hT y).2 ⟨τ, hy⟩) i.2 (by linarith)
      exact ⟨i, hyi' ▸ hy, hyi' ▸ e⟩
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with p hp
      exact hshift s (hs.trans (min_le_left _ _)) i p (mem_ball.1 hp)
  -- near a point of a pair there is one tangency at most
  have huniq : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝 t₀, ∀ i : T, (i : ℂ × ℝ).2 ∈ O → ∀ y τ y' τ',
      IsTangency (Φ t '' unitBall) y τ → IsTangency (Φ t '' unitBall) y' τ' →
      dist y (i : ℂ × ℝ) < e → dist y' (i : ℂ × ℝ) < e → y = y' := by
    have hN : ∀ i : T, ∃ δ > 0, (i : ℂ × ℝ).2 ∈ O → ∀ᶠ t in 𝓝 t₀, ∀ y τ y' τ',
        IsTangency (Φ t '' unitBall) y τ → IsTangency (Φ t '' unitBall) y' τ' →
        dist y (i : ℂ × ℝ) < δ → dist y' (i : ℂ × ℝ) < δ → y = y' := fun i => by
      by_cases hiO : (i : ℂ × ℝ).2 ∈ O
      · obtain ⟨x, y, -, -, -, -, hxy, hndxy⟩ := hP.level _ hiO
        obtain ⟨τ, hτ⟩ := (hT i).1 i.2
        obtain ⟨N, hN, hu⟩ := eventually_unique_tangency hΦ
          (hndxy i ((hxy i τ hτ rfl).imp And.right And.right))
        obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 hN
        exact ⟨δ, hδ, fun _ => hu.mono fun t ht y τ y' τ' hy hy' h1 h2 =>
          ht y τ y' τ' hy hy' (hδN h1) (hδN h2)⟩
      · exact ⟨1, one_pos, fun h => absurd h hiO⟩
    choose δ hδ hδu using hN
    filter_upwards [eventually_all.2 fun i : T =>
      nhdsWithin_le_nhds (eventually_lt_nhds (hδ i))] with e he
    refine eventually_all.2 fun i => ?_
    by_cases hiO : (i : ℂ × ℝ).2 ∈ O
    · filter_upwards [hδu i hiO] with t ht _ y τ y' τ' hy hy' h1 h2
      exact ht y τ y' τ' hy hy' (h1.trans (he i)) (h2.trans (he i))
    · exact .of_forall fun _ h => absurd h hiO
  obtain ⟨e, ⟨⟨huni, her⟩, heη⟩, he : 0 < e⟩ :=
    (((huniq.and (nhdsWithin_le_nhds (eventually_lt_nhds hr))).and
      (nhdsWithin_le_nhds (eventually_lt_nhds (show 0 < η / 4 by linarith)))).and
      self_mem_nhdsWithin).exists
  -- the shifted balls at nearby times
  let amount : (O → Bool) → ℝ → ℝ := fun b c =>
    if h : c ∈ O then if b ⟨c, h⟩ then W else -W else W
  have hamount : ∀ b, ∀ c ∈ O, |amount b c| = W := fun b c hc => by
    simp only [amount, dif_pos hc]
    split <;> simp [abs_of_pos hW]
  have hlevels : ∀ b, IsValid (G ∪ O) ((Φ t₀).trans (V (pairShift O sg (amount b))) '' unitBall) :=
    fun b => hP.isValid (fun c hc => (hamount b c hc).le) fun c hc h0 => by
      simpa [h0, hW.ne] using hamount b c hc
  have hmove : ∀ᶠ t in 𝓝 t₀, ∀ b : O → Bool,
      SameValue ((Φ t).trans (V (pairShift O sg (amount b))))
        ((Φ t₀).trans (V (pairShift O sg (amount b)))) := by
    refine eventually_all.2 fun b => ?_
    obtain ⟨ε, hε, h⟩ := exists_sameValue_of_isValid
      (hΦ.trans_const (V (pairShift O sg (amount b))))
      (fun t => (hpos t).trans (isPositive_shift hV hVi hV0 _)) (hlevels b)
    filter_upwards [ball_mem_nhds t₀ hε] with t ht
    exact h t t₀ ht (by simpa using hε)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((((hcls.and
    (eventually_near_signs hΦ hfin he)).and huni).and hmove).and
    (eventually_nhdsWithin_iff.1 hev))
  set Z := (Φ t₀).trans (V (pairShift O sg fun _ => W))
  have hposV : ∀ t s, IsPositive ((Φ t).trans (V s)) := fun t s =>
    (hpos t).trans (isPositive_shift hV hVi hV0 s)
  have hZv : IsValid (G ∪ O) (Z '' unitBall) :=
    hP.isValid (fun _ _ => (abs_of_pos hW).le) fun _ _ => hW.ne'
  have main : ∀ t, |t - t₀| < ε → t ≠ t₀ → SameValue (Φ t) Z := by
    intro t htε ht
    obtain ⟨⟨⟨⟨hclt, hnear⟩, hun⟩, hmv⟩, hno⟩ := hball (show dist t t₀ < ε from htε)
    have hno := hno ht
    have hsg : ∀ (i : T) y τ, IsTangency (Φ t '' unitBall) y τ → dist y (i : ℂ × ℝ) < r →
        dist y (i : ℂ × ℝ) < e ∧ (sg i = 1 → 0 < τ) ∧ (sg i = -1 → τ < 0) := fun i y τ hy hyi => by
      obtain ⟨j, τj, hj, hyj, hjτ⟩ := hnear y τ hy
      obtain rfl : (i : ℂ × ℝ) = j := hsame i.2 ((hT j).2 ⟨τj, hj⟩) (by
        linarith [dist_triangle_left (i : ℂ × ℝ) j y])
      have h1 := hsign i τj hj
      exact ⟨hyj, fun e1 => (mul_pos_iff_of_pos_left (by simpa [e1] using h1)).1 hjτ,
        fun e1 => neg_of_mul_pos_right hjτ (by rw [e1] at h1; linarith)⟩
    have hpm : ∀ i : T, sg i = 1 ∨ sg i = -1 := fun i => (abs_eq zero_le_one).1 (hP.abs_sg i)
    let Hts : ℝ → ℝ → Set ℝ := fun k c =>
      {h | ∃ (i : T) (y : ℂ × ℝ) (τ : ℝ), (i : ℂ × ℝ).2 = c ∧ sg i = k ∧
        dist y (i : ℂ × ℝ) < r ∧ IsTangency (Φ t '' unitBall) y τ ∧ y.2 = h}
    have hclose : ∀ k c, ∀ h ∈ Hts k c, |h - c| < η / 4 := by
      rintro k c _ ⟨i, y, τ, rfl, -, hyi, hy, rfl⟩
      exact lt_of_le_of_lt (by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _)
        ((hsg i y τ hy hyi).1.trans heη)
    have hsub : ∀ k c, c ∈ O → (Hts k c).Subsingleton := by
      rintro k c hc _ ⟨i, y, τ, hic, hik, hyi, hy, rfl⟩ _ ⟨j, y', τ', hjc, hjk, hyj, hy', rfl⟩
      obtain ⟨x, z, -, -, -, -, hxy, -⟩ := hP.level c hc
      obtain ⟨υ, hυ⟩ := (hT i).1 i.2
      obtain ⟨υ', hυ'⟩ := (hT j).1 j.2
      have h1 := hsign i υ hυ
      have h2 := hsign j υ' hυ'
      rw [hik] at h1
      rw [hjk] at h2
      have hij : i = j := Subtype.ext (by
        rcases hxy _ υ hυ hic with ⟨a1, e1⟩ | ⟨a1, e1⟩ <;>
          rcases hxy _ υ' hυ' hjc with ⟨a2, e2⟩ | ⟨a2, e2⟩
        · rw [e1, e2]
        · nlinarith [_root_.mul_pos h1 h2, mul_self_nonneg k, mul_neg_of_pos_of_neg a1 a2]
        · nlinarith [_root_.mul_pos h1 h2, mul_self_nonneg k, mul_neg_of_neg_of_pos a1 a2]
        · rw [e1, e2])
      subst hij
      rw [hun i (hic ▸ hc) y τ y' τ' hy hy' (hsg i y τ hy hyi).1 (hsg i y' τ' hy' hyj).1]
    have hdis : ∀ c, ∀ h ∈ Hts 1 c, h ∉ Hts (-1) c := by
      rintro c _ ⟨i, y, τ, -, hik, hyi, hy, rfl⟩ ⟨j, y', τ', -, hjk, hyj, hy', he'⟩
      obtain rfl := hno y' τ' y τ hy' hy he'
      have := hy.mul_pos hy'
      nlinarith [(hsg i y' τ hy hyi).2.1 hik, (hsg j y' τ' hy' hyj).2.2 hjk]
    have hord : ∀ c : ℝ, ∃ m o : ℝ, c ∈ O → |m - c| < 2 * (η / 4) ∧ (o = 1 ∨ o = -1) ∧
        (∀ p ∈ Hts 1 c, 0 < (p - m) * o) ∧ ∀ q ∈ Hts (-1) c, (q - m) * o < 0 := fun c => by
      by_cases hc : c ∈ O
      · obtain ⟨m, o, h⟩ := exists_between (by linarith : 0 < η / 4) (hclose 1 c) (hclose (-1) c)
          (hsub 1 c hc) (hsub (-1) c hc) (hdis c)
        exact ⟨m, o, fun _ => h⟩
      · exact ⟨0, 0, fun h => absurd h hc⟩
    choose m o hord using hord
    set P : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun u =>
      (Φ t).trans (V (u • pairShift O sg fun c => W * o c))
    have hPpath : IsDiffeoPath P := by
      have hs : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.1 • pairShift O sg fun c => W * o c :=
        contDiff_fst.smul contDiff_const
      exact IsDiffeoPath.const_trans _ (Φ := fun u : ℝ => V (u • pairShift O sg fun c => W * o c))
        ⟨hV.comp (hs.prodMk contDiff_snd), hVi.comp (hs.prodMk contDiff_snd)⟩
    have hPv : ∀ u ∈ Icc (0 : ℝ) 1, IsValid (G ∪ O.image m) (P u '' unitBall) := by
      intro u hu
      set s := u • pairShift O sg fun c => W * o c
      have hs : ‖s‖ ≤ W := by
        have : ‖pairShift O sg fun c => W * o c‖ ≤ W :=
          norm_pairShift_le hP.abs_sg hW.le fun c hc => by
          rcases (hord c hc).2.1 with e1 | e1 <;> simp [e1, abs_of_pos hW]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
        nlinarith [norm_nonneg (pairShift O sg fun c => W * o c), hu.2]
      have hcl : ∀ z τ, IsTangency (P u '' unitBall) z τ → ∃ (i : T) (y : ℂ × ℝ),
          IsTangency (Φ t '' unitBall) y τ ∧ dist y (i : ℂ × ℝ) < r ∧ z.2 = y.2 + s i ∧
          |z.2 - (i : ℂ × ℝ).2| < η / 2 := fun z τ hz => by
        obtain ⟨i, y, hy, hyi, rfl⟩ := (hclt s (hs.trans (min_le_left _ _)) z τ).1 hz
        refine ⟨i, y, hy, hyi, rfl, ?_⟩
        have h1 : |y.2 - (i : ℂ × ℝ).2| < η / 4 :=
          lt_of_le_of_lt (by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _)
            ((hsg i y τ hy hyi).1.trans heη)
        have h2 : |s i| ≤ η / 8 := (norm_le_pi_norm s i).trans (hs.trans (min_le_right _ _))
        show |y.2 + s i - (i : ℂ × ℝ).2| < η / 2
        rw [add_sub_right_comm]
        linarith [abs_add_le (y.2 - (i : ℂ × ℝ).2) (s i)]
      -- the side of each tangency
      have hside : ∀ z τ (i : T) y, IsTangency (Φ t '' unitBall) y τ → dist y (i : ℂ × ℝ) < r →
          z = y.2 + s i → (i : ℂ × ℝ).2 ∈ O →
          0 < (z - m (i : ℂ × ℝ).2) * o (i : ℂ × ℝ).2 * τ := fun z τ i y hy hyi hz hiO => by
        obtain ⟨-, hoo, hpP, hpN⟩ := hord _ hiO
        obtain ⟨-, hk1, hk2⟩ := hsg i y τ hy hyi
        have hsi : s i = u * (W * o (i : ℂ × ℝ).2 * sg i) := by simp [s, pairShift, hiO]
        have ho2 : o (i : ℂ × ℝ).2 * o (i : ℂ × ℝ).2 = 1 := by
          rcases hoo with e1 | e1 <;> simp [e1]
        have huW : 0 ≤ u * W := mul_nonneg hu.1 hW.le
        rcases hpm i with e1 | e1
        · refine _root_.mul_pos ?_ (hk1 e1)
          have := hpP y.2 ⟨i, y, τ, rfl, e1, hyi, hy, rfl⟩
          rw [hz, hsi, e1]
          linear_combination this + huW - (u * W) * ho2
        · refine mul_pos_of_neg_of_neg ?_ (hk2 e1)
          have := hpN y.2 ⟨i, y, τ, rfl, e1, hyi, hy, rfl⟩
          rw [hz, hsi, e1]
          linear_combination this + huW - (u * W) * ho2
      refine isValid_of_split (η := η) (B := Φ t₀ '' unitBall) (fun i τi hi j τj hj hle _ => ?_) ?_
        (fun i τi hi j τj hj hij => ?_) (fun z τ hz => ?_) ?_
      · obtain ⟨b, hb, h1, h2⟩ := hm.sep i τi j τj hi hj (by linarith)
        exact ⟨b, Finset.mem_union_left _ hb, h1, h2⟩
      · intro b hb z τ hz hzb
        obtain ⟨i, y, hy, hyi, hz2, hzi⟩ := hcl z τ hz
        obtain ⟨υ, hυ⟩ := (hT i).1 i.2
        rw [hzb] at hzi hz2
        rcases Finset.mem_union.1 hb with hb | hb
        · linarith [hm.gap b hb _ υ hυ]
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
          by_cases hic : (i : ℂ × ℝ).2 = c
          · have := hside (m c) τ i y hy hyi hz2 (hic.symm ▸ hc)
            rw [hic, sub_self, zero_mul, zero_mul] at this
            exact lt_irrefl _ this
          · have := (hord c hc).1
            have := (hP.gap_mid hc).2 _ υ hυ hic
            have := abs_sub_le (i : ℂ × ℝ).2 (m c) c
            rw [abs_sub_comm (i : ℂ × ℝ).2 (m c)] at this
            linarith
      · obtain ⟨b, -, h1, h2⟩ := hm.sep i τi j τj hi hj hij
        linarith
      · obtain ⟨i, y, hy, hyi, -, hzi⟩ := hcl z τ hz
        obtain ⟨υ, hυ⟩ := (hT i).1 i.2
        obtain ⟨-, hk1, hk2⟩ := hsg i y τ hy hyi
        have := hsign i υ hυ
        refine ⟨i, υ, hυ, ?_, by linarith⟩
        rcases hpm i with e1 | e1 <;> rw [e1] at this
        · exact _root_.mul_pos (by linarith) (hk1 e1)
        · exact mul_pos_of_neg_of_neg (by linarith) (hk2 e1)
      · intro z τ z' τ' i τi j τj hz hz' hi hj hiτ hjτ hneg hzi hzj hij
        obtain ⟨k, y, hy, hyk, hz2, hzk⟩ := hcl z τ hz
        obtain ⟨l, y', hy', hyl, hz2', hzl⟩ := hcl z' τ' hz'
        obtain ⟨υ, hυ⟩ := (hT k).1 k.2
        obtain ⟨υ', hυ'⟩ := (hT l).1 l.2
        have hki : (k : ℂ × ℝ).2 = i.2 := by_contra fun hne => by
          have := abs_sub_le (k : ℂ × ℝ).2 z.2 i.2
          rw [abs_sub_comm (k : ℂ × ℝ).2 z.2] at this
          linarith [hm.two_mul_le hυ hi hne]
        have hlj : (l : ℂ × ℝ).2 = j.2 := by_contra fun hne => by
          have := abs_sub_le (l : ℂ × ℝ).2 z'.2 j.2
          rw [abs_sub_comm (l : ℂ × ℝ).2 z'.2] at this
          linarith [hm.two_mul_le hυ' hj hne]
        have hc : i.2 ∈ O :=
          hP.mem_O i τi j τj hi hj hij (by nlinarith [_root_.mul_pos hiτ hjτ])
        have h1 := hside z.2 τ k y hy hyk hz2 (hki.symm ▸ hc)
        have h2 := hside z'.2 τ' l y' hy' hyl hz2' ((hlj.trans hij.symm).symm ▸ hc)
        rw [hki] at h1
        rw [hlj, ← hij] at h2
        refine ⟨m i.2, Finset.mem_union_right _ (Finset.mem_image_of_mem m hc), ?_⟩
        have h3 : (z.2 - m i.2) * (z'.2 - m i.2) < 0 := by
          have ho : o i.2 * o i.2 = 1 := by
            rcases (hord _ hc).2.1 with e1 | e1 <;> simp [e1]
          have h4 := _root_.mul_pos h1 h2
          rw [show (z.2 - m i.2) * o i.2 * τ * ((z'.2 - m i.2) * o i.2 * τ') =
            (z.2 - m i.2) * (z'.2 - m i.2) * (o i.2 * o i.2) * (τ * τ') by ring, ho, mul_one] at h4
          exact neg_of_mul_pos_left h4 hneg.le
        rw [mem_uIcc]
        rcases mul_neg_iff.1 h3 with ⟨a1, a2⟩ | ⟨a1, a2⟩
        exacts [.inr ⟨by linarith, by linarith⟩, .inl ⟨by linarith, by linarith⟩]
    have hP0 : P 0 = Φ t := Diffeomorph.ext fun p => by
      show V ((0 : ℝ) • _) (Φ t p) = Φ t p
      rw [zero_smul, hV0]
    set b : O → Bool := fun c => decide (o c = 1)
    have hP1 : P 1 = (Φ t).trans (V (pairShift O sg (amount b))) := by
      show (Φ t).trans (V ((1 : ℝ) • _)) = _
      rw [one_smul]
      congr 2
      funext i
      simp only [pairShift]
      split
      · next hiO =>
        rcases (hord _ hiO).2.1 with e1 | e1 <;> norm_num [amount, b, hiO, e1]
      · rfl
    have h1 := SameValue.of_path hPpath (fun u => hposV t _) hPv
    rw [hP0, hP1] at h1
    have hv1 := hPv 1 (right_mem_Icc.2 zero_le_one)
    rw [hP1] at hv1
    exact (h1.trans (hmv b) (hposV t _) hv1).trans
      (hP.sameValue (hamount b) fun _ _ => abs_of_pos hW) (hposV t₀ _) (hlevels b)
  refine ⟨ε, hε, fun t t' ht ht' B B' φ φ' hB hB' hφ hφ' => ?_⟩
  have hne : ∀ {s A}, IsValid A (Φ s '' unitBall) → s ≠ t₀ := fun hA e => hnone _ (e ▸ hA)
  have h := (main t ht (hne hB)).trans (main t' ht' (hne hB')).symm (hposV t₀ _) hZv
  refine (MarkingEquiv.of_eqOn fun p _ => rfl).trans
    (((h B B' φ φ' hB hB' hφ hφ').comp_left (Φ t')).trans (.of_eqOn fun p _ => ?_))
  exact (Φ t').apply_symm_apply (φ' p)

end HandleCalculus.Gamma4

end
