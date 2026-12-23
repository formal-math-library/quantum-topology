/-
The integer part of an angle along a circle that crosses another family of circles.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BDC.CodeHeight
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BDC.CrossingDegree

/-!
# Jumps at crossings

The integer part of an angle, in turns, of a map to the circle along a path jumps by the local
sign at each crossing with the circle over `-1`, at the crossing itself by one for a positive
sign, and is constant elsewhere.  The local sign at a crossing of two families of curves on a
Riemann surface exists, as the curves are the axes in a chart.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 2.4.

## Main results

* `FloerAnalysis.CrossingRing.floor_sub_eq_sum`: the jumps.
* `FloerAnalysis.CrossingRing.eventually_floor_eq`: the two sides of a crossing.
* `FloerAnalysis.CrossingRing.exists_crossing_sign`: the local sign.
-/

noncomputable section

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.CurveFamily
open scoped Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.CrossingRing

open _root_.FloerAnalysis

/-- The part of a sign that a positive crossing adds at the crossing itself. -/
def upper (σ : ℤˣ) : ℤ := if σ = 1 then 1 else 0

/-- **The jumps.**  If the points where a continuous `G` is integral between `a` and `b` are
among the `T i`, and its integer part is `G (T i) - upper (σ i)` just before and
`G (T i) - upper (σ i) + σ i` just after, then at every `t` in between it has grown by the sum of
the signs passed. -/
theorem floor_sub_eq_sum {G : ℝ → ℝ} (hG : Continuous G) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ℝ} (hT : Injective T) (σ : ι → ℤˣ) {a b : ℝ}
    (hroot : ∀ t ∈ Icc a b, ∀ n : ℤ, G t = n → ∃ i, t = T i) (ha : ∀ i, a < T i)
    (hl : ∀ i, ∀ᶠ u in 𝓝[<] T i, ⌊G u⌋ = ⌊G (T i)⌋ - upper (σ i))
    (hr : ∀ i, ∀ᶠ u in 𝓝[>] T i, ⌊G u⌋ = ⌊G (T i)⌋ - upper (σ i) + σ i)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ⌊G t⌋ - ⌊G a⌋ = ∑ i, ((if T i < t then (σ i : ℤ) else 0) +
      if T i = t then upper (σ i) else 0) := by
  set Φ : ℝ → ℤ := fun t => ⌊G t⌋ - ∑ i, ((if T i < t then (σ i : ℤ) else 0) +
    if T i = t then upper (σ i) else 0) with hΦdef
  suffices hΦ : Φ t = Φ a by
    have h0 : ∑ i, ((if T i < a then (σ i : ℤ) else 0) + if T i = a then upper (σ i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [if_neg (ha i).not_gt, if_neg (ha i).ne', add_zero]
    simp only [hΦdef, h0] at hΦ
    linarith
  -- the correction is locally constant off the points and jumps there as `G` does
  have hloc : ∀ s ∈ Icc a b, ∀ᶠ u in 𝓝[Icc a b] s, Φ u = Φ s := by
    intro s hs
    have hside : ∀ i, ∀ᶠ u in 𝓝 s, T i ≠ s →
        ((T i < u ↔ T i < s) ∧ T i ≠ u) := fun i => by
      rcases lt_trichotomy (T i) s with h | h | h
      · filter_upwards [eventually_gt_nhds h] with u hu _ using ⟨iff_of_true hu h, hu.ne⟩
      · exact Eventually.of_forall fun u hne => absurd h hne
      · filter_upwards [eventually_lt_nhds h] with u hu _ using
          ⟨iff_of_false hu.not_gt h.not_gt, hu.ne'⟩
    have hall := eventually_all.2 hside
    by_cases hex : ∃ i, T i = s
    · obtain ⟨i, rfl⟩ := hex
      have hcongr : ∀ᶠ u in 𝓝 (T i), ∀ k, k ≠ i → ((if T k < u then (σ k : ℤ) else 0) +
          if T k = u then upper (σ k) else 0) = (if T k < T i then (σ k : ℤ) else 0) +
          if T k = T i then upper (σ k) else 0 := by
        filter_upwards [hall] with u hu k hk
        obtain ⟨h1, h2⟩ := hu k (hT.ne hk)
        simp only [h1, if_neg h2, if_neg (hT.ne hk)]
      have heq : ∀ᶠ u in 𝓝 (T i), Φ u = Φ (T i) := by
        rw [← nhdsLT_sup_nhdsGE (T i), eventually_sup, ← Ioi_insert, nhdsWithin_insert,
          eventually_sup]
        refine ⟨?_, by simp, ?_⟩
        · filter_upwards [hl i, hcongr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
            with u hu hc (hlt : u < T i)
          simp only [hΦdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hu,
            Finset.sum_congr rfl fun k hk => hc k (Finset.ne_of_mem_erase hk), lt_irrefl,
            if_false, if_neg hlt.not_gt, if_neg hlt.ne']
          simp only [↓reduceIte]
          ring
        · filter_upwards [hr i, hcongr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
            with u hu hc (hlt : T i < u)
          simp only [hΦdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hu,
            Finset.sum_congr rfl fun k hk => hc k (Finset.ne_of_mem_erase hk), lt_irrefl,
            if_false, if_pos hlt, if_neg hlt.ne]
          simp only [↓reduceIte]
          ring
      exact heq.filter_mono nhdsWithin_le_nhds
    · push Not at hex
      have hnot : ∀ n : ℤ, G s ≠ n := fun n hn => by
        obtain ⟨i, hi⟩ := hroot s hs n hn
        exact hex i hi.symm
      have hfl : ∀ᶠ u in 𝓝 s, ⌊G u⌋ = ⌊G s⌋ := by
        have h1 : (⌊G s⌋ : ℝ) < G s := lt_of_le_of_ne (Int.floor_le _) (hnot _).symm
        filter_upwards [hG.continuousAt.eventually_const_lt h1,
          hG.continuousAt.eventually_lt_const (Int.lt_floor_add_one (G s))] with u hu hu'
        exact Int.floor_eq_iff.2 ⟨hu.le, hu'⟩
      refine (hfl.and hall).filter_mono nhdsWithin_le_nhds |>.mono fun u ⟨hu, hu'⟩ => ?_
      simp only [hΦdef, hu]
      refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
      obtain ⟨h1, h2⟩ := hu' k (hex k)
      simp only [h1, if_neg h2, if_neg (hex k)]
  exact isPreconnected_Icc.constant (fun s hs => tendsto_nhds_of_eventually_eq (hloc s hs)) ht
    ⟨le_rfl, ht.1.trans ht.2⟩

/-- On the two sides of a crossing of local sign `σ` the integer part is as asked. -/
theorem eventually_floor_eq {G : ℝ → ℝ} (hG : Continuous G) {t : ℝ} {n : ℤ} (hn : G t = n)
    (σ : ℤˣ) (hσ : ∀ᶠ v in 𝓝[≠] t,
      0 < ((σ : ℤ) : ℝ) * (v - t) * Real.sin (2 * π * (G v - n))) :
    (∀ᶠ v in 𝓝[<] t, ⌊G v⌋ = ⌊G t⌋ - upper σ) ∧
      ∀ᶠ v in 𝓝[>] t, ⌊G v⌋ = ⌊G t⌋ - upper σ + σ := by
  have hnear : ∀ᶠ v in 𝓝 t, |G v - n| < 1 / 2 := by
    have h := hG.continuousAt (x := t)
    rw [ContinuousAt, hn] at h
    exact h.eventually (eventually_abs_sub_lt _ (by norm_num : (0 : ℝ) < 1 / 2))
  have key : ∀ᶠ v in 𝓝[≠] t, ⌊G v⌋ = if 0 < ((σ : ℤ) : ℝ) * (v - t) then n else n - 1 := by
    filter_upwards [hσ, hnear.filter_mono nhdsWithin_le_nhds] with v hv hnv
    obtain ⟨h1, h2⟩ := abs_lt.1 hnv
    have hpos := BDC.pos_of_mul_sin_pos hnv hv
    split_ifs with h
    · have : 0 < G v - n := (mul_pos_iff_of_pos_left h).1 hpos
      exact Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    · have : G v - n < 0 := by
        rcases mul_pos_iff.1 hpos with h' | h'
        · exact absurd h'.1 h
        · exact h'.2
      exact Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  constructor
  · filter_upwards [key.filter_mono (nhdsWithin_mono _ fun v (hv : v < t) => hv.ne),
      self_mem_nhdsWithin] with v hv (hlt : v < t)
    rw [hv, hn, Int.floor_intCast, upper]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [if_neg (by simp; linarith), if_pos rfl]
    · rw [if_pos (by simp; linarith), if_neg (by decide), sub_zero]
  · filter_upwards [key.filter_mono (nhdsWithin_mono _ fun v (hv : t < v) => hv.ne'),
      self_mem_nhdsWithin] with v hv (hlt : t < v)
    rw [hv, hn, Int.floor_intCast, upper]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [if_pos (by simp; linarith), if_pos rfl]
      simp
    · rw [if_neg (by simp; linarith), if_neg (by decide)]
      simp [sub_eq_add_neg]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S}

/-- **The local sign.**  At a common point of `a i` and `b j`, a map to the circle whose
imaginary part changes sign with a height above `a i` changes sign along `b j`. -/
theorem exists_crossing_sign (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hdisj : Pairwise fun k l => Disjoint (range (a k)) (range (a l))) {i j : Fin d} {t : ℝ}
    (hmem : b j (Circle.exp t) ∈ range (a i)) {W : Set S} (hW : IsOpen W)
    (haW : range (a i) ⊆ W) {f : S → ℝ} (hf : ContinuousOn f W)
    (hzero : ∀ x ∈ W, f x = 0 ↔ x ∈ range (a i))
    (hsign : ∀ x ∈ range (a i), ∀ N ∈ 𝓝 x, (∃ y ∈ N, 0 < f y) ∧ ∃ y ∈ N, f y < 0)
    (u : C(S, Circle))
    (him : ∀ x ∈ W, |f x| < 1 / 2 → f x ≠ 0 → f x * (u x : ℂ).im < 0) :
    ∃ σ : ℤˣ, ∀ᶠ v in 𝓝[≠] t,
      ((σ : ℤ) : ℝ) * (v - t) * (u (b j (Circle.exp v)) : ℂ).im < 0 := by
  obtain ⟨w, hw⟩ := hmem
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  obtain ⟨r, σ₀, Ψ, hr, -, hσ₀, -, hΨ, -, -, hbΨ, hax⟩ := exists_straightening_crossing (n := 1)
    one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hw (U := univ) Filter.univ_mem
  have h0 : (0 : ℂ) ∈ Ψ.target := hΨ.target_eq ▸ mem_ball_self one_pos
  have hp : Ψ.symm 0 = a i (Circle.exp θ) := by
    rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  have hpW : Ψ.symm 0 ∈ W := hp ▸ haW (mem_range_self _)
  have hoth : ∀ᶠ x in 𝓝 (Ψ.symm 0), ∀ k, k ≠ i → x ∉ range (a k) := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k = i
    · exact Eventually.of_forall fun x h => absurd hk h
    · filter_upwards [(isCompact_range (ha.continuous k)).isClosed.isOpen_compl.mem_nhds
        (show Ψ.symm 0 ∉ range (a k) from fun h =>
          disjoint_left.1 (hdisj hk) h (hp ▸ mem_range_self _))] with x hx _ using hx
  have hz : ∀ᶠ z in 𝓝 (0 : ℂ), (f (Ψ.symm z) = 0 ↔ z.im = 0) := by
    filter_upwards [(Ψ.continuousAt_symm h0).eventually hoth,
      (Ψ.continuousAt_symm h0).eventually_mem (hW.mem_nhds hpW),
      Ψ.open_target.eventually_mem h0] with z hzo hzW hzt
    rw [hzero _ hzW]
    have := (hax _ (Ψ.map_target hzt)).1
    rw [Ψ.right_inv hzt] at this
    rw [← this, mem_iUnion]
    exact ⟨fun h => ⟨i, h⟩, fun ⟨k, hk⟩ => (eq_or_ne k i).elim (fun e => e ▸ hk)
      fun e => absurd hk (hzo k e)⟩
  obtain ⟨κ, hκ⟩ := BDC.exists_halfDisc_sign Ψ hΨ.target_eq hW hpW hf hz
    (fun N hN => hsign _ (hp ▸ mem_range_self _) N hN)
  -- the curve is the imaginary axis, run with speed `σ₀`
  have hσ0 : σ₀ ≠ 0 := by rcases hσ₀ with rfl | rfl <;> simp [hr.ne']
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤˣ, 0 < ((τ : ℤ) : ℝ) * σ₀ := by
    rcases hσ₀ with rfl | rfl
    exacts [⟨1, by simpa using hr⟩, ⟨-1, by simpa using hr⟩]
  refine ⟨τ * κ, ?_⟩
  have hmap : Tendsto (fun v => ((v - t) / σ₀ : ℝ) * Complex.I) (𝓝 t) (𝓝 (0 : ℂ)) :=
    Continuous.tendsto' (by fun_prop) t 0 (by simp)
  have hsmall : ∀ᶠ v in 𝓝 t, |(v - t) / σ₀| < 1 :=
    ((continuous_abs.comp (by fun_prop : Continuous fun v : ℝ => (v - t) / σ₀)).tendsto' t 0
      (by simp)).eventually (eventually_lt_nhds one_pos)
  have habs : ∀ᶠ v in 𝓝 t, |f (Ψ.symm (((v - t) / σ₀ : ℝ) * Complex.I))| < 1 / 2 := by
    have hc : ContinuousAt (fun z => f (Ψ.symm z)) 0 :=
      (hf.continuousAt (hW.mem_nhds hpW)).comp (Ψ.continuousAt_symm h0)
    have h00 : f (Ψ.symm 0) = 0 := (hzero _ hpW).2 (hp ▸ mem_range_self _)
    have := hc.tendsto.comp hmap
    rw [h00] at this
    exact (this.eventually (eventually_abs_sub_lt 0 (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun v hv => by simpa using hv
  filter_upwards [(hmap.eventually hκ).filter_mono nhdsWithin_le_nhds,
    hsmall.filter_mono nhdsWithin_le_nhds, habs.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with v ⟨hvW, hv⟩ hv1 hv2 (hvt : v ≠ t)
  have hbv : Ψ.symm (((v - t) / σ₀ : ℝ) * Complex.I) = b j (Circle.exp v) := by
    rw [hbΨ _ hv1, mul_div_cancel₀ _ hσ0, add_sub_cancel]
  have hne : (v - t) / σ₀ ≠ 0 := div_ne_zero (sub_ne_zero.2 hvt) hσ0
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
    mul_one, mul_zero, add_zero] at hv
  have hpos := hv hne
  rw [hbv] at hv2 hpos hvW
  have hfne : f (b j (Circle.exp v)) ≠ 0 := fun h => by simp [h] at hpos
  have hneg := him _ hvW hv2 hfne
  set I₁ := (u (b j (Circle.exp v)) : ℂ).im
  set F := f (b j (Circle.exp v))
  have h1 := mul_neg_of_pos_of_neg hpos hneg
  have h2 : ((κ : ℤ) : ℝ) * ((v - t) / σ₀) * I₁ < 0 := by
    rcases mul_neg_iff.1 (show F * F * (((κ : ℤ) : ℝ) * ((v - t) / σ₀) * I₁) < 0 by
      rwa [show F * F * (((κ : ℤ) : ℝ) * ((v - t) / σ₀) * I₁) =
        ((κ : ℤ) : ℝ) * ((v - t) / σ₀) * F * (F * I₁) by ring]) with h | h
    · exact h.2
    · exact absurd h.1 (not_lt.2 (mul_self_nonneg F))
  have h3 := mul_neg_of_pos_of_neg hτ h2
  rw [Units.val_mul, Int.cast_mul]
  calc _ = ((τ : ℤ) : ℝ) * σ₀ * (((κ : ℤ) : ℝ) * ((v - t) / σ₀) * I₁) := by field_simp
    _ < 0 := h3

end FurtherProofs.RationalSurgery.FloerAnalysis.CrossingRing

end
