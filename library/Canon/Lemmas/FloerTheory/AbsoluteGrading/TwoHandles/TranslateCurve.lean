/-
A circle across the fibres of a band that crosses the core twice is a wave.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateGraph
import Canon.Lemmas.FloerAnalysis.ISO.Transversal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Circles across the fibres of a band

An embedded circle in a band that is nowhere tangent to the fibres is the graph of a periodic
function over the core.  If it crosses the core transversally in two points then the function has
two simple zeros in a period, so the circle is the graph of a wave in a band inside the first.

## Main results

* `FloerTheory.AbsoluteGrading.exists_graph_of_acrossFibres`: the function.
* `FloerTheory.AbsoluteGrading.exists_band_wave_of_acrossFibres`: the wave.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter FloerAnalysis
open FloerAnalysis.Isotopy (IsBand bandDeriv IsTwoCrossing wave)

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- A continuous periodic function with no values repeated one period of `2π` apart has period
`2π`. -/
theorem natCast_eq_one_of_apart {f : ℝ → ℝ} (hf : Continuous f) {k : ℕ} (hk : 0 < k)
    (hper : ∀ x, f (x + k * (2 * π)) = f x)
    (hne : 2 ≤ k → ∀ x, f (x + 2 * π) ≠ f x) : k = 1 := by
  by_contra hk1
  have h2 : 2 ≤ k := by omega
  set F : ℝ → ℝ := fun x => f (x + 2 * π) - f x
  have hF : Continuous F := (hf.comp (continuous_add_const _)).sub hf
  have hF0 : ∀ x, F x ≠ 0 := fun x h => hne h2 x (sub_eq_zero.1 h)
  have hsum : ∑ j ∈ Finset.range k, F (j * (2 * π)) = 0 := by
    have : ∀ j : ℕ, F (j * (2 * π)) =
        (fun i : ℕ => f (i * (2 * π))) (j + 1) - (fun i : ℕ => f (i * (2 * π))) j := fun j => by
      simp only [F, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_range_sub fun i : ℕ => f (i * (2 * π))]
    simpa [sub_eq_zero] using hper 0
  have hsign : (∀ x, 0 < F x) ∨ ∀ x, F x < 0 := by
    rcases (hF0 0).lt_or_gt with h | h
    · refine Or.inr fun x => lt_of_not_ge fun hx => ?_
      obtain ⟨y, -, hy⟩ :=
        intermediate_value_uIcc hF.continuousOn (mem_uIcc.2 (Or.inl ⟨h.le, hx⟩))
      exact hF0 y hy
    · refine Or.inl fun x => lt_of_not_ge fun hx => ?_
      obtain ⟨y, -, hy⟩ :=
        intermediate_value_uIcc hF.continuousOn (mem_uIcc.2 (Or.inr ⟨hx, h.le⟩))
      exact hF0 y hy
  have hne' : (Finset.range k).Nonempty := Finset.nonempty_range_iff.2 hk.ne'
  rcases hsign with h | h
  · exact (Finset.sum_pos (fun j _ => h _) hne').ne' hsum
  · exact (Finset.sum_neg (fun j _ => h _) hne').ne hsum

/-- A periodic function whose zeros in a period are two and simple is positive between two zeros and
negative on the rest of a period. -/
theorem exists_isTwoCrossing {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgp : Periodic g (2 * π))
    (hsimple : ∀ x, g x = 0 → deriv g x ≠ 0)
    (htwo : {x | x ∈ Ico 0 (2 * π) ∧ g x = 0}.ncard = 2) : ∃ a b, IsTwoCrossing g a b := by
  have hdp := Isotopy.periodic_deriv hgp
  obtain ⟨x₁, x₂, hne, hset⟩ := ncard_eq_two.1 htwo
  wlog h : x₁ < x₂ generalizing x₁ x₂
  · exact this x₂ x₁ hne.symm (hset.trans (pair_comm _ _))
      ((le_of_not_gt h).lt_of_ne hne.symm)
  have h₁ : x₁ ∈ {x | x ∈ Ico 0 (2 * π) ∧ g x = 0} := hset ▸ mem_insert _ _
  have h₂ : x₂ ∈ {x | x ∈ Ico 0 (2 * π) ∧ g x = 0} := hset ▸ mem_insert_of_mem _ rfl
  have hred : ∀ x, g x = 0 → ∃ n : ℤ, x = x₁ + n * (2 * π) ∨ x = x₂ + n * (2 * π) := fun x hx => by
    have hθ : toIcoMod Real.two_pi_pos 0 x + toIcoDiv Real.two_pi_pos 0 x * (2 * π) = x := by
      rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    have hm : toIcoMod Real.two_pi_pos 0 x ∈ {x | x ∈ Ico 0 (2 * π) ∧ g x = 0} :=
      ⟨by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 x, by
        rw [← hgp.int_mul (toIcoDiv Real.two_pi_pos 0 x), hθ, hx]⟩
    rw [hset] at hm
    rcases hm with hm | hm
    · exact ⟨_, Or.inl (by rw [← hm]; exact hθ.symm)⟩
    · exact ⟨_, Or.inr (by rw [← mem_singleton_iff.1 hm]; exact hθ.symm)⟩
  -- between consecutive zeros there is no zero
  have hfree : ∀ (a b : ℝ), (a = x₁ ∧ b = x₂ ∨ a = x₂ ∧ b = x₁ + 2 * π) →
      ∀ x ∈ Ioo a b, g x ≠ 0 := by
    intro a b hab x hx h0
    obtain ⟨n, rfl | rfl⟩ := hred x h0
    all_goals
      have hlo : ((-2 : ℤ) : ℝ) * (2 * π) < n * (2 * π) := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;>
          linarith [hx.1, hx.2, h₁.1.1, h₁.1.2, h₂.1.1, h₂.1.2]
      have hhi : (n : ℝ) * (2 * π) < ((2 : ℤ) : ℝ) * (2 * π) := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;>
          linarith [hx.1, hx.2, h₁.1.1, h₁.1.2, h₂.1.1, h₂.1.2]
      have hn : -2 < n ∧ n < 2 :=
        ⟨Int.cast_lt.1 (lt_of_mul_lt_mul_right hlo Real.two_pi_pos.le),
          Int.cast_lt.1 (lt_of_mul_lt_mul_right hhi Real.two_pi_pos.le)⟩
      obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
      all_goals
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          norm_num at hx <;> linarith [hx.1, hx.2, h₁.1.1, h₁.1.2, h₂.1.1, h₂.1.2, h]
  have hsgn : ∀ (a b : ℝ), g a = 0 → 0 < deriv g a → (∀ x ∈ Ioo a b, g x ≠ 0) →
      ∀ x ∈ Ioo a b, 0 < g x := by
    intro a b ha hd hno x hx
    by_contra hneg
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Ioo a x, 0 < g y := by
      obtain ⟨y, hy, hym⟩ := (((((hg.differentiable (by simp)) a).hasDerivAt.tendsto_slope.eventually
        (lt_mem_nhds hd)).filter_mono (nhdsWithin_mono a fun y (hy : y ∈ Ioi a) =>
          (mem_Ioi.1 hy).ne')).and (Ioo_mem_nhdsGT hx.1)).exists
      refine ⟨y, hym, ?_⟩
      rw [slope_def_field, ha, sub_zero] at hy
      exact (div_pos_iff.1 hy).elim And.left fun h => absurd h.2 ((sub_nonneg.2 hym.1.le).not_gt)
    obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc' hy.2.le hg.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (g x) (g y) from ⟨not_lt.1 hneg, hy'.le⟩)
    exact hno z ⟨hy.1.trans_le hz.1, hz.2.trans_lt hx.2⟩ hz'
  have hsgn' : ∀ (a b : ℝ), g a = 0 → deriv g a < 0 → (∀ x ∈ Ioo a b, g x ≠ 0) →
      ∀ x ∈ Ioo a b, g x < 0 := by
    intro a b ha hd hno x hx
    by_contra hneg
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Ioo a x, g y < 0 := by
      obtain ⟨y, hy, hym⟩ := (((((hg.differentiable (by simp)) a).hasDerivAt.tendsto_slope.eventually
        (gt_mem_nhds hd)).filter_mono (nhdsWithin_mono a fun y (hy : y ∈ Ioi a) =>
          (mem_Ioi.1 hy).ne')).and (Ioo_mem_nhdsGT hx.1)).exists
      refine ⟨y, hym, ?_⟩
      rw [slope_def_field, ha, sub_zero] at hy
      exact (div_neg_iff.1 hy).elim (fun h => absurd h.2 ((sub_nonneg.2 hym.1.le).not_gt)) And.left
    obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc hy.2.le hg.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (g y) (g x) from ⟨hy'.le, not_lt.1 hneg⟩)
    exact hno z ⟨hy.1.trans_le hz.1, hz.2.trans_lt hx.2⟩ hz'
  have hno1 := hfree x₁ x₂ (Or.inl ⟨rfl, rfl⟩)
  have hno2 := hfree x₂ (x₁ + 2 * π) (Or.inr ⟨rfl, rfl⟩)
  have hlt : x₂ < x₁ + 2 * π := lt_add_of_nonneg_of_lt h₁.1.1 h₂.1.2
  have hper1 : g (x₁ + 2 * π) = 0 := (hgp x₁).trans h₁.2
  -- the derivatives at the ends of an interval without zeros have opposite signs
  have hopp : ∀ (a b : ℝ), a < b → g a = 0 → g b = 0 → (∀ x ∈ Ioo a b, g x ≠ 0) →
      deriv g a * deriv g b < 0 := by
    intro a b hab ha hb hno
    have hend : ∀ s : ℝ, 0 < s * deriv g b → ∀ᶠ y in 𝓝[<] b, s * g y < 0 := fun s hs => by
      have := ((((hg.differentiable (by simp)) b).hasDerivAt.const_mul s).tendsto_slope.eventually
        (lt_mem_nhds hs)).filter_mono (nhdsWithin_mono b fun y (hy : y < b) => hy.ne)
      filter_upwards [this, self_mem_nhdsWithin] with y hy hlt
      rw [slope_def_field, hb, mul_zero, sub_zero] at hy
      exact (div_pos_iff.1 hy).elim (fun h => absurd h.2 ((sub_nonpos.2 (mem_Iio.1 hlt).le).not_gt))
          And.left
    rcases (hsimple a ha).lt_or_gt with hda | hda <;>
      rcases (hsimple b hb).lt_or_gt with hdb | hdb
    · obtain ⟨y, hy, hym⟩ := ((hend (-1) (mul_pos_of_neg_of_neg (by norm_num) hdb)).and
        (Ioo_mem_nhdsLT hab)).exists
      linarith [hsgn' a b ha hda hno y hym]
    · exact mul_neg_of_neg_of_pos hda hdb
    · exact mul_neg_of_pos_of_neg hda hdb
    · obtain ⟨y, hy, hym⟩ := ((hend 1 (mul_pos zero_lt_one hdb)).and (Ioo_mem_nhdsLT hab)).exists
      linarith [hsgn a b ha hda hno y hym]
  have hp1 := hopp x₁ x₂ h h₁.2 h₂.2 hno1
  rcases (hsimple x₁ h₁.2).lt_or_gt with hd | hd
  · have hd2 : 0 < deriv g x₂ := by nlinarith
    refine ⟨x₂, x₁ + 2 * π, hg, hgp, hlt, add_lt_add_of_lt_of_le h le_rfl, h₂.2, hper1, hd2.ne',
      hsimple _ hper1, hsgn _ _ h₂.2 hd2 hno2, fun θ hθ => ?_⟩
    rw [← hgp.sub_eq θ]
    exact hsgn' _ _ h₁.2 hd hno1 _ ⟨lt_sub_iff_add_lt.2 hθ.1, sub_lt_iff_lt_add.2 hθ.2⟩
  · have hd2 : deriv g x₂ < 0 := by nlinarith
    exact ⟨x₁, x₂, hg, hgp, h, hlt, h₁.2, h₂.2, hd.ne', hd2.ne,
      hsgn _ _ h₁.2 hd hno1, hsgn' _ _ h₂.2 hd2 hno2⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}

omit [RiemannSurface S] in
/-- **A circle across the fibres is a graph** over the core. -/
theorem exists_graph_of_acrossFibres (hG : IsBand G) {δ : ℝ → S}
    (hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ δ) (hδp : Periodic δ (2 * π))
    (hδi : ∀ s t, δ s = δ t → ∃ k : ℤ, s - t = k * (2 * π))
    (hmem : ∀ r, ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G q = δ r)
    (hacr : ∀ r (q : ℝ × ℝ), |q.2| < 1 → G q = δ r →
      signedArea (curveVelocity δ r) (bandDeriv G q (0, 1)) ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Periodic g (2 * π) ∧ (∀ x, |g x| < 1) ∧
      range δ = range fun x => G (x, g x) := by
  have hQ : ∀ r (q : ℝ × ℝ), |q.2| < 1 → G q = δ r →
      ∃ Q : ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ Q r ∧ Q r = q ∧ ∀ᶠ x in 𝓝 r, |(Q x).2| < 1 ∧ G (Q x) = δ x :=
    fun r q hq he => by
    obtain ⟨Q, hQc, hQr, hQe, -⟩ := hG.exists_lift (g := fun _ => (0 : ℝ)) (fun _ => rfl) hδ hq he
    refine ⟨Q, hQc, hQr, ((continuous_abs.comp continuous_snd).continuousAt.comp
      hQc.continuousAt |>.eventually_lt continuousAt_const (by simpa [hQr] using hq)).and ?_⟩
    exact hQe.mono fun x hx => hx.symm
  choose q hq hqδ using hmem
  have hangle : ∀ {p p' : ℝ × ℝ}, |p.2| < 1 → |p'.2| < 1 → G p = G p' →
      p.2 = p'.2 ∧ Circle.exp p.1 = Circle.exp p'.1 := fun {p p'} hp hp' he =>
    ⟨(hG.injective p p' hp hp' he).1, Circle.exp_eq_exp.2
      ((hG.injective p p' hp hp' he).2.imp fun k hk => by linarith)⟩
  have hu : Continuous fun r => Circle.exp (q r).1 := by
    refine continuous_iff_continuousAt.2 fun r => ?_
    obtain ⟨Q, hQc, -, hQe⟩ := hQ r (q r) (hq r) (hqδ r)
    refine (Circle.exp.continuous.continuousAt.comp
      (continuous_fst.continuousAt.comp hQc.continuousAt)).congr ?_
    filter_upwards [hQe] with x hx
    exact (hangle hx.1 (hq x) (hx.2.trans (hqδ x).symm)).2
  obtain ⟨s, ⟨-, hs⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨_, hu⟩ (0 : ℝ) (q 0).1 rfl
  have hse : ∀ r, Circle.exp (s r) = Circle.exp (q r).1 := congrFun hs
  set t : ℝ → ℝ := fun r => (q r).2
  have hst : ∀ r, G (s r, t r) = δ r := fun r => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hse r)
    rw [hk, hG.periodic_int]
    exact hqδ r
  -- smooth, with nowhere vanishing angular speed
  have hloc : ∀ r, ∃ Q : ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ Q r ∧ (fun x => (s x, t x)) =ᶠ[𝓝 r] Q := by
    intro r
    obtain ⟨Q, hQc, hQr, hQe⟩ := hQ r (s r, t r) (hq r) (hst r)
    refine ⟨Q, hQc, ?_⟩
    have hd : ∀ᶠ x in 𝓝 r, |s x - (Q x).1| < π := by
      refine ((s.continuous.continuousAt.sub (continuous_fst.continuousAt.comp
        hQc.continuousAt)).abs).eventually_lt continuousAt_const ?_
      simp [hQr, Real.pi_pos]
    filter_upwards [hQe, hd] with x hx hx'
    exact hG.eq_of_abs_lt (hq x) hx.1 ((hst x).trans hx.2.symm)
      (hx'.trans (by linarith [Real.pi_pos]))
  have hpair : ContDiff ℝ ∞ fun x => (s x, t x) := contDiff_iff_contDiffAt.2 fun r => by
    obtain ⟨Q, hQc, he⟩ := hloc r
    exact hQc.congr_of_eventuallyEq he
  have hsc : ContDiff ℝ ∞ s := contDiff_fst.comp hpair
  have htc : ContDiff ℝ ∞ t := contDiff_snd.comp (f := fun x => (s x, t x)) hpair
  have hs' : ∀ r, deriv s r ≠ 0 := fun r h0 => hacr r (s r, t r) (hq r) (hst r) (by
    rw [hG.curveVelocity_eq (γ := δ) (((hsc.differentiable (by simp)) r).hasDerivAt.prodMk
      ((htc.differentiable (by simp)) r).hasDerivAt)
      (Eventually.of_forall fun x => (hst x).symm), h0,
      show ((0 : ℝ), deriv t r) = deriv t r • ((0 : ℝ), (1 : ℝ)) by simp, map_smul]
    simp [signedArea]
    ring)
  -- the degree
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ r, s (r + 2 * π) = s r + k * (2 * π) := by
    have hp : ∀ r, ∃ k : ℤ, s (r + 2 * π) - s r = k * (2 * π) := fun r =>
      (hG.injective (s (r + 2 * π), t (r + 2 * π)) (s r, t r) (hq _) (hq r)
        (by rw [hst, hst, hδp r])).2
    choose k hk using hp
    have hkc : Continuous fun r => (k r : ℝ) := by
      refine ((s.continuous.comp (continuous_add_const (2 * π))).sub s.continuous).div_const
        (2 * π) |>.congr fun r => ?_
      rw [Pi.sub_apply, comp_apply, hk r, mul_div_cancel_right₀ _ (by positivity)]
    have hkz : Continuous k := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 hkc
    refine ⟨k 0, fun r => ?_⟩
    have := hk r
    rw [PreconnectedSpace.constant inferInstance hkz (x := r) (y := (0 : ℝ))] at this
    linarith
  have hmono : StrictMono s ∨ StrictAnti s := by
    have hd : ∀ x, DifferentiableAt ℝ s x := hsc.differentiable (by simp)
    have hsc' : Continuous (deriv s) := hsc.continuous_deriv (by simp)
    rcases (hs' 0).lt_or_gt with h | h
    · refine Or.inr (strictAnti_of_deriv_neg fun x => lt_of_not_ge fun hx => ?_)
      obtain ⟨y, -, hy⟩ :=
        intermediate_value_uIcc hsc'.continuousOn (mem_uIcc.2 (Or.inl ⟨h.le, hx⟩))
      exact hs' y hy
    · refine Or.inl (strictMono_of_deriv_pos fun x => lt_of_not_ge fun hx => ?_)
      obtain ⟨y, -, hy⟩ :=
        intermediate_value_uIcc hsc'.continuousOn (mem_uIcc.2 (Or.inr ⟨hx, h.le⟩))
      exact hs' y hy
  have hsinj : Injective s := hmono.elim StrictMono.injective StrictAnti.injective
  have hkn : ∀ (n : ℤ) r, s (r + n * (2 * π)) = s r + n * k * (2 * π) := fun n r => by
    have hp : Periodic (fun r => s r - r * k) (2 * π) := fun r => by
      simp only [hk r]; ring
    have : s (r + n * (2 * π)) - (r + n * (2 * π)) * k = s r - r * k := hp.int_mul n r
    linarith
  have hk0 : k ≠ 0 := fun h => by
    have := hsinj ((hk 0).trans (by simp [h]) : s (0 + 2 * π) = s 0)
    linarith [Real.pi_pos]
  have hsurj : Surjective s := by
    have hk' : (k : ℝ) * (2 * π) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 hk0) (by positivity)
    intro v
    set x := (v - s 0) / (k * (2 * π))
    have hv : s 0 + x * k * (2 * π) = v := by
      simp only [x]; field_simp; ring
    have hlo := hkn ⌊x⌋ 0
    have hhi := hkn (⌊x⌋ + 1) 0
    simp only [zero_add, Int.cast_add, Int.cast_one] at hlo hhi
    refine (intermediate_value_uIcc s.continuous.continuousOn
      (a := ⌊x⌋ * (2 * π)) (b := (⌊x⌋ + 1) * (2 * π)) ?_).imp fun y hy => hy.2
    rw [hlo, hhi, mem_uIcc]
    rcases lt_or_gt_of_ne hk' with h | h
    · exact Or.inr ⟨by nlinarith [Int.lt_floor_add_one x], by nlinarith [Int.floor_le x]⟩
    · exact Or.inl ⟨by nlinarith [Int.floor_le x], by nlinarith [Int.lt_floor_add_one x]⟩
  set e := (Equiv.ofBijective s ⟨hsinj, hsurj⟩).toHomeomorphOfContinuousClosed
    s.continuous (by
      rcases hmono with h | h
      · exact ((h.orderIsoOfSurjective _ hsurj).toHomeomorph.isClosedMap)
      · exact (((h.dual_right).orderIsoOfSurjective _ hsurj).toHomeomorph.isClosedMap))
  set σ : ℝ → ℝ := fun x => e.symm x
  have hσs : ∀ x, s (σ x) = x := fun x => e.apply_symm_apply x
  have hσ : ContDiff ℝ ∞ σ := e.contDiff_symm_deriv hs'
    (fun x => ((hsc.differentiable (by simp)) x).hasDerivAt) hsc
  set g : ℝ → ℝ := fun x => t (σ x)
  have hshift : ∀ (n : ℤ) x, σ (x + n * k * (2 * π)) = σ x + n * (2 * π) := fun n x =>
    hsinj (by rw [hσs, hkn, hσs])
  have hδn : ∀ (n : ℤ) r, δ (r + n * (2 * π)) = δ r := fun n r => hδp.int_mul n r
  have ht : ∀ (n : ℤ) r, t (r + n * (2 * π)) = t r := fun n r =>
    (hangle (hq _) (hq r) (by rw [hqδ, hqδ, hδn])).1
  have hone : k.natAbs = 1 := by
    refine natCast_eq_one_of_apart (f := g) (htc.continuous.comp hσ.continuous)
      (Int.natAbs_pos.2 hk0) (fun x => ?_) fun h2 x he => ?_
    · rcases Int.natAbs_eq k with h | h
      · have := hshift 1 x
        rw [show ((1 : ℤ) : ℝ) * k = (k.natAbs : ℝ) by
          rw [Int.cast_one, one_mul]
          exact (congrArg (Int.cast : ℤ → ℝ) h).trans (Int.cast_natCast _)] at this
        simp only [g, this, ht]
      · have := hshift (-1) x
        rw [show ((-1 : ℤ) : ℝ) * k = (k.natAbs : ℝ) by
          rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← Int.cast_neg]
          exact (congrArg (Int.cast : ℤ → ℝ) (show -k = (k.natAbs : ℤ) by omega)).trans
            (Int.cast_natCast _)] at this
        simp only [g, this, ht]
    · obtain ⟨m, hm⟩ := hδi (σ (x + 2 * π)) (σ x) (by
        rw [← hst, ← hst, hσs, hσs, show t (σ (x + 2 * π)) = t (σ x) from he, hG.periodic])
      have e1 : σ (x + 2 * π) = σ (x + m * k * (2 * π)) := by rw [hshift]; linarith
      have e2 := congrArg s e1
      rw [hσs, hσs] at e2
      have e3 : ((m * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast
        exact mul_right_cancel₀ (b := 2 * π) (by positivity) (by linarith)
      have := congrArg Int.natAbs (Int.cast_injective e3)
      rw [Int.natAbs_mul, Int.natAbs_one] at this
      exact absurd (Nat.eq_one_of_mul_eq_one_left this) (by omega)
  refine ⟨g, htc.comp hσ, fun x => ?_, fun x => hq _, ?_⟩
  · rcases Int.natAbs_eq k with h | h <;> rw [hone] at h
    · have := hshift 1 x
      simp only [h, Nat.cast_one, Int.cast_one, one_mul] at this
      simp only [g, this]
      simpa using ht 1 (σ x)
    · have := hshift (-1) x
      simp only [h, Nat.cast_one, Int.cast_neg, Int.cast_one, neg_mul_neg, one_mul] at this
      simp only [g, this]
      simpa using ht (-1) (σ x)
  · rw [← hsurj.range_comp fun x => G (x, g x)]
    refine congrArg range (funext fun r => ?_)
    show δ r = G (s r, t (σ (s r)))
    rw [hsinj (hσs (s r)), hst]

/-- **A circle across the fibres that crosses the core twice is a wave.** -/
theorem exists_band_wave_of_acrossFibres (hG : IsBand G) {δ : ℝ → S}
    (hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ δ) (hδp : Periodic δ (2 * π))
    (hδi : ∀ s t, δ s = δ t → ∃ k : ℤ, s - t = k * (2 * π))
    (hmem : ∀ r, ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G q = δ r)
    (hacr : ∀ r (q : ℝ × ℝ), |q.2| < 1 → G q = δ r →
      signedArea (curveVelocity δ r) (bandDeriv G q (0, 1)) ≠ 0)
    (hcore : ∀ r x, G (x, 0) = δ r →
      signedArea (curveVelocity δ r) (bandDeriv G (x, 0) (1, 0)) ≠ 0)
    (htwice : (range δ ∩ range fun x => G (x, 0)).ncard = 2) :
    ∃ G' : ℝ × ℝ → S, IsBand G' ∧ (∀ p, ∃ q, |q.2| < 1 ∧ G' p = G q) ∧
      (range fun s => G' (s, 0)) = (range fun s => G (s, 0)) ∧
      (range fun s => G' (s, wave (1 / 4, 0) s)) = range δ := by
  obtain ⟨g, hg, hgp, hgb, hr⟩ := exists_graph_of_acrossFibres hG hδ hδp hδi hmem hacr
  have hzero : ∀ {x}, g x = 0 → deriv g x ≠ 0 := fun {x} h0 hd => by
    obtain ⟨r, hr'⟩ : G (x, g x) ∈ range δ := hr.symm.subset (mem_range_self x)
    obtain ⟨Q, hQc, hQr, hQe, -⟩ := hG.exists_lift (g := g) hgp hδ (hgb x) hr'.symm
    have hd' := (hQc.differentiableAt (by simp)).hasDerivAt
    have hQg : ∀ᶠ u in 𝓝 r, (Q u).2 = g (Q u).1 := by
      filter_upwards [hQe, (continuous_abs.comp continuous_snd).continuousAt.comp
        hQc.continuousAt |>.eventually_lt continuousAt_const (by simpa [hQr] using hgb x)]
        with u hu hu'
      obtain ⟨y, hy⟩ : δ u ∈ range fun x => G (x, g x) := hr.subset (mem_range_self u)
      obtain ⟨h2, m, hm⟩ := hG.injective (Q u) (y, g y) hu' (hgb y) (hu.symm.trans hy.symm)
      rw [h2, show (Q u).1 = y + m * (2 * π) by linarith, hgp.int_mul]
    have h1 : (deriv Q r).2 = 0 := by
      have e1 : HasDerivAt (fun u => (Q u).2) (deriv Q r).2 r :=
        (hasFDerivAt_snd (p := Q r)).comp_hasDerivAt r hd'
      have e2 : HasDerivAt (fun u => g (Q u).1) (deriv g x * (deriv Q r).1) r := by
        refine ((hg.differentiable (by simp)) x).hasDerivAt.comp_of_eq r
          ((hasFDerivAt_fst (p := Q r)).comp_hasDerivAt r hd') ?_
        rw [hQr]
      rw [e1.unique (e2.congr_of_eventuallyEq hQg), hd, zero_mul]
    refine hcore r x ?_ ?_
    · rw [hr', h0]
    · rw [hG.curveVelocity_eq hd' hQe, show deriv Q r = (deriv Q r).1 • ((1 : ℝ), (0 : ℝ)) from
        Prod.ext (by simp) (by simp [h1]), map_smul, hQr, h0]
      simp [signedArea]
      exact sub_eq_zero.2 (mul_right_comm _ _ _)
  have hcount : {x | x ∈ Ico 0 (2 * π) ∧ g x = 0}.ncard = 2 := by
    rw [← htwice, show range δ ∩ range (fun x => G (x, 0)) =
      (fun x => G (x, 0)) '' {x | x ∈ Ico 0 (2 * π) ∧ g x = 0} from ?_]
    · refine (InjOn.ncard_image fun x hx y hy he => ?_).symm
      obtain ⟨-, m, hm⟩ := hG.injective (x, 0) (y, 0) (by simp) (by simp) he
      simp only at hm
      have hm1 : |(m : ℝ) * (2 * π)| < 1 * (2 * π) := by
        rw [← hm, one_mul, abs_lt]; constructor <;> linarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2]
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at hm1
      have hm0 : |m| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hm1 Real.two_pi_pos.le
      obtain rfl : m = 0 := Int.abs_lt_one_iff.1 hm0
      simpa [sub_eq_zero] using hm
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨hp, x, rfl⟩
        obtain ⟨y, hy⟩ := hr.subset hp
        obtain ⟨h2, m, hm⟩ := hG.injective (y, g y) (x, 0) (hgb y) (by simp) hy
        obtain ⟨z, hz, hz'⟩ := ((show Periodic (fun x => (G (x, 0), g x)) (2 * π) from
          fun x => by simp [hG.periodic, hgp x])).exists_mem_Ico₀ Real.two_pi_pos x
        simp only [Prod.mk.injEq] at hz' hm h2
        refine ⟨z, ⟨hz, ?_⟩, hz'.1.symm⟩
        rw [← hz'.2, show x = y + (-m : ℤ) * (2 * π) by push_cast; linarith, hgp.int_mul, h2]
      · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
        exact ⟨hr.symm.subset ⟨x, by simp only [hx]⟩, x, rfl⟩
  obtain ⟨a, b, h⟩ := exists_isTwoCrossing hg hgp (fun x => hzero) hcount
  obtain ⟨G', hG', hmem', hc', hw⟩ := exists_band_wave_of_graph hG hg hgp hgb h
  exact ⟨G', hG', hmem', hc', hw.trans hr.symm⟩

end FloerTheory.AbsoluteGrading
