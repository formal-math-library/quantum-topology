/-
Bands that follow the legs of the standard form are straight at every page.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.ShellCone
import Canon.Lemmas.FurtherNotions.KirbyValue.FrameMap
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.FollowsLegs
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardLegs

/-!
# Bands that follow the legs are straight

Near the feet the legs of the standard form run radially.  So a family of bands whose cores follow
the legs is straight at every page, with upward legs.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsOnRay`: the rays of the legs in the ball of a foot.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.FollowsLegs.isStraightUp`
-/

open Set Function Filter Metric Topology Skein EuclideanSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s m t n : ℕ} {k : ℕ → ℕ} {h w : ℝ} {hh : 2 < h}
  {b : Fin n → ℝ × ℝ → (standingBase s m t hh).region.Front}

/-- The point `v` of the ball in a foot lies on the ray of a leg. -/
def IsOnRay (k : ℕ → ℕ) (e : Stand s m t) (v : Space) : Prop :=
  v 1 = 0 ∧ 0 < e.side * v 2 ∧ ∃ j : Fin (e.count k),
    v 0 = 8 / 3 * offset (e.count k) j * (e.side * v 2)

/-- The rays of the legs are steep. -/
theorem IsOnRay.abs_lt {e : Stand s m t} {v : Space} (h : IsOnRay k e v) : |v 0| < |v 2| := by
  obtain ⟨-, h1, j, h2⟩ := h
  have h3 := abs_offset_lt j.2
  have h4 : |v 2| = e.side * v 2 := by
    rw [← abs_of_pos h1, abs_mul, e.abs_side, one_mul]
  rw [h2, h4, abs_mul, abs_of_pos h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3)]
  nlinarith

/-- Near the feet the cores of bands that follow the legs lie on the rays of the legs. -/
theorem Region.FollowsLegs.isOnRay (hL : (standingBase s m t hh).region.FollowsLegs s m t k h w b)
    (h4 : 4 ≤ h) {e : Stand s m t} {r : Bool} {v τ ν : Space} (hv : ‖v‖ < 2)
    (hf : (standingBase s m t hh).region.IsFrame (standardFoot e.number (e.level h) r) b v τ ν) :
    IsOnRay k e v ∧ ∃ x y : ℝ, 0 < y ∧ ν = x • τ - single 1 y := by
  set p := standardFoot e.number (e.level h) r v with hp
  have hf' := Region.IsFrame.apply (a := id) (f := standardFoot e.number (e.level h) r) hf
    (contDiff_standardFoot _ _ r)
  rw [fderiv_standardFoot, ← hp] at hf'
  have h0 := abs_le.1 ((PiLp.norm_apply_le v 0).trans hv.le)
  have h2 := abs_lt.1 ((PiLp.norm_apply_le v 2).trans_lt hv)
  have hp2 : p 2 = e.level h + v 2 / 8 := standardFoot_apply_two _ _ _ _
  have key : (p ∈ lowerLegs s m k 0 ∪ upperLegs t h 0) ∧ ∃ x y : ℝ, 0 < y ∧
      (footLinear r).toContinuousLinearMap ν =
        x • (footLinear r).toContinuousLinearMap τ - single 1 y := by
    have h1 : ∀ z : ℝ, z = p 2 → !₂[p 0, p 1, z] = p := by
      rintro _ rfl
      ext j
      fin_cases j <;> rfl
    rcases hL.of_isFrame p _ _ hf' with ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩ | ⟨-, -, -, h5, h6⟩
    · rw [h1 _ (min_eq_left _)] at h6
      · exact ⟨Or.inl h6, h7⟩
      · rw [hp2] at h5 ⊢
        obtain i | i | i := e <;> simp only [Stand.level] at h5 ⊢ <;> linarith
    · rw [h1 _ (max_eq_left _)] at h6
      · exact ⟨Or.inr h6, h7⟩
      · rw [hp2] at h5 ⊢
        obtain i | i | i := e <;> simp only [Stand.level] at h5 ⊢ <;> linarith
    · rw [hp2] at h5 h6
      obtain i | i | i := e <;> simp only [Stand.level] at h5 h6 <;> linarith
  obtain ⟨h5, x, y, hy, h6⟩ := key
  refine ⟨?_, x, 8 * y, by linarith, ?_⟩
  · obtain ⟨σ, r', h7, h8, h9, h10⟩ := mem_legs_union_iff.1 h5
    have h11 := abs_lt.1 σ.abs_shift_lt
    have h12 := σ.1.reach_mem.2
    have hp0 := standardFoot_apply_zero e.number (e.level h) r v
    rw [← hp] at hp0
    have h13 : σ.1 = e ∧ r' = r := by
      have h14 : |(if r' then -1 else 1) * (σ.shift * spread (σ.1.rise h p))| < 3 / 16 := by
        have := spread_le_one (σ.1.rise h p)
        have := spread_pos h7
        have : |σ.shift * spread (σ.1.rise h p)| < 3 / 16 := by
          rw [abs_mul, abs_of_pos (spread_pos h7)]
          nlinarith [σ.abs_shift_lt, abs_nonneg σ.shift]
        cases r' <;> simpa using this
      have h15 : |(if r then -1 else 1) * v 0 / 8| ≤ 1 / 4 := by
        have : |v 0 / 8| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
        cases r
        · simpa using this
        · simpa [neg_div] using this
      rw [abs_lt] at h14
      rw [abs_le] at h15
      obtain ⟨h16, h17⟩ := eq_of_abs_sub_lt (n := σ.1.number) (n' := e.number) (b := r') (b' := r)
        (abs_lt.2 ⟨by linarith, by linarith⟩)
      refine ⟨Stand.eq_of_number_eq hh h16 ?_, h17⟩
      have h18 : |p 2 - σ.1.level h| ≤ 1 := by
        have := abs_mul σ.1.side (p 2 - σ.1.level h)
        rw [σ.1.abs_side, one_mul, abs_of_pos (show 0 < σ.1.side * (p 2 - σ.1.level h) from h7)]
          at this
        rw [← this]
        exact h8.trans h12
      rw [abs_le] at h18 ⊢
      constructor <;> linarith
    obtain ⟨e', j⟩ := σ
    obtain ⟨rfl, rfl⟩ := h13
    have h14 : Stand.rise h e' p = e'.side * v 2 / 8 := by
      rw [Stand.rise, hp2]
      ring
    have h15 : spread (Stand.rise h e' p) = e'.side * v 2 / 3 := by
      have h16 : e'.side * v 2 ≤ 2 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, e'.abs_side, one_mul]
        exact abs_le.2 ⟨h2.1.le, h2.2.le⟩
      rw [spread_of_le (by rw [h14]; linarith), h14]
      ring
    rw [h14] at h7
    rw [h15, hp0] at h10
    have h16 : v 1 / 8 = 0 := by
      have h17 : p 1 = v 1 / 8 := by
        rw [hp]
        cases r' <;> rfl
      rw [← h17]
      exact abs_eq_zero.1 (le_antisymm (by simpa using h9) (abs_nonneg _))
    refine ⟨by linarith, by linarith, j, ?_⟩
    change _ = _ + _ + (if r' then -1 else 1) * (offset (e'.count k) j * _) at h10
    cases r'
    · simp only [Bool.false_eq_true, if_false, one_mul] at h10
      linarith
    · simp only [if_true] at h10
      linarith
  · ext j
    have h7 := congrArg (fun p : Space => p j) h6
    cases r <;> fin_cases j <;> simp [footLinear] at h7 ⊢ <;> linarith

/-- Near the feet the cores of bands that follow the legs run along the rays of the legs. -/
theorem Region.FollowsLegs.exists_smul (hb : IsBandGerm (𝓡 3) b)
    (hL : (standingBase s m t hh).region.FollowsLegs s m t k h w b) (h4 : 4 ≤ h) {e : Stand s m t}
    {r : Bool} {v τ ν : Space} (hv : ‖v‖ < 2)
    (hf : (standingBase s m t hh).region.IsFrame (standardFoot e.number (e.level h) r) b v τ ν) :
    ∃ a : ℝ, τ = a • v := by
  obtain ⟨i, u, κ, hκ, hev, rfl, rfl, -⟩ := hf
  have hκ1 := (hκ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : ℝ)))
  have hκ0 : ContinuousAt (fun x => κ (x, 0)) u := hκ1.continuousAt
  have hray : ∀ᶠ x in 𝓝 u, IsOnRay k e (κ (x, 0)) := by
    have hc : Tendsto (fun x : ℝ => (x, (0 : ℝ))) (𝓝 u) (𝓝 (u, 0)) := by
      exact Continuous.tendsto (by fun_prop) u
    filter_upwards [hc hev, hκ0.norm.eventually_lt_const hv] with x h1 h2
    obtain ⟨τ, ν, h3⟩ := OneHandlebody.exists_isFrame hb (mem_feet_iff.2 ⟨e, rfl⟩)
      (mem_closedBall_zero_iff.2 h2.le) h1
    exact (hL.isOnRay h4 h2 h3).1
  let c (x : ℝ) : ℝ := κ (x, 0) 0 / (e.side * κ (x, 0) 2)
  have hv0 := hray.self_of_nhds
  have hκj (j : Fin 3) : ContinuousAt (fun x => κ (x, 0) j) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.comp hκ0
  have hc : ContinuousAt c u := (hκj 0).div (continuousAt_const.mul (hκj 2)) hv0.2.1.ne'
  have hfin : (range (fun j : Fin (e.count k) => 8 / 3 * offset (e.count k) j) \ {c u}).Finite :=
    (finite_range _).sdiff
  have hcu : ∀ᶠ x in 𝓝 u, c x = c u := by
    filter_upwards [hray, hc (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with x h1 h2
    by_contra hne
    obtain ⟨-, h3, j, h5⟩ := h1
    refine h2 ⟨⟨j, ?_⟩, hne⟩
    show _ = κ (x, 0) 0 / (e.side * κ (x, 0) 2)
    rw [h5, mul_div_cancel_right₀ _ h3.ne']
  let z : Space := !₂[c u, 0, e.side]
  let P : Space →L[ℝ] Space :=
    (e.side • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight z - ContinuousLinearMap.id ℝ Space
  have hP (y : Space) : P y = (e.side * y 2) • z - y := rfl
  have hPκ : ∀ᶠ x in 𝓝 u, P (κ (x, 0)) = 0 := by
    filter_upwards [hray, hcu] with x ⟨h1, h2, _⟩ h3
    have h5 := e.sq_side
    rw [hP, sub_eq_zero]
    ext j
    fin_cases j
    · show e.side * κ (x, 0) 2 * c u = κ (x, 0) 0
      rw [← h3]
      exact mul_div_cancel₀ _ h2.ne'
    · show e.side * κ (x, 0) 2 * 0 = κ (x, 0) 1
      rw [h1, mul_zero]
    · show e.side * κ (x, 0) 2 * e.side = κ (x, 0) 2
      linear_combination κ (x, 0) 2 * h5
  have hPτ : P (fderiv ℝ κ (u, 0) (1, 0)) = 0 :=
    (P.hasFDerivAt.comp_hasDerivAt u hκ1).unique ((hasDerivAt_const u 0).congr_of_eventuallyEq hPκ)
  have hPv := hPκ.self_of_nhds
  rw [hP, sub_eq_zero] at hPτ hPv
  exact ⟨e.side * fderiv ℝ κ (u, 0) (1, 0) 2 / (e.side * κ (u, 0) 2), hPτ.symm.trans
    (((congrArg (· • z) (div_mul_cancel₀ _ hv0.2.1.ne')).symm.trans (smul_smul _ _ z).symm).trans
      (congrArg _ hPv))⟩

/-- **Bands that follow the legs are straight** at every page, with upward legs. -/
theorem Region.FollowsLegs.isStraightUp {c : ℝ} {V : OneHandlebody s t}
    {b : Fin n → ℝ × ℝ → V.region.Front} (hb : IsBandFamily (𝓡 3) b)
    (hV : V.handles = {φ | ∃ i < m, φ = standardFoot (s + i) (1 / 2)}) (hh : 4 ≤ V.height)
    (hL : V.region.FollowsLegs s m t k V.height w b) (hc : c ∈ Ioo (1 / 2 : ℝ) 2) :
    V.IsStraightUp b c := by
  obtain ⟨h, h1, H, h2, h3⟩ := V
  obtain rfl : H = standingFeet s m := hV
  have hh' : 2 < h := lt_of_lt_of_le (by norm_num) hh
  change (standingBase s m t hh').IsStraightUp b c
  have hρ (φ : AttachingMap) (e : Bool) := cutRadius_mem (c := fun _ => c) (φ := φ) hc e
  refine ⟨⟨hb.isBandGerm, OneHandlebody.isCut_cutRadius fun _ _ => hc, ?_⟩, ?_⟩
  · have h5 := hρ (standardFoot 0 0) false
    have h6 := hρ (standardFoot 0 0) true
    refine ⟨min (2 - cutRadius (fun _ => c) (standardFoot 0 0) false)
      (2 - cutRadius (fun _ => c) (standardFoot 0 0) true),
      lt_min (by linarith [h5.2]) (by linarith [h6.2]), fun φ hφ r v τ ν hv hf => ?_⟩
    have hv2 : ‖v‖ < 2 := by
      have h7 := (abs_lt.1 hv).2
      cases r
      · have h8 := h7.trans_le (min_le_left _ _)
        change ‖v‖ - c < 2 - c at h8
        linarith
      · have h8 := h7.trans_le (min_le_right _ _)
        change ‖v‖ - c⁻¹ < 2 - c⁻¹ at h8
        linarith
    obtain ⟨e, rfl⟩ := mem_feet_iff.1 hφ
    obtain ⟨h7, x, y, hy, rfl⟩ := Region.FollowsLegs.isOnRay (hh := hh') hL hh hv2 hf
    obtain ⟨a, rfl⟩ := Region.FollowsLegs.exists_smul (hh := hh') hb.isBandGerm hL hh hv2 hf
    exact ⟨h7.1, h7.abs_lt, ⟨a, rfl⟩, y, hy, x * a, by rw [smul_smul]⟩
  · intro φ hφ r
    refine eq_empty_of_forall_notMem ?_
    rintro v ⟨hv, hv', τ, ν, hf⟩
    obtain ⟨e, he, rfl⟩ : ∃ e : Stand s m t, e.side = 1 ∧
        φ = standardFoot e.number (e.level h) := by
      obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := hφ
      · exact ⟨.inl ⟨i, hi⟩, rfl, rfl⟩
      · exact ⟨.inr (.inl ⟨i, hi⟩), rfl, rfl⟩
    have h5 := (Region.FollowsLegs.isOnRay (hh := hh') hL hh (hv.trans_lt (hρ _ r).2) hf).1.2.1
    rw [he] at h5
    simp only [RibbonGraphB.outward, Bool.false_eq_true, if_false] at hv'
    linarith

end FurtherNotions.RelativeHandlebody

end
