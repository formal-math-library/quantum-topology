/-
Functions on the covering of a curve of genus two with poles over two branch points.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveForm

/-!
# Functions on the covering of a curve of genus two

Let `v` be the square roots of the factors of the form of the curve, and let `a ≠ 1` be the sheet
exchange which belongs to one of the three linear factors.  A function on the covering which changes
its sign under `a` and has at most simple poles, over the branch points of the other two linear
factors, is a combination of quotients of the roots.  It vanishes over the branch point of the first
factor.

## Main results

* `FurtherProofs.PropertyP.exists_mul_eq_of_smul_eq`: functions with the signs of a component.
* `FurtherProofs.PropertyP.exists_eq_of_smul_eq_neg`: functions which change their sign.
* `FurtherProofs.PropertyP.tendsto_zero_of_smul_eq_neg`: such functions have zeros.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff Quaternion
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

/-- The second affine coordinate of a finite point in terms of the roots. -/
theorem IsCurveLift.snd_coords_eq {r : Curve 2} {v : Fin 4 → ℂ} (h : IsCurveLift r v)
    (hr : r ∈ piece false) :
    (coords false r).2 = (∏ m, v m) / ((5 * v 0 ^ 2 / 21 - v 1 ^ 2) / 2) ^ 3 := by
  obtain ⟨p, q, hpq, hv, hr'⟩ := h
  obtain ⟨hf, -, hc, -⟩ := coords_of_eq_enc hpq hr'
  have h1 : (5 * v 0 ^ 2 / 21 - v 1 ^ 2) / 2 = q := by
    rw [hv, hv]
    simp [curveFactor]
    ring
  rw [hc (hf.1 hr), h1]

/-- The first roots vanish only at the branch points. -/
theorem IsCurveLift.ne_zero {r : Curve 2} {v : Fin 4 → ℂ} (h : IsCurveLift r v) (j : Fin 3)
    (hr : r ∈ piece false → (coords false r).2 = 0 →
      curveFactor (coords false r).1 1 j.castSucc ≠ 0) : v j.castSucc ≠ 0 := fun h0 => by
  have h1 := h
  obtain ⟨p, q, hpq, hv, hr'⟩ := h
  obtain ⟨hf, -, hc, -⟩ := coords_of_eq_enc hpq hr'
  have h2 : curveFactor p q j.castSucc = 0 := by rw [← hv, h0, zero_pow two_ne_zero]
  by_cases hq : q = 0
  · refine hpq.elim (fun hp => hp ?_) fun h => h hq
    fin_cases j <;> simpa [curveFactor, hq] using h2
  · refine hr (hf.2 hq) ?_ ?_
    · rw [h1.snd_coords_eq (hf.2 hq), Finset.prod_eq_zero (Finset.mem_univ j.castSucc) h0, zero_div]
    · rw [hc hq]
      fin_cases j <;> simp [curveFactor] at h2 ⊢ <;> field_simp <;> linear_combination h2

variable {i j k : Fin 3} {U : curveRoots.Cover → ℂ}

private theorem prod_eq (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (v : Fin 4 → ℂ) :
    ∏ m, v m = v i.castSucc * v j.castSucc * v k.castSucc * v 3 := by
  obtain ⟨σ, rfl, rfl, rfl⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by
    clear v
    revert i j k
    decide
  rw [Fin.prod_univ_castSucc, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  rfl

/-- The quotient of two roots has the signs of the remaining component. -/
theorem scaleLift_div_scaleLift (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {μ : ℂ} (hμ : μ ≠ 0)
    (g : Fin 2 → ℤˣ) (v : Fin 4 → ℂ) :
    scaleLift μ g v j.castSucc / scaleLift μ g v i.castSucc =
      (quaternionSign g k : ℤ) * (v j.castSucc / v i.castSucc) := by
  have h0 : ∀ x y : ℂ, μ * x / (μ * y) = x / y := fun x y => mul_div_mul_left x y hμ
  rcases Int.units_eq_one_or (g 0) with h3 | h3 <;>
    rcases Int.units_eq_one_or (g 1) with h4 | h4 <;> fin_cases i <;> fin_cases j <;>
    fin_cases k <;> simp [scaleLift, quaternionSign, h3, h4, h0, neg_div, div_neg] at hij hik hjk ⊢

/-- **Functions with the signs of a component** and at most simple poles over two branch points are
multiples of a quotient of two roots. -/
theorem exists_mul_eq_of_smul_eq (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hU : ∀ p, curveRoots.proj p ∈ ordinary 2 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) U p)
    (hg : ∀ g p, curveRoots.proj p ∈ ordinary 2 → U (g • p) = (quaternionSign g k : ℤ) * U p)
    (hb : ∀ p₀, ∃ C, ∀ᶠ p in 𝓝 p₀, curveRoots.proj p ∈ ordinary 2 → ∀ v, IsCoverLift p v →
      ‖v j.castSucc * v k.castSucc‖ * ‖U p‖ ≤ C * liftSize v) :
    ∃ c, ∀ p, curveRoots.proj p ∈ ordinary 2 → ∀ v, IsCoverLift p v →
      U p * v j.castSucc = c * v i.castSucc := by
  choose s hs using surjective_proj_curveRoots
  choose V hV using IsCoverLift.exists_eq
  have hne : ∀ {r v}, r ∈ ordinary 2 → IsCurveLift r v → ∀ m : Fin 3, v m.castSucc ≠ 0 :=
    fun hr hv m => hv.ne_zero m fun _ h => absurd h hr.2
  -- the quotient is a function on the curve
  set w : Curve 2 → ℂ := fun r => U (s r) * (V (s r) j.castSucc / V (s r) i.castSucc)
  have hw : ∀ p, curveRoots.proj p ∈ ordinary 2 → ∀ v, IsCoverLift p v →
      w (curveRoots.proj p) = U p * (v j.castSucc / v i.castSucc) := fun p hp v hv => by
    obtain ⟨g, hgp⟩ := RootData.proj_eq_iff.1 (hs (curveRoots.proj p)).symm
    obtain ⟨μ, hμ, h1⟩ := (hv.smul g).exists_scaleLift (hV (g • p))
    have h2 : ((quaternionSign g k : ℤ) : ℂ) * (quaternionSign g k : ℤ) = 1 := by
      rcases Int.units_eq_one_or (quaternionSign g k) with h | h <;> simp [h]
    simp only [w]
    rw [← hgp, hg g p hp, h1, scaleLift_div_scaleLift hij hik hjk hμ,
      scaleLift_div_scaleLift hij hik hjk one_ne_zero]
    have h3 : ((quaternionSign 1 k : ℤˣ) : ℤ) = 1 := by fin_cases k <;> simp [quaternionSign]
    rw [h3, Int.cast_one, one_mul]
    linear_combination U p * (v j.castSucc / v i.castSucc) * h2
  -- the bounds near a point
  have hloc : ∀ r₀, ∃ (v : Curve 2 → Fin 4 → ℂ) (C : ℝ), ContinuousAt v r₀ ∧
      IsCurveLift r₀ (v r₀) ∧ ∀ᶠ r in 𝓝 r₀, r ∈ ordinary 2 → IsCurveLift r (v r) ∧
        ∃ z : ℂ, w r = z * (v r j.castSucc / v r i.castSucc) ∧
          ‖v r j.castSucc * v r k.castSucc * z‖ ≤ C := fun r₀ => by
    obtain ⟨p₀, rfl⟩ := surjective_proj_curveRoots r₀
    obtain ⟨ψ, hψ, hψe⟩ := exists_section_proj p₀
    obtain ⟨v, hv, hvl⟩ := exists_isCoverLift p₀
    obtain ⟨C, hC⟩ := hb p₀
    have h1 := hψe.self_of_nhds.1.continuousAt
    rw [ContinuousAt, hψ] at h1
    have h2 : ContinuousAt (fun r => |C| * liftSize (v r)) (curveRoots.proj p₀) := by
      have h3 := fun m => (continuousAt_pi.1 hv.continuousAt m).norm.pow 2
      exact (((h3 0).add (h3 1)).add (h3 2)).const_mul _
    refine ⟨v, |C| * liftSize (v (curveRoots.proj p₀)) + 1, hv.continuousAt,
      hvl.self_of_nhds.1, ?_⟩
    filter_upwards [h1.eventually hC, h1.eventually hvl, hψe,
      h2.eventually_lt_const (lt_add_one _)] with r h3 h4 h5 h6 hr
    rw [h5.2] at h3 h4
    have h7 := h4.1
    rw [h5.2] at h7
    refine ⟨h7, U (ψ r), ?_, ?_⟩
    · rw [← hw (ψ r) (h5.2.symm ▸ hr) _ h4, h5.2]
    · rw [norm_mul]
      refine (h3 hr _ h4).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) ?_).trans h6.le)
      unfold liftSize
      positivity
  choose e he hey hee using exists_branchPoint
  have hhol : ∀ r ∈ ordinary 2, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) w r := fun r hr => by
    obtain ⟨p₀, rfl⟩ := surjective_proj_curveRoots r
    obtain ⟨ψ, hψ, hψe⟩ := exists_section_proj p₀
    obtain ⟨v, hv, hvl⟩ := exists_isCoverLift p₀
    have h1 := hψe.self_of_nhds.1.continuousAt
    rw [ContinuousAt, hψ] at h1
    have h2 : w =ᶠ[𝓝 (curveRoots.proj p₀)] fun r =>
        U (ψ r) * (v r j.castSucc / v r i.castSucc) := by
      filter_upwards [h1.eventually hvl, hψe, (isOpen_ordinary 2).mem_nhds hr] with r h4 h5 h6
      rw [h5.2] at h4
      rw [← hw (ψ r) (h5.2.symm ▸ h6) _ h4, h5.2]
    have h3 := fun m => (contMDiffAt_pi_space.1 hv m).mdifferentiableAt (by simp)
    exact ((MDifferentiableAt.comp _ (I' := 𝓘(ℂ)) (hψ.symm ▸ hU p₀ hr) hψe.self_of_nhds.1).mul
      ((h3 _).div (h3 _) (hne hr hvl.self_of_nhds.1 i))).congr_of_eventuallyEq h2
  have hbd : ∀ {r₀} {v : Curve 2 → Fin 4 → ℂ} {C : ℝ} {K f : Curve 2 → ℂ}, ContinuousAt K r₀ →
      (∀ᶠ r in 𝓝 r₀, r ∈ ordinary 2 → ∃ z : ℂ, f r = v r j.castSucc * v r k.castSucc * z * K r ∧
        ‖v r j.castSucc * v r k.castSucc * z‖ ≤ C) →
          ∀ᶠ r in 𝓝 r₀, r ∈ ordinary 2 → ‖f r‖ ≤ |C| * (‖K r₀‖ + 1) := fun {r₀ v C K f} hK h => by
    filter_upwards [h, hK.norm.eventually_lt_const (lt_add_one _)] with r h2 h3 hr
    obtain ⟨z, h4, h5⟩ := h2 hr
    rw [h4, norm_mul]
    exact mul_le_mul (h5.trans (le_abs_self C)) h3.le (norm_nonneg _) (abs_nonneg C)
  have hbd' : ∀ {r₀} {v : Curve 2 → Fin 4 → ℂ} {C : ℝ}, ContinuousAt v r₀ →
      v r₀ k.castSucc ≠ 0 → v r₀ i.castSucc ≠ 0 → (∀ᶠ r in 𝓝 r₀, r ∈ ordinary 2 →
        IsCurveLift r (v r) ∧ ∃ z : ℂ, w r = z * (v r j.castSucc / v r i.castSucc) ∧
          ‖v r j.castSucc * v r k.castSucc * z‖ ≤ C) →
            ∃ B, ∀ᶠ r in 𝓝 r₀, r ∈ ordinary 2 → ‖w r‖ ≤ B := fun {r₀ v C} hv h0 h1 h => by
    refine ⟨_, hbd (v := v) (C := C) (K := fun r => (v r k.castSucc * v r i.castSucc)⁻¹)
      (((continuousAt_pi.1 hv _).mul (continuousAt_pi.1 hv _)).inv₀ (mul_ne_zero h0 h1)) ?_⟩
    filter_upwards [h] with r h2 hr
    obtain ⟨h3, z, h4, h5⟩ := h2 hr
    have h6 := hne hr h3 k
    have h7 := hne hr h3 i
    exact ⟨z, by rw [h4]; field_simp, h5⟩
  obtain ⟨c, hc⟩ := exists_eq_of_poles le_rfl (he k) (hey k) (he i) (hey i) hhol
    (fun r hr hy => by
      obtain ⟨v, C, hv, hvr, h1⟩ := hloc r
      have h2 := fun m => continuousAt_pi.1 hv m
      have h3 := (hvr.exists_ne_zero hr).1
      have h4 := hbd (v := v) (C := C) (f := fun r => (coords false r).2 * w r)
        (K := fun r => v r j.castSucc * v r 3 / ((5 * v r 0 ^ 2 / 21 - v r 1 ^ 2) / 2) ^ 3)
        (r₀ := r) (((h2 _).mul (h2 3)).div (((((h2 0).pow 2).const_mul 5).div_const 21 |>.sub
          ((h2 1).pow 2)).div_const 2 |>.pow 3) (pow_ne_zero 3 h3)) (by
            filter_upwards [h1] with q h5 hq
            obtain ⟨h6, z, h7, h8⟩ := h5 hq
            have h9 := hne hq h6 i
            refine ⟨z, ?_, h8⟩
            rw [h6.snd_coords_eq hq.1, h7, prod_eq hij hik hjk]
            field_simp)
      by_cases h5 : r = e k ∨ r = e i
      · exact ⟨_, h4.mono fun q hq hq' => ⟨hq hq', fun h6 h7 => absurd h5 (by simp [h6, h7])⟩⟩
      · rw [not_or] at h5
        obtain ⟨B, hB⟩ := hbd' hv (hvr.ne_zero k fun h6 h7 h8 => h5.1 (hee k r h6 h7 h8))
          (hvr.ne_zero i fun h6 h7 h8 => h5.2 (hee i r h6 h7 h8)) h1
        exact ⟨_, (h4.and hB).mono fun q hq hq' =>
          ⟨(hq.1 hq').trans (le_max_left _ B), fun _ _ => (hq.2 hq').trans (le_max_right _ B)⟩⟩)
    (fun r hr => by
      obtain ⟨v, C, hv, hvr, h1⟩ := hloc r
      exact hbd' hv (hvr.ne_zero k fun h => absurd h hr) (hvr.ne_zero i fun h => absurd h hr) h1)
  refine ⟨c, fun p hp v hv => ?_⟩
  have h1 := hne hp hv.1 i
  rw [← hc _ hp, hw p hp v hv]
  field_simp

/-- The roots of another sheet are equally long. -/
theorem norm_scaleLift_one (g : Fin 2 → ℤˣ) (v : Fin 4 → ℂ) (m : Fin 3) :
    ‖scaleLift 1 g v m.castSucc‖ = ‖v m.castSucc‖ := by
  rcases Int.units_eq_one_or (g 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (g 1) with h1 | h1 <;> fin_cases m <;> simp [scaleLift, h0, h1]

private theorem ne_add : ∀ l : Fin 3, l ≠ l + 1 ∧ l ≠ l + 2 ∧ l + 1 ≠ l + 2 := by decide

/-- The group acts by holomorphic maps. -/
theorem mdifferentiableAt_smul_cover (g : Fin 2 → ℤˣ) (p : curveRoots.Cover) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun p : curveRoots.Cover => g • p) p := by
  have hc : Continuous fun p : curveRoots.Cover => g • p :=
    (RootData.contMDiff_smul (I := 𝓘(ℝ, ℂ)) (n := ∞) g).continuous
  have hl := isLocalDiffeomorph_curveRoots_proj (g • p)
  refine (MDifferentiableAt.comp p (I' := 𝓘(ℂ)) (hl.localInverse_contMDiffAt.mdifferentiableAt
    (by simp)) ((isLocalDiffeomorph_curveRoots_proj.contMDiff p).mdifferentiableAt
      (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.eventually hl.localInverse_eventuallyEq_left] with z hz
  exact hz.symm

/-- There are points over each of the first three branch points. -/
theorem exists_isCoverLift_eq_zero (l : Fin 3) :
    ∃ p, ∀ v, IsCoverLift p v → v l.castSucc = 0 := by
  have h1 : curveFactor (![-1, -3 / 5, -12 / 13] l) 1 l.castSucc = 0 := by
    fin_cases l <;> norm_num [curveFactor]
  obtain ⟨e, -, he, hec⟩ := exists_point (g := 2) (k := false)
    (c := (![-1, -3 / 5, -12 / 13] l, 0)) (by
      rw [zero_pow two_ne_zero]
      exact ((prod_curveFactor _ 1).symm.trans
        (Finset.prod_eq_zero (Finset.mem_univ _) h1)).symm)
  obtain ⟨p, rfl⟩ := surjective_proj_curveRoots e
  refine ⟨p, fun v hv => ?_⟩
  by_contra h2
  obtain ⟨s, t, hst, hv1, hr⟩ := hv.1
  obtain ⟨hf, -, hc, -⟩ := coords_of_eq_enc hst hr
  have ht := hf.1 he
  have h3 := congrArg Prod.fst hec
  rw [hc ht] at h3
  replace h3 := (div_eq_iff ht).1 h3
  refine h2 (pow_eq_zero_iff two_ne_zero |>.1 ((hv1 _).trans ?_))
  rw [h3]
  fin_cases l <;> simp [curveFactor] <;> ring

variable {l : Fin 3} {a : Fin 2 → ℤˣ} {u : curveRoots.Cover → ℂ}
  (hal : quaternionSign a l = 1) (ha : a ≠ 1)
  (hu : ∀ p, curveRoots.proj p ∈ ordinary 2 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u p)
  (hua : ∀ p, curveRoots.proj p ∈ ordinary 2 → u (a • p) = -u p)
  (hb : ∀ p₀, ∃ C, ∀ᶠ p in 𝓝 p₀, curveRoots.proj p ∈ ordinary 2 → ∀ v, IsCoverLift p v →
    ‖v (l + 1).castSucc * v (l + 2).castSucc‖ * ‖u p‖ ≤ C * liftSize v)
include hal ha hu hua hb

/-- **Functions which change their sign under one sheet exchange** and have at most simple poles
over two branch points are combinations of two quotients of roots. -/
theorem exists_eq_of_smul_eq_neg : ∃ c₁ c₂, ∀ p, curveRoots.proj p ∈ ordinary 2 → ∀ v,
    IsCoverLift p v →
      u p = v l.castSucc * (c₁ / v (l + 1).castSucc + c₂ / v (l + 2).castSucc) := by
  set U : Fin 3 → curveRoots.Cover → ℂ := fun k p => ∑ g, (quaternionSign g k : ℤ) * u (g • p)
  have hqs : ∀ g h k, quaternionSign (g * h) k = quaternionSign g k * quaternionSign h k := by
    decide
  have hU : ∀ k p, curveRoots.proj p ∈ ordinary 2 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (U k) p :=
    fun k p hp => by
      have h1 := MDifferentiableAt.sum (I := 𝓘(ℂ)) (t := Finset.univ) (z := p)
        (f := fun (g : Fin 2 → ℤˣ) p => ((quaternionSign g k : ℤ) : ℂ) * u (g • p))
        fun g _ => mdifferentiableAt_const.mul (MDifferentiableAt.comp p (I' := 𝓘(ℂ))
          (hu (g • p) hp) (mdifferentiableAt_smul_cover g p))
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun p => by
        simp only [U, Finset.sum_apply])
  have hg : ∀ k g p, U k (g • p) = (quaternionSign g k : ℤ) * U k p := fun k g p => by
    simp only [U, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    rw [Equiv.coe_mulRight, hqs, mul_smul]
    rcases Int.units_eq_one_or (quaternionSign g k) with h1 | h1 <;> simp [h1]
  have hUb : ∀ k p₀, ∃ C, ∀ᶠ p in 𝓝 p₀, curveRoots.proj p ∈ ordinary 2 → ∀ v, IsCoverLift p v →
      ‖v (l + 1).castSucc * v (l + 2).castSucc‖ * ‖U k p‖ ≤ C * liftSize v := fun k p₀ => by
    choose C hC using fun g : Fin 2 → ℤˣ => hb (g • p₀)
    refine ⟨∑ g, C g, ?_⟩
    filter_upwards [eventually_all.2 fun g =>
      (mdifferentiableAt_smul_cover g p₀).continuousAt.eventually (hC g)] with p h1 hp v hv
    rw [Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    have h2 := h1 g hp _ (hv.smul g)
    rw [norm_mul, norm_scaleLift_one, norm_scaleLift_one, ← norm_mul, liftSize_scaleLift, norm_one,
      one_pow, one_mul] at h2
    rcases Int.units_eq_one_or (quaternionSign g k) with h3 | h3 <;> simpa [h3] using h2
  obtain ⟨c₁, h₁⟩ := exists_mul_eq_of_smul_eq (ne_add l).2.1 (ne_add l).1 (ne_add l).2.2.symm
    (hU (l + 1)) (fun g p _ => hg _ g p) fun p₀ => (hUb (l + 1) p₀).imp fun C hC =>
      hC.mono fun p h hp v hv => mul_comm (v _) (v _) ▸ h hp v hv
  obtain ⟨c₂, h₂⟩ := exists_mul_eq_of_smul_eq (ne_add l).1 (ne_add l).2.1 (ne_add l).2.2
    (hU (l + 2)) (fun g p _ => hg _ g p) (hUb (l + 2))
  refine ⟨c₂ / 4, c₁ / 4, fun p hp v hv => ?_⟩
  have h3 : U (l + 1) p + U (l + 2) p = 4 * u p := by
    have h4 : ∀ (l : Fin 3) (a : Fin 2 → ℤˣ), quaternionSign a l = 1 → a ≠ 1 → ∀ g,
        ((quaternionSign g (l + 1) : ℤ) + (quaternionSign g (l + 2) : ℤ) : ℤ) =
          if g = 1 then 2 else if g = a then -2 else 0 := by decide
    have h5 : ∀ g, ((quaternionSign g (l + 1) : ℤ) : ℂ) + (quaternionSign g (l + 2) : ℤ) =
        if g = 1 then 2 else if g = a then -2 else 0 := fun g => by
      exact_mod_cast congrArg (Int.cast (R := ℂ)) (h4 l a hal ha g)
    simp only [U, ← Finset.sum_add_distrib, ← add_mul, h5]
    rw [Fintype.sum_eq_add 1 a ha.symm fun g hg => by simp [hg.1, hg.2], hua p hp]
    simp [ha]
    ring
  have h4 := fun m => hv.1.ne_zero m fun _ h => absurd h hp.2
  have h5 := h₁ p hp v hv
  have h6 := h₂ p hp v hv
  have h7 := h4 (l + 1)
  have h8 := h4 (l + 2)
  rw [← eq_div_iff h8] at h5
  rw [← eq_div_iff h7] at h6
  rw [h5, h6] at h3
  linear_combination -h3 / 4

/-- **Such functions tend to zero** at the points over the third branch point. -/
theorem tendsto_zero_of_smul_eq_neg {p₀ : curveRoots.Cover}
    (hp₀ : ∀ v, IsCoverLift p₀ v → v l.castSucc = 0) :
    Tendsto u (𝓝[{p | curveRoots.proj p ∈ ordinary 2}] p₀) (𝓝 0) := by
  obtain ⟨c₁, c₂, hc₁⟩ := exists_eq_of_smul_eq_neg hal ha hu hua hb
  obtain ⟨v, hv, hvl⟩ := exists_isCoverLift p₀
  have h0 := hp₀ _ hvl.self_of_nhds
  have h1 : ∀ m, ContinuousAt (fun p : curveRoots.Cover => v (curveRoots.proj p) m) p₀ := fun m =>
    (continuousAt_pi.1 hv.continuousAt m).comp RootData.continuous_proj.continuousAt
  have h2 : ∀ m : Fin 3, m ≠ l → v (curveRoots.proj p₀) m.castSucc ≠ 0 := fun m hm h2 => by
    obtain ⟨s, t, hst, hv1, -⟩ := hvl.self_of_nhds.1
    exact curveFactor_ne_zero hst (fun h => hm (Fin.castSucc_injective 3 h))
      ((hv1 _).symm.trans (by rw [h2, zero_pow two_ne_zero]))
      ((hv1 _).symm.trans (by rw [h0, zero_pow two_ne_zero]))
  have h3 : ContinuousAt (fun p : curveRoots.Cover => v (curveRoots.proj p) l.castSucc *
      (c₁ / v (curveRoots.proj p) (l + 1).castSucc +
        c₂ / v (curveRoots.proj p) (l + 2).castSucc)) p₀ :=
    (h1 l.castSucc).mul ((continuousAt_const.div (h1 _) (h2 _ (ne_add l).1.symm)).add
      (continuousAt_const.div (h1 _) (h2 _ (ne_add l).2.1.symm)))
  rw [ContinuousAt] at h3
  simp only [h0, zero_mul] at h3
  refine (h3.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hvl, self_mem_nhdsWithin] with p hp hp'
  exact (hc₁ p hp' _ hp).symm

end FurtherProofs.PropertyP
