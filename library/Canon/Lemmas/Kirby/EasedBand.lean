import Canon.Lemmas.Kirby.CircleBandSum

/-!
# A band between two circles that is not immersed along its edges

The strip between the two coplanar unit circles is reparametrized across by `s ↦ 3 s² - 2 s³`,
which maps the unit interval increasingly onto itself and has derivative zero at both ends.  The
result is smooth, injective on the unit square, immersed inside it and meets the circles exactly
in its two opposite edges, but it is not immersed along these edges.
-/

open scoped Manifold ContDiff
open Real

noncomputable section

namespace Kirby.CircleBand

/-- The smooth step `s ↦ 3 s² - 2 s³`. -/
def easeStep (s : ℝ) : ℝ := 3 * s ^ 2 - 2 * s ^ 3

theorem hasDerivAt_easeStep (s : ℝ) : HasDerivAt easeStep (6 * s * (1 - s)) s := by
  have h := ((hasDerivAt_pow 2 s).const_mul 3).fun_sub ((hasDerivAt_pow 3 s).const_mul 2)
  rw [show easeStep = fun x => 3 * x ^ 2 - 2 * x ^ 3 from rfl]
  have e : 6 * s * (1 - s) = 3 * ((2 : ℕ) * s ^ (2 - 1)) - 2 * ((3 : ℕ) * s ^ (3 - 1)) := by
    norm_num
    ring
  rw [e]
  exact h

theorem easeStep_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : easeStep s ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rw [show easeStep s = s ^ 2 * (3 - 2 * s) by rw [easeStep]; ring]
    exact mul_nonneg (sq_nonneg s) (by linarith)
  · have h : 0 ≤ (1 - s) ^ 2 * (1 + 2 * s) := mul_nonneg (sq_nonneg _) (by linarith)
    rw [easeStep]
    linarith [show (1 - s) ^ 2 * (1 + 2 * s) = 1 - (3 * s ^ 2 - 2 * s ^ 3) by ring]

theorem easeStep_injOn : Set.InjOn easeStep (Set.Icc 0 1) := fun s hs t ht h => by
  by_contra hne
  have h' : (s - t) * (3 * (s + t) - 2 * (s ^ 2 + s * t + t ^ 2)) = 0 := by
    simp only [easeStep] at h
    linear_combination h
  have h'' := (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hne)
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hne), mul_nonneg hs.1 (sub_nonneg.2 hs.2),
    mul_nonneg ht.1 (sub_nonneg.2 ht.2), mul_nonneg (add_nonneg hs.1 ht.1)
      (show (0 : ℝ) ≤ 2 - s - t by linarith [hs.2, ht.2])]

/-- The strip of half-width `π/3` between the two circles, run across by `easeStep`. -/
def easedBand (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := band (π / 3) (easeStep p.1, p.2)

theorem contMDiff_easedBand :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ easedBand :=
  contMDiff_iff_contDiff.2 ((contDiff_band _).comp (by unfold easeStep; fun_prop))

theorem mem_unitSquare_easeStep {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    (easeStep p.1, p.2) ∈ Set.Icc (0 : ℝ × ℝ) 1 :=
  ⟨⟨(easeStep_mem hp.1.1 hp.2.1).1, hp.1.2⟩, (easeStep_mem hp.1.1 hp.2.1).2, hp.2.2⟩

theorem injOn_easedBand : Set.InjOn easedBand (Set.Icc 0 1) := fun _ hp _ hq h =>
  have h' := injOn_band (a := π / 3) (by positivity) (by linarith [Real.pi_pos])
    (mem_unitSquare_easeStep hp) (mem_unitSquare_easeStep hq) h
  Prod.ext (easeStep_injOn ⟨hp.1.1, hp.2.1⟩ ⟨hq.1.1, hq.2.1⟩ (Prod.mk.inj h').1)
    (Prod.mk.inj h').2

theorem fderiv_easedBand (p : ℝ × ℝ) :
    fderiv ℝ easedBand p = (fderiv ℝ (band (π / 3)) (easeStep p.1, p.2)).comp
      (((6 * p.1 * (1 - p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  have hb := (((contDiff_band (π / 3)).differentiable (by simp)) (easeStep p.1, p.2)).hasFDerivAt
  have hs := (hasDerivAt_easeStep p.1).comp_hasFDerivAt (h₂ := easeStep) p
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  exact (hb.comp p (hs.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))).fderiv

/-- Inside the square the differential is injective. -/
theorem mfderiv_easedBand_injective {p : ℝ × ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) easedBand p) := by
  have hp' : p ∈ Set.Icc (0 : ℝ × ℝ) 1 := ⟨⟨hp.1.1.le, hp.2.1.le⟩, hp.1.2.le, hp.2.2.le⟩
  have hi := fderiv_band_injective (a := π / 3) (by positivity) (by linarith [Real.pi_pos])
    (mem_unitSquare_easeStep hp')
  rw [mfderiv_eq_fderiv, fderiv_easedBand]
  intro x y hxy
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hi hxy)
  have h1' : (6 * p.1 * (1 - p.1)) * x.1 = (6 * p.1 * (1 - p.1)) * y.1 := h1
  have hne : 6 * p.1 * (1 - p.1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hp.1.1.ne') (sub_ne_zero.2 hp.1.2.ne')
  exact Prod.ext (mul_left_cancel₀ hne h1') h2

/-- On the edge `s = 0` the differential is not injective. -/
theorem not_injective_mfderiv_easedBand :
    ¬ Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) easedBand (0, 0)) := by
  rw [mfderiv_eq_fderiv, fderiv_easedBand]
  intro h
  have e : (((6 * ((0, 0) : ℝ × ℝ).1 * (1 - ((0, 0) : ℝ × ℝ).1)) •
      ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) ((1, 0) : ℝ × ℝ) =
      (((6 * ((0, 0) : ℝ × ℝ).1 * (1 - ((0, 0) : ℝ × ℝ).1)) •
      ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) ((0, 0) : ℝ × ℝ) := by
    simp
  have h1 := @h ((1, 0) : ℝ × ℝ) ((0, 0) : ℝ × ℝ)
    (congrArg (fderiv ℝ (band (π / 3)) (easeStep ((0, 0) : ℝ × ℝ).1, ((0, 0) : ℝ × ℝ).2)) e)
  exact one_ne_zero (congrArg Prod.fst h1)

theorem easedBand_mem_range_xyCircle_zero_iff {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    easedBand p ∈ Set.range (Knot.xyCircle 0) ↔ p.1 = 0 := by
  rw [easedBand, band_mem_range_xyCircle_zero_iff (by positivity) (by linarith [Real.pi_pos])
    (mem_unitSquare_easeStep hp)]
  exact ⟨fun h => easeStep_injOn ⟨hp.1.1, hp.2.1⟩ ⟨le_rfl, zero_le_one⟩
    (h.trans (by norm_num [easeStep])), fun h => by simp [h, easeStep]⟩

theorem easedBand_mem_range_xyCircle_three_iff {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    easedBand p ∈ Set.range (Knot.xyCircle 3) ↔ p.1 = 1 := by
  rw [easedBand, band_mem_range_xyCircle_three_iff (by positivity) (by linarith [Real.pi_pos])
    (mem_unitSquare_easeStep hp)]
  exact ⟨fun h => easeStep_injOn ⟨hp.1.1, hp.2.1⟩ ⟨zero_le_one, le_rfl⟩
    (h.trans (by norm_num [easeStep])), fun h => by norm_num [h, easeStep]⟩

end Kirby.CircleBand
