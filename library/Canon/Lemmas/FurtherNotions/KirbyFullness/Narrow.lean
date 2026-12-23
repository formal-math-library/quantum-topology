/-
Moving a compact set of a slab into a box.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.RadialPush
import Canon.Lemmas.PlaneIsotopy.AxisScaling
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Basic

/-!
# Moving a compact set of a slab into a box

A compact subset of a slab is moved into the box `0 < x < r`, `|y| < 1` by an isotopy which keeps
the heights and rests near the row of the standard feet.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_narrowing`: the isotopy.
-/

open Set Function Metric Topology Filter Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- An increasing change of a coordinate which carries the values from `r` on above `a` and fixes
the values from `x` on. -/
theorem exists_raising (r : ℝ) {a x : ℝ} (ha : a < x) : ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧
    (∀ y, 0 < deriv μ y) ∧ (∀ y, x ≤ y → μ y = y) ∧ ∀ y, r ≤ y → a ≤ μ y := by
  rcases le_or_gt a r with h | h
  · exact ⟨id, contDiff_id, fun y => by simp, fun _ _ => rfl, fun y hy => h.trans hy⟩
  have hL : 0 < x - r + 1 := by linarith
  obtain ⟨μ, hμ, hμd, -, hμx, hμa⟩ := exists_pushProfile (x₀ := 0) (x₁ := 1 / (x - r + 1))
    (a := (a - r + 1) / (x - r + 1)) (x₂ := 1) (by positivity)
    (div_lt_div_of_pos_right (by linarith) hL) ((div_lt_one hL).2 (by linarith)) le_rfl le_rfl
  refine ⟨fun y => (x - r + 1) * μ ((y - r + 1) / (x - r + 1)) + (r - 1), ?_, fun y => ?_,
    fun y hy => ?_, fun y hy => ?_⟩
  · exact (contDiff_const.mul (hμ.comp
      (((contDiff_id.sub contDiff_const).add contDiff_const).div_const _))).add contDiff_const
  · have h1 : HasDerivAt (fun y : ℝ => (y - r + 1) / (x - r + 1)) (1 / (x - r + 1)) y :=
      (((hasDerivAt_id y).sub_const r).add_const 1).div_const _
    have h2 := ((hμ.differentiable (by simp) ((y - r + 1) / (x - r + 1))).hasDerivAt.comp y
      h1).const_mul (x - r + 1)
    have h3 := (h2.add_const (r - 1)).deriv
    simp only [comp_def] at h3
    rw [h3]
    have := hμd ((y - r + 1) / (x - r + 1))
    positivity
  · show (x - r + 1) * μ ((y - r + 1) / (x - r + 1)) + (r - 1) = y
    rw [hμx _ ((one_le_div hL).2 (by linarith)), mul_div_cancel₀ _ hL.ne']
    ring
  · have h1 := hμa _ (div_le_div_of_nonneg_right (by linarith : 1 ≤ y - r + 1) hL.le)
    rw [div_le_iff₀ hL] at h1
    linarith

/-- An increasing change of a coordinate which carries the values up to `r` to values less than `1`
and fixes the values up to `9 / 20`. -/
theorem exists_squeezing (r : ℝ) : ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ y, 0 < deriv μ y) ∧
    (∀ y, |y| ≤ 9 / 20 → μ y = y) ∧ ∀ y, |y| ≤ r → |μ y| < 1 := by
  obtain ⟨μ, hμ, hμd, hμx, hμa⟩ := exists_raising (-r) (a := -9 / 10) (x := -9 / 20) (by norm_num)
  have hm : StrictMono μ := strictMono_of_deriv_pos hμd
  have hν : ContDiff ℝ ∞ fun y => -μ (-y) := (hμ.comp contDiff_neg).neg
  refine ⟨fun y => μ (-μ (-y)), hμ.comp hν, fun y => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have h1 := (hμ.differentiable (by simp) (-y)).hasDerivAt.comp y (hasDerivAt_neg y)
    have h2 : deriv (fun y => μ (-μ (-y))) y = _ :=
      ((hμ.differentiable (by simp) (-μ (-y))).hasDerivAt.comp y h1.neg).deriv
    rw [h2]
    have := mul_pos (hμd (-μ (-y))) (hμd (-y))
    linarith
  · rw [abs_le] at hy
    show μ (-μ (-y)) = y
    rw [hμx (-y) (by linarith), neg_neg, hμx y (by linarith)]
  · rw [abs_le] at hy
    have h1 := hμa (-y) (by linarith)
    have h2 : -r ≤ -μ (-y) := by
      rcases le_total (-y) (-9 / 20) with h | h
      · have := hm.monotone h
        rw [hμx (-9 / 20) le_rfl] at this
        linarith
      · rw [hμx (-y) h]
        linarith
    have h3 := hμa (-μ (-y)) h2
    have h4 := hm.monotone (show -μ (-y) ≤ 9 / 10 by linarith)
    rw [hμx (9 / 10) (by norm_num)] at h4
    rw [abs_lt]
    constructor <;> linarith

/-- A map which changes two coordinates separately has bijective differentials. -/
theorem bijective_fderiv_of_coordinates {f g : ℝ → ℝ} {p : Space} {a b : ℝ}
    (hf : HasDerivAt f a (p 0)) (hg : HasDerivAt g b (p 1)) (ha : a ≠ 0) (hb : b ≠ 0) :
    Bijective (fderiv ℝ (fun q : Space => !₂[f (q 0), g (q 1), q 2]) p) := by
  have hi : ∀ i, HasFDerivAt (fun q : Space => q i) (EuclideanSpace.proj (𝕜 := ℝ) i) p := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hF : HasFDerivAt (fun q : Space => !₂[f (q 0), g (q 1), q 2])
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
        ![a • EuclideanSpace.proj (𝕜 := ℝ) 0, b • EuclideanSpace.proj (𝕜 := ℝ) 1,
          EuclideanSpace.proj (𝕜 := ℝ) 2])) p := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p
      (hasFDerivAt_pi.2 fun i => ?_)
    fin_cases i
    exacts [hf.comp_hasFDerivAt p (hi 0), hg.comp_hasFDerivAt p (hi 1), hi 2]
  rw [hF.fderiv]
  have hinj : Injective ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![a • EuclideanSpace.proj (𝕜 := ℝ) 0,
        b • EuclideanSpace.proj (𝕜 := ℝ) 1, EuclideanSpace.proj (𝕜 := ℝ) 2]) :
          Space →L[ℝ] Space) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h : ∀ i, _ = (0 : Space) i := fun i => congrArg (fun w : Space => w i) hv
    ext i
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp at h0 h1 h2
    fin_cases i
    exacts [h0.resolve_left ha, h1.resolve_left hb, h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := ((EuclideanSpace.equiv (Fin 3)
    ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
      ![a • EuclideanSpace.proj (𝕜 := ℝ) 0, b • EuclideanSpace.proj (𝕜 := ℝ) 1,
        EuclideanSpace.proj (𝕜 := ℝ) 2]) : Space →L[ℝ] Space).toLinearMap)).1 hinj⟩

/-- **A compact subset of a slab is moved into a box** by an isotopy which keeps its heights and
rests near the row of the standard feet. -/
theorem exists_narrowing {K : Set Space} (hK : IsCompact K) {h : ℝ}
    (hKh : ∀ p ∈ K, 0 < p 2 ∧ p 2 < h) : ∃ (Θ : ℝ → Space → Space) (r : ℝ),
      IsSupportedFamily {p | 0 < p 2 ∧ p 2 < h} Θ ∧
      (∀ t p, 1 / 10 ≤ p 0 → |p 1| ≤ 9 / 20 → Θ t p = p) ∧
      ∀ p ∈ K, Θ 1 p 2 = p 2 ∧ 0 < Θ 1 p 0 ∧ Θ 1 p 0 < r ∧ |Θ 1 p 1| < 1 := by
  have hc : ∀ i : Fin 3, Continuous fun p : Space => p i := fun i => by fun_prop
  have hs : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : Space => p i := fun i => by fun_prop
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn (hc 0).continuousOn
  obtain ⟨R₁, hR₁⟩ := hK.exists_bound_of_continuousOn (hc 1).continuousOn
  obtain ⟨μ, hμ, hμd, hμx, hμa⟩ := exists_raising (-R₀) (a := 1 / 20) (x := 1 / 10) (by norm_num)
  obtain ⟨ν, hν, hνd, hνx, hνa⟩ := exists_squeezing R₁
  let f : ℝ → Space → Space := fun s p =>
    !₂[p 0 + s * (μ (p 0) - p 0), p 1 + s * (ν (p 1) - p 1), p 2]
  have hf : ContDiff ℝ ∞ (uncurry f) := by
    have h2 : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i =>
      (hs i).comp contDiff_snd
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact (h2 0).add (contDiff_fst.mul ((hμ.comp (h2 0)).sub (h2 0)))
    · exact (h2 1).add (contDiff_fst.mul ((hν.comp (h2 1)).sub (h2 1)))
    · exact h2 2
  have hfix : ∀ s p, 1 / 10 ≤ p 0 → |p 1| ≤ 9 / 20 → f s p = p := fun s p h0 h1 => by
    ext i
    fin_cases i <;> simp [f, hμx (p 0) h0, hνx (p 1) h1]
  have h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x y, x + s * (μ x - x) = y + s * (μ y - y) → x = y :=
    fun s hs' x y hxy => (PlaneIsotopy.strictMono_add_mul_sub hμ hμd hs'.1 hs'.2).injective hxy
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x y, x + s * (ν x - x) = y + s * (ν y - y) → x = y :=
    fun s hs' x y hxy => (PlaneIsotopy.strictMono_add_mul_sub hν hνd hs'.1 hs'.2).injective hxy
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) K := fun s hs' p _ q _ hpq => by
    have e : ∀ i, f s p i = f s q i := fun i => congrArg (fun p : Space => p i) hpq
    ext i
    fin_cases i
    exacts [h0 s hs' _ _ (e 0), h1 s hs' _ _ (e 1), e 2]
  have hback : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, f s y ∈ {p : Space | 1 / 10 ≤ p 0 ∧ |p 1| ≤ 9 / 20} →
      y ∈ {p : Space | 1 / 10 ≤ p 0 ∧ |p 1| ≤ 9 / 20} := by
    rintro s hs' y - ⟨hy0, hy1⟩
    have e0 := (PlaneIsotopy.strictMono_add_mul_sub hμ hμd hs'.1 hs'.2).le_iff_le
      (a := 1 / 10) (b := y 0)
    have e1 := (PlaneIsotopy.strictMono_add_mul_sub hν hνd hs'.1 hs'.2).le_iff_le
      (a := y 1) (b := 9 / 20)
    have e2 := (PlaneIsotopy.strictMono_add_mul_sub hν hνd hs'.1 hs'.2).le_iff_le
      (a := -(9 / 20)) (b := y 1)
    simp only [hμx (1 / 10) le_rfl, hνx (9 / 20) (by norm_num [abs_of_pos]),
      hνx (-(9 / 20)) (by norm_num [abs_of_pos]), sub_self, mul_zero, add_zero] at e0 e1 e2
    rw [abs_le] at hy1
    exact ⟨e0.1 hy0, abs_le.2 ⟨e2.1 hy1.1, e1.1 hy1.2⟩⟩
  obtain ⟨Θ, τ, hΘ, -, -, hΘfix, -, -, hτ, -, hev⟩ := exists_supportedFamily_extending_fixing
    (A₀ := {p : Space | 1 / 10 ≤ p 0 ∧ |p 1| ≤ 9 / 20}) hK isOpen_univ (subset_univ K)
    hf.contDiffOn (fun y _ => by ext i; fin_cases i <;> simp [f])
    ((isOpen_lt continuous_const (hc 2)).inter (isOpen_lt (hc 2) (continuous_const (y := h))))
    isOpen_empty (fun s y hy => absurd hy.1 (notMem_empty y)) hinj
    (fun s hs' y hy => bijective_fderiv_of_coordinates (PlaneIsotopy.hasDerivAt_add_mul_sub hμ s _)
      (PlaneIsotopy.hasDerivAt_add_mul_sub hν s _)
      (PlaneIsotopy.one_add_mul_sub_one_pos hs'.1 hs'.2 (hμd _)).ne'
      (PlaneIsotopy.one_add_mul_sub_one_pos hs'.1 hs'.2 (hνd _)).ne')
    (fun s hs' y hy => Or.inl (hKh y hy))
    ((isClosed_le continuous_const (hc 0)).inter (isClosed_le (hc 1).abs continuous_const))
    (fun s hs' y hy => hfix s y hy.1.1 hy.1.2) hback
  refine ⟨Θ, max R₀ 1 + 1, hΘ, fun t p h0 h1 => hΘfix t p ⟨h0, h1⟩, fun p hp => ?_⟩
  rw [hev.self_of_nhdsSet p hp 1, hτ]
  have e0 := abs_le.1 (hR₀ p hp)
  have e3 := (strictMono_of_deriv_pos hμd).monotone (e0.2.trans (le_max_left R₀ 1))
  rw [hμx _ (le_trans (by norm_num) (le_max_right R₀ 1))] at e3
  have e1 := hμa (p 0) e0.1
  refine ⟨rfl, ?_, ?_, ?_⟩
  · show 0 < p 0 + 1 * (μ (p 0) - p 0)
    linarith
  · show p 0 + 1 * (μ (p 0) - p 0) < _
    linarith
  · show |p 1 + 1 * (ν (p 1) - p 1)| < 1
    rw [one_mul, add_sub_cancel]
    exact hνa _ (hR₁ p hp)

end FurtherNotions.RelativeHandlebody

end
