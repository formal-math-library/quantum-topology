/-
The saddle of the good domain of a slide.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Germ
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SiteCoordinates
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SiteModel

/-!
# The saddle of the good domain of a slide

The critical point of the height on the axis is non-degenerate with two positive directions and
its value is negative.

## Main results

* `HandleCalculus.Site.saddle_siteHeight`.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace HandleCalculus.Site

open Cerf

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {g : ℝ → ℝ} {δ b L : ℝ}

/-- At the saddle the height is negative and its second derivative is diagonal with two positive
entries and none zero. -/
theorem saddle_siteHeight (hP : IsSiteParam δ b L) (hg : IsSiteGraph g) {y : E3} (h0 : y 0 = 0)
    (h1 : y 1 = 0) (heq : 3 * y 2 ^ 2 - 2 * g 0 * y 2 - 1 = 0) (hy : 1 < |y 2|)
    (hy' : |y 2| ≤ 7 / 2) (hσ : 1 ≤ 64 * (y 2 - g 0) ^ 2) (hq : 1 ≤ 64 * (|y 2| - 1) ^ 2) :
    siteHeight g δ b L (siteCoords y) < 0 ∧ ∃ d : Fin 3 → ℝ, (∀ l, d l ≠ 0) ∧
      (∀ u v, fderiv ℝ (fderiv ℝ fun p : E3 => siteHeight g δ b L (siteCoords p)) y u v =
        ∑ l, d l * u l * v l) ∧ ∃ i j, i ≠ j ∧ 0 < d i ∧ 0 < d j := by
  set F : E3 → ℝ := fun p =>
    64 * p 0 ^ 2 - L + 8 * ((p 2 - g 0) * (p 1 ^ 2 + p 2 ^ 2 - 1)) ^ 2
  have hsc : siteCoords y = (⟨0, y 2⟩, 0) := by rw [siteCoords_apply, h0, h1]
  have hr : √((siteCoords y).1.re ^ 2 + (siteCoords y).1.im ^ 2) = |y 2| := by
    simp [hsc, sqrt_sq_eq_abs]
  have hev : (fun p : E3 => siteHeight g δ b L (siteCoords p)) =ᶠ[𝓝 y] F := by
    have hb := hP.radius.2
    have e1 := (siteCoords.continuous.tendsto y).eventually (eventually_siteBase_middle hP
      (z := siteCoords y) (by simp [hsc]) (by simpa [hsc] using hy') (by simp [hsc])
      (by rw [hr]; exact hy))
    have c1 : Continuous fun p : E3 => |p 1| := by fun_prop
    have c2 : Continuous fun p : E3 => 64 * (p 2 - g 0) ^ 2 := by fun_prop
    have c3 : Continuous fun p : E3 => 64 * (√(p 1 ^ 2 + p 2 ^ 2) - 1) ^ 2 := by fun_prop
    have hcq : (1 + b) / 2 < 64 * (√(y 1 ^ 2 + y 2 ^ 2) - 1) ^ 2 := by
      rw [h1]; simp [sqrt_sq_eq_abs]; linarith
    have hc1 : |y 1| < 2 := by simp [h1]
    have hc2 : (1 + b) / 2 < 64 * (y 2 - g 0) ^ 2 := by linarith
    filter_upwards [e1, c1.continuousAt.eventually (eventually_lt_nhds hc1),
      c2.continuousAt.eventually (eventually_gt_nhds hc2),
      c3.continuousAt.eventually (eventually_gt_nhds hcq)] with p ⟨e, ht⟩ a c d
    have hpg : g (p 1) = g 0 := hg.inner _ a.le
    have e' : shape g b (p 1) (p 2) = 8 * ((p 2 - g 0) * (p 1 ^ 2 + p 2 ^ 2 - 1)) ^ 2 := by
      rw [shape, bump_eq_zero hb (by rw [hpg]; exact c.le), bump_eq_zero hb d.le,
        farWeight_eq_zero (by linarith), crossCore, hpg]
      ring
    show siteHeight g δ b L (siteCoords p) = _
    have hlow : 64 * (siteCoords p).2 ^ 2 - L ≤ 100 - L := by
      nlinarith [sq_abs (siteCoords p).2, abs_nonneg (siteCoords p).2]
    rw [siteHeight, e, blend_of_low hP hlow]
    simp only [siteCoords_apply, e', F]
  have hσ0 : y 2 - g 0 ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  have hy2 : 1 < y 2 ^ 2 := by nlinarith [sq_abs (y 2)]
  set σ := y 2 - g 0
  set d : Fin 3 → ℝ :=
    ![128, 32 * σ ^ 2 * (y 2 ^ 2 - 1), 16 * (σ * (y 2 ^ 2 - 1)) * (6 * y 2 - 2 * g 0)]
  refine ⟨?_, d, fun l => ?_, fun u v => ?_, 0, 1, by decide, by norm_num [d], ?_⟩
  · rw [hev.eq_of_nhds]
    have hA := shape_mem hg hP.radius.2 (x := 0) (y := y 2) (by norm_num) (by linarith)
    have h8 : 8 * ((y 2 - g 0) * (y 1 ^ 2 + y 2 ^ 2 - 1)) ^ 2 ≤ 250000 := by
      have hy2' : y 2 ^ 2 ≤ 49 / 4 := by nlinarith [sq_abs (y 2)]
      have hgm := hg.mem 0
      have hs : (y 2 - g 0) ^ 2 ≤ 49 := by
        have := abs_le.1 hy'
        exact (sq_le_sq' (b := 7) (by linarith [hgm.2]) (by linarith [hgm.1])).trans (by norm_num)
      rw [h1, mul_pow]
      have : ((0 : ℝ) ^ 2 + y 2 ^ 2 - 1) ^ 2 ≤ 144 := by nlinarith
      nlinarith [sq_nonneg (y 2 - g 0)]
    simp only [F, h0]
    have hLA := (hP.deep 20000000 (by norm_num) le_rfl).2.1
    norm_num
    linarith
  · have h2 : y 2 ^ 2 - 1 ≠ 0 := by linarith
    have h3 : 6 * y 2 - 2 * g 0 ≠ 0 := fun h => by
      have : g 0 = 3 * y 2 := by linarith
      rw [this] at heq
      nlinarith
    fin_cases l <;> simp [d, hσ0, h2, h3]
  · rw [hev.fderiv.fderiv_eq]
    set G : Fin 3 → E3 → ℝ := fun l p => ![128 * p 0,
      32 * (p 2 - g 0) ^ 2 * (p 1 ^ 2 + p 2 ^ 2 - 1) * p 1,
      16 * ((p 2 - g 0) * (p 1 ^ 2 + p 2 ^ 2 - 1)) *
        (p 1 ^ 2 + p 2 ^ 2 - 1 + 2 * p 2 * (p 2 - g 0))] l
    have hp : ∀ (k : Fin 3) (p : E3),
        HasFDerivAt (fun p : E3 => p k) (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) p :=
      fun k p => (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt
    have hm : ∀ p : E3, HasFDerivAt (fun p : E3 => p 1 ^ 2 + p 2 ^ 2 - 1)
        ((2 * p 1) • (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ) +
          (2 * p 2) • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ)) p := fun p =>
      ((((hp 1 p).pow 2).add ((hp 2 p).pow 2)).sub_const 1).congr_fderiv (by simp)
    have hF : ∀ᶠ p in 𝓝 y, HasFDerivAt F
        (∑ l, G l p • (EuclideanSpace.proj l : E3 →L[ℝ] ℝ)) p := Eventually.of_forall fun p =>
      ((((hp 0 p).pow 2).const_mul 64).sub_const L |>.add
        (((((hp 2 p).sub_const (g 0)).mul (hm p)).pow 2).const_mul 8)).congr_fderiv (by
          simp [G, Fin.sum_univ_three]
          module)
    rw [fderiv_fderiv_eq_of_coordinates (G := G)
      (G' := fun l => d l • (EuclideanSpace.proj l : E3 →L[ℝ] ℝ)) hF fun l => ?_]
    · simp
    · have hk : y 1 ^ 2 + y 2 ^ 2 - 1 + 2 * y 2 * (y 2 - g 0) = 0 := by
        rw [h1]; linear_combination heq
      fin_cases l
      · exact ((hp 0 y).const_mul 128).congr_fderiv (by simp [d])
      · exact ((((((hp 2 y).sub_const (g 0)).pow 2).const_mul 32).mul (hm y)).mul (hp 1 y)
          ).congr_fderiv (by simp [d, σ, h1])
      · exact ((((((hp 2 y).sub_const (g 0)).mul (hm y)).const_mul 16).mul
          ((hm y).add (((hp 2 y).const_mul 2).mul ((hp 2 y).sub_const (g 0)))))).congr_fderiv (by
            simp only [Pi.add_apply, Pi.mul_apply, hk]
            simp [d, σ, h1]
            module)
  · have h2 : 0 < y 2 ^ 2 - 1 := by linarith
    have : 0 < σ ^ 2 := by positivity
    simp [d]
    positivity

end HandleCalculus.Site

end
