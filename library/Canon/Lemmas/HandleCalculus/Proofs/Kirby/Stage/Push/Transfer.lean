/-
The lines of the push seen through the surgery map.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Rows
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Transfer
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Through the surgery map

The surgery map keeps the side of the line at `-1/32` on which the right part lies, and the segment
between the left centres of two neighbouring rows; what crosses the line of the left column at a
nonzero speed still does.

## Main results

* `HandleCalculus.Calculus.IsColumnLevel.lt_re_planePush`
* `HandleCalculus.Calculus.IsColumnLevel.mem_linkWall_planePoint_iff`
* `HandleCalculus.Calculus.IsColumnLevel.deriv_re_planePush_ne_zero`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}

/-- The factor by which the push changes the distance from the line of the left column. -/
def columnFactor (k : ℕ) (α : ℝ → ℝ) (w : ℂ) : ℝ :=
  1 + ∑ l : Fin k, (√(α (‖w - rowCentre k l‖ ^ 2) / ‖w - rowCentre k l‖ ^ 2) - 1)

namespace IsColumnLevel

variable (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)

include h

/-- Right of the line at `-1/32` the push stays there. -/
theorem lt_re_planePush {w : ℂ} (hw : w ∈ planeDomain k) (hre : -(1 / 32) < w.re) :
    -(1 / 32) < (planePush k α w).re := by
  rcases h.planePush_cases hw with ⟨e, -⟩ | ⟨i, a, -, -, hi, hi'⟩
  · rwa [e]
  obtain ⟨x, l', hx, hc⟩ := pairCentre_eq i
  have h1 := (Complex.abs_re_le_norm (w - pairCentre k i)).trans hi.le
  have h2 := (Complex.abs_re_le_norm (planePush k α w - pairCentre k i)).trans hi'
  have hr := (holeRadius_mem k).2
  rw [Complex.sub_re, hc] at h1 h2
  simp only at h1 h2
  rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · linarith [(abs_le.1 h1).2]
  · linarith [(abs_le.1 h2).1]

/-- The push keeps the segments between the left centres of neighbouring rows. -/
theorem planePush_mem_segment_iff {w : ℂ} (hw : w ∈ planeDomain k) {i i' : Fin k}
    (hii : (i' : ℕ) = i + 1) :
    ((planePush k α w).re = -(1 / 8) ∧
        (planePush k α w).im ∈ Icc (rowHeight k i) (rowHeight k i')) ↔
      w.re = -(1 / 8) ∧ w.im ∈ Icc (rowHeight k i) (rowHeight k i') := by
  rcases h.planePush_cases hw with ⟨e, -⟩ | ⟨i₀, a, ha, e, hi, hi'⟩
  · rw [e]
  obtain ⟨x, l, hx, hc⟩ := pairCentre_eq i₀
  have h1 := (Complex.abs_re_le_norm (w - pairCentre k i₀)).trans hi.le
  have h2 := (Complex.abs_re_le_norm (planePush k α w - pairCentre k i₀)).trans hi'
  have h3 := (Complex.abs_im_le_norm (w - pairCentre k i₀)).trans hi.le
  have h4 := (Complex.abs_im_le_norm (planePush k α w - pairCentre k i₀)).trans hi'
  have hr : holeRadius k = rowGap k / 8 := rfl
  have hgap := rowGap_mem k
  simp only [Complex.sub_re, Complex.sub_im, hc] at h1 h2 h3 h4
  have hre : (planePush k α w).re - x = a * (w.re - x) := by simp [e, hc]
  have him : (planePush k α w).im - rowHeight k l = a * (w.im - rowHeight k l) := by
    simp [e, hc]
  rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · have hstep : rowHeight k i' = rowHeight k i + rowGap k := by
      simp only [rowHeight, hii]
      push_cast
      ring
    have hside : ∀ l' : Fin k,
        (rowHeight k l' ≤ (planePush k α w).im ↔ rowHeight k l' ≤ w.im) ∧
          ((planePush k α w).im ≤ rowHeight k l' ↔ w.im ≤ rowHeight k l') := fun l' => by
      rcases eq_or_ne l' l with rfl | hne
      · exact ⟨by rw [← sub_nonneg, him, mul_nonneg_iff_of_pos_left ha, sub_nonneg],
          ⟨fun h' => by nlinarith, fun h' => by nlinarith⟩⟩
      · have h5 := rowGap_le_abs_sub hne
        have h6 := abs_le.1 h3
        have h7 := abs_le.1 h4
        rcases le_or_gt (rowHeight k l') (rowHeight k l) with h8 | h8
        · rw [abs_of_nonpos (by linarith)] at h5
          constructor <;> constructor <;> intro h' <;> linarith
        · rw [abs_of_pos (by linarith)] at h5
          constructor <;> constructor <;> intro h' <;> linarith
    refine and_congr ⟨fun h' => ?_, fun h' => ?_⟩ (and_congr (hside i).1 (hside i').2)
    · rw [h', sub_self] at hre
      linarith [(mul_eq_zero.1 hre.symm).resolve_left ha.ne']
    · rw [h', sub_self, mul_zero] at hre
      linarith
  · constructor <;> rintro ⟨h', -⟩ <;> exfalso
    · linarith [(abs_le.1 h2).1, (holeRadius_mem k).2]
    · linarith [(abs_le.1 h1).1, (holeRadius_mem k).2]

/-- The link walls in coordinates. -/
theorem mem_linkWall_planePoint_iff {p : ℝ × ℂ} (hp : p.2 ∈ planeDomain k) {i i' : Fin k}
    (hii : (i' : ℕ) = i + 1) :
    ψ (planePoint A p) ∈ linkWall k j i i' ↔
      p.2.re = -(1 / 8) ∧ p.2.im ∈ Icc (rowHeight k i) (rowHeight k i') := by
  show _ ∧ _ ↔ _
  rw [h.secondCoord_planePoint hp]
  exact h.planePush_mem_segment_iff hp hii

omit h in
/-- Left of the axis the distance from the line of the left column changes by the factor. -/
theorem re_planePush_add (hα : ∀ x, holeRadius k ^ 2 ≤ x → α x = x) {w : ℂ} (hw : w.re < 0) :
    (planePush k α w).re + 1 / 8 = (w.re + 1 / 8) * columnFactor k α w := by
  have hr := (holeRadius_mem k).1
  have hν : ∀ l, holeRadius k ^ 2 ≤ ‖w - ⟨1 / 8, rowHeight k l⟩‖ ^ 2 := fun l =>
    pow_le_pow_left₀ hr.le (holeRadius_le_of_left hw l) 2
  simp only [planePush, holePush, pairCentre, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [Finset.sum_eq_zero (f := fun l : Fin k =>
      (√(α (‖w - ⟨1 / 8, rowHeight k l⟩‖ ^ 2) / ‖w - ⟨1 / 8, rowHeight k l⟩‖ ^ 2) - 1) •
        (w - ⟨1 / 8, rowHeight k l⟩)) fun l _ => by
    rw [hα _ (hν l), div_self ((pow_pos hr 2).trans_le (hν l)).ne', Real.sqrt_one, sub_self,
      zero_smul], add_zero, columnFactor, Complex.add_re, Complex.re_sum, mul_add, mul_one,
    Finset.mul_sum, add_right_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.smul_re, Complex.sub_re, show (rowCentre k l).re = -(1 / 8) from rfl, smul_eq_mul]
  ring

/-- What crosses the line of the left column at a nonzero speed still does after the push. -/
theorem deriv_re_planePush_ne_zero {g : ℝ → ℂ} {t : ℝ} (hg : DifferentiableAt ℝ g t)
    (hgt : g t ∈ planeDomain k) (hre : (g t).re = -(1 / 8))
    (hd : deriv (fun s => (g s).re) t ≠ 0) :
    deriv (fun s => (planePush k α (g s)).re) t ≠ 0 := by
  set M := columnFactor k α with hMdef
  have hr := (holeRadius_mem k).1
  have hpos : ∀ l, 0 < ‖g t - rowCentre k l‖ ^ 2 := fun l => by
    have := hgt.2 (Fin.castAdd k l)
    rw [pairCentre, Fin.append_left] at this
    exact sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 this))
  have hq : ∀ l, 0 < α (‖g t - rowCentre k l‖ ^ 2) / ‖g t - rowCentre k l‖ ^ 2 := fun l =>
    div_pos ((by positivity : (0 : ℝ) < holeRadius k ^ 2 / 4).trans
      (h.radial.map_zero ▸ h.radial.strictMono (hpos l))) (hpos l)
  have hone : ∀ l, holeRadius k ^ 2 ≤ ‖g t - rowCentre k l‖ ^ 2 →
      √(α (‖g t - rowCentre k l‖ ^ 2) / ‖g t - rowCentre k l‖ ^ 2) - 1 = 0 := fun l hl => by
    rw [h.radial.eq_self _ hl, div_self (hpos l).ne', Real.sqrt_one, sub_self]
  have hM : M (g t) ≠ 0 := by
    by_cases hnear : ∃ l, ‖g t - rowCentre k l‖ ^ 2 ≤ holeRadius k ^ 2
    · obtain ⟨l, hl⟩ := hnear
      rw [hMdef, columnFactor, Finset.sum_eq_single l (fun l' _ hne => hone l' ?_) (by simp),
        add_sub_cancel]
      · exact (Real.sqrt_pos.2 (hq l)).ne'
      · have := h.holes.lt_of_le (i := Fin.castAdd k l) (j := Fin.castAdd k l') (w := g t)
          (by rwa [pairCentre, Fin.append_left]) fun e => hne (Fin.castAdd_injective _ _ e)
        rw [pairCentre, Fin.append_left] at this
        exact this.le
    · simp only [not_exists, not_le] at hnear
      rw [hMdef, columnFactor, Finset.sum_eq_zero fun l _ => hone l (hnear l).le, add_zero]
      exact one_ne_zero
  have hMc : ContinuousAt (fun s => M (g s)) t := by
    refine continuousAt_const.add (tendsto_finsetSum _ fun l _ => ?_)
    have hc : ContinuousAt (fun s => ‖g s - rowCentre k l‖ ^ 2) t :=
      ((hg.continuousAt.sub continuousAt_const).norm).pow 2
    exact (((h.radial.contDiff.continuous.continuousAt.comp hc).div hc (hpos l).ne').sqrt).sub
      continuousAt_const
  set φ : ℝ → ℝ := fun s => (g s).re + 1 / 8 with hφ
  have hφd : HasDerivAt φ (deriv (fun s => (g s).re) t) t :=
    (Complex.reCLM.differentiableAt.comp t hg).hasDerivAt.add_const _
  have hev : (fun s => (planePush k α (g s)).re + 1 / 8) =ᶠ[𝓝 t] fun s => φ s * M (g s) := by
    filter_upwards [(Complex.continuous_re.continuousAt.comp hg.continuousAt).eventually_lt_const
      (show (g t).re < 0 by rw [hre]; norm_num)] with s hs
    exact re_planePush_add h.radial.eq_self hs
  have hprod : HasDerivAt (fun s => φ s * M (g s)) (deriv (fun s => (g s).re) t * M (g t)) t := by
    rw [hasDerivAt_iff_tendsto_slope] at hφd ⊢
    refine (hφd.mul (hMc.tendsto.mono_left nhdsWithin_le_nhds)).congr fun s => ?_
    have h0 : φ t = 0 := by simp [hφ, hre]
    simp only [slope, vsub_eq_sub, smul_eq_mul, h0, zero_mul, sub_zero]
    ring
  rw [← deriv_add_const (c := (1 / 8 : ℝ)), (hprod.congr_of_eventuallyEq hev).deriv]
  exact mul_ne_zero hd hM

end IsColumnLevel

end HandleCalculus.Calculus

end
