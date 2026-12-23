/-
A chart of the 3-sphere about a disc that a parallel of the great circle bounds.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Lasagna.SphereSquare.Cut.SphereMap
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelSurface

/-!
# Discs of parallels in the 3-sphere

The parallel `t ↦ (e^{it}, p) / √(1 + p²)` of the great circle, for a real number `p` other than
zero, bounds the disc of the points `(ζ, p) / √(|ζ|² + p²)` with `|ζ| ≤ 1`.

## Main definitions and results

* `FurtherNotions.parallelChart p`: the chart `(ζ, s) ↦ (ζ, p + i s)`, normalised.
* `FurtherNotions.parallelChart_circle`: the parallel is the unit circle.
* `FurtherNotions.parallelChart_eq_tube_iff`: the other parallels in the chart.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric
open Lasagna.LevelSheet (Slice)
open Lasagna.SphereSquare (complexCoords unitPoint coe_unitPoint_eq contMDiffOn_unitPoint)
open Knot.SphereTube (tube tubeMap tubeFun coe_tubeMap)

noncomputable section

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

namespace FurtherNotions

variable {p : ℝ}

/-- The chart about the disc of the parallel at `p`. -/
def parallelChart (p : ℝ) (s : Slice) : S3 := unitPoint (s.1, p + s.2 * Complex.I)

theorem parallelChart_ne_zero (hp : p ≠ 0) (s : Slice) :
    ((s.1, p + s.2 * Complex.I) : ℂ × ℂ) ≠ 0 := fun h => hp (by
  have := congrArg (fun z : ℂ × ℂ => z.2.re) h
  simpa using this)

theorem contMDiff_parallelChart (hp : p ≠ 0) :
    ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ (parallelChart p) := by
  have h : ContDiff ℝ ∞ fun s : Slice => ((s.1, p + s.2 * Complex.I) : ℂ × ℂ) :=
    contDiff_fst.prodMk (contDiff_const.add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
  exact contMDiffOn_univ.1 (contMDiffOn_unitPoint.comp h.contMDiff.contMDiffOn
    fun s _ => parallelChart_ne_zero hp s)

/-- The coordinates of a point of the chart. -/
def parallelCoord (p : ℝ) (x : E4) : Slice := (⟨p * (x 0 / x 2), p * (x 1 / x 2)⟩, p * (x 3 / x 2))

theorem coe_parallelChart (hp : p ≠ 0) (s : Slice) :
    ∃ n : ℝ, 0 < n ∧ (parallelChart p s : E4) = n⁻¹ • !₂[s.1.re, s.1.im, p, s.2] := by
  have h0 : complexCoords.symm (s.1, p + s.2 * Complex.I) ≠ 0 := fun h =>
    parallelChart_ne_zero hp s (complexCoords.symm.map_eq_zero_iff.1 h)
  refine ⟨_, norm_pos_iff.2 h0, ?_⟩
  rw [parallelChart, coe_unitPoint_eq (parallelChart_ne_zero hp s)]
  congr 1
  ext i
  fin_cases i <;> simp [complexCoords]

theorem parallelCoord_parallelChart (hp : p ≠ 0) (s : Slice) :
    parallelCoord p (parallelChart p s) = s := by
  obtain ⟨n, hn, h⟩ := coe_parallelChart hp s
  rw [h, parallelCoord]
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
    simp only [PiLp.smul_apply, Matrix.cons_val, smul_eq_mul,
      mul_div_mul_left _ _ (inv_ne_zero hn.ne'), mul_div_cancel₀ _ hp]

theorem injective_parallelChart (hp : p ≠ 0) : Injective (parallelChart p) := fun s s' h => by
  rw [← parallelCoord_parallelChart hp s, h, parallelCoord_parallelChart hp]

theorem injective_mfderiv_parallelChart (hp : p ≠ 0) (s : Slice) :
    Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) (parallelChart p) s) := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h2 : (parallelChart p s : E4) 2 ≠ 0 := by
    obtain ⟨n, hn, h⟩ := coe_parallelChart hp s
    rw [h]
    simp [hn.ne', hp]
  have hx : ∀ i : Fin 4, DifferentiableAt ℝ (fun x : E4 => x i) (parallelChart p s) := fun i =>
    (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).differentiableAt
  have hq : ∀ i : Fin 4, DifferentiableAt ℝ (fun x : E4 => p * (x i / x 2)) (parallelChart p s) :=
    fun i => ((hx i).fun_mul ((hx 2).fun_inv h2)).const_mul p
  have hg : DifferentiableAt ℝ (parallelCoord p) (parallelChart p s) :=
    (Complex.equivRealProdCLM.symm.differentiableAt.comp _ ((hq 0).prodMk (hq 1))).prodMk (hq 3)
  have hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Slice) (fun x : S3 => parallelCoord p x)
      (parallelChart p s) := MDifferentiableAt.comp _ hg.mdifferentiableAt
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp))
  have e : (fun x : S3 => parallelCoord p x) ∘ parallelChart p = id :=
    funext fun s => parallelCoord_parallelChart hp s
  have h := mfderiv_comp s hm ((contMDiff_parallelChart hp).mdifferentiableAt (by simp))
  rw [e, mfderiv_id] at h
  refine Injective.of_comp (f := mfderiv (𝓡 3) 𝓘(ℝ, Slice) (fun x : S3 => parallelCoord p x)
    (parallelChart p s)) ?_
  rw [← ContinuousLinearMap.coe_comp, ← h]
  exact injective_id

/-- Points of the sphere on one ray are equal. -/
theorem eq_of_ray {x y : S3} {v : E4} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : (x : E4) = a • v)
    (hy : (y : E4) = b • v) : x = y := by
  have h1 : ‖(x : E4)‖ = 1 := norm_eq_of_mem_sphere x
  have h2 : ‖(y : E4)‖ = 1 := norm_eq_of_mem_sphere y
  rw [hx, norm_smul, Real.norm_of_nonneg ha.le] at h1
  rw [hy, norm_smul, Real.norm_of_nonneg hb.le] at h2
  have hv : ‖v‖ ≠ 0 := fun h => by simp [h] at h1
  exact Subtype.ext (by rw [hx, hy, mul_right_cancel₀ hv (h1.trans h2.symm)])

theorem coe_tube_zero (i : Fin 1) (t : ℝ) (w : ℂ) :
    ∃ n : ℝ, 0 < n ∧ (tube 0 i (t, w) : E4) = n⁻¹ • !₂[Real.cos t, Real.sin t, w.re, w.im] := by
  refine ⟨Knot.SphereTube.rho (t, w), Knot.SphereTube.rho_pos _, ?_⟩
  show tubeFun 0 (t, w) = _
  rw [tubeFun]
  simp [Knot.SphereTube.twist]

/-- **The parallel is the unit circle** of its chart, framed by the height. -/
theorem parallelChart_circle (hp : p ≠ 0) (i : Fin 1) (t s : ℝ) :
    parallelChart p (Complex.exp (t * Complex.I), s) = tube 0 i (t, p + s * Complex.I) := by
  obtain ⟨n, hn, h⟩ := coe_parallelChart hp (Complex.exp (t * Complex.I), s)
  obtain ⟨m, hm, h'⟩ := coe_tube_zero i t (p + s * Complex.I)
  refine eq_of_ray (inv_pos.2 hn) (inv_pos.2 hm) h (h'.trans ?_)
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- **The other parallels** in the chart. -/
theorem parallelChart_eq_tube_iff (hp : p ≠ 0) {s : Slice} {i : Fin 1} {t q : ℝ} :
    parallelChart p s = tube 0 i (t, (q : ℂ)) ↔
      ∃ l : ℝ, 0 < l ∧ s = (l * Complex.exp (t * Complex.I), 0) ∧ p = l * q := by
  obtain ⟨n, hn, h⟩ := coe_parallelChart hp s
  obtain ⟨m, hm, h'⟩ := coe_tube_zero i t q
  rw [Complex.ofReal_re, Complex.ofReal_im] at h'
  constructor
  · intro e
    rw [← e, h, eq_inv_smul_iff₀ hm.ne', smul_smul] at h'
    have hv : (!₂[s.1.re, s.1.im, p, s.2] : E4) =
        (n * m⁻¹) • !₂[Real.cos t, Real.sin t, q, 0] := by
      rw [← h', smul_smul, show n * m⁻¹ * (m * n⁻¹) = 1 by field_simp, one_smul]
    have hc := fun i : Fin 4 => congrArg (fun v : E4 => v i) hv
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have h3 := hc 3
    simp only [Matrix.cons_val, PiLp.smul_apply, smul_eq_mul, mul_zero] at h0 h1 h2 h3
    refine ⟨n * m⁻¹, by positivity, Prod.ext (Complex.ext ?_ ?_) h3, h2⟩
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, h0]
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, h1]
  · rintro ⟨l, hl, rfl, rfl⟩
    refine eq_of_ray (v := !₂[Real.cos t, Real.sin t, q, 0]) (a := n⁻¹ * l) (by positivity)
      (inv_pos.2 hm) (h.trans ?_) h'
    rw [mul_smul]
    congr 1
    ext i
    fin_cases i <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end FurtherNotions

end
