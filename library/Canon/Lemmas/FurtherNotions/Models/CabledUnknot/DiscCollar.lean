/-
The discs in the cables of the great circle near the sphere.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.TubeFun
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.DiscCut

/-!
# The collars of the discs

From radius `1/2` on the discs of the strands are the product of the cable and the radius.

## Main results

* `FurtherNotions.smul_mem_discSet_iff`: the points.
* `FurtherNotions.discField_polar`: the framing.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter
open Lasagna Lasagna.TubeNeck
open Knot.SphereTube (tube)

noncomputable section

namespace FurtherNotions

variable {c : (Fin 1 → ℕ) × (Fin 1 → ℕ)}

/-- The points of the coordinates inside radius `1/2` are in the ball of that radius. -/
theorem norm_discMap_lt_half {q : ℂ × ℂ} (hq : ‖q.2‖ ≤ 1) (h : ‖q.1‖ < 1 / 2) :
    ‖discMap q‖ < 1 / 2 := by
  have hpos := discScale_pos q.2
  have hz : ‖(discScale q.2)⁻¹ • q.1‖ ^ 2 = ‖q.1‖ ^ 2 / (1 + ‖q.2‖ ^ 2) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, mul_pow, inv_pow, discScale_sq,
      inv_mul_eq_div]
  have hq1 : ‖q.1‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg q.1]
  have hq2 : ‖q.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.2]
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [discMap, norm_sq_complexCoords_symm]
  simp only
  rw [norm_smul (discWidth _), Real.norm_of_nonneg (discWidth_pos _).le, mul_pow, discWidth_sq]
  rcases le_total (1 / 16) (‖(discScale q.2)⁻¹ • q.1‖ ^ 2) with h1 | h1
  · rw [roundedSq_of_ge h1, hz]
    have e : ‖q.1‖ ^ 2 / (1 + ‖q.2‖ ^ 2) + ‖q.1‖ ^ 2 / (1 + ‖q.2‖ ^ 2) * ‖q.2‖ ^ 2 = ‖q.1‖ ^ 2 := by
      field_simp
    rw [e]
    linarith
  · nlinarith [roundedSq_le h1, roundedSq_pos (‖(discScale q.2)⁻¹ • q.1‖ ^ 2), sq_nonneg ‖q.2‖]

/-- **The collar of the discs.** -/
theorem smul_mem_discSet_iff {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) {p : sphere (0 : Space) 1} :
    t • (p : Space) ∈ discSet c ↔ p ∈ (cable (tube 0) c).carrier := by
  have ht0 : t ≠ 0 := by linarith [ht.1]
  rw [mem_cable_carrier_iff]
  constructor
  · rintro ⟨a, z, hz, h⟩
    have hn : ‖t • (p : Space)‖ = t := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [ht.1])]
    have hzt : ‖z‖ = t := by
      rcases lt_or_ge ‖z‖ (1 / 2) with h' | h'
      · have := norm_discMap_lt_half (q := (z, a.point)) (norm_point_lt_one a).le h'
        rw [← h, hn] at this
        linarith [ht.1]
      · rw [← hn, h, norm_discMap (norm_point_lt_one a).le h']
    refine ⟨a, a.direction * z.arg, Subtype.ext (smul_right_injective Space ht0 ?_)⟩
    have hd : a.direction * (a.direction * z.arg) = z.arg := by
      rcases a.direction_eq with h | h <;> rw [h] <;> ring
    have hz' : z = t * Complex.exp (z.arg * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hzt]
    show t • (p : Space) = t • (strandCurve (tube 0) a _ : Space)
    rw [h, strandCurve, hd]
    conv_lhs => rw [hz']
    exact discMap_polar (norm_point_lt_one a).le ht.1 _
  · rintro ⟨a, s, rfl⟩
    refine ⟨a, t * Complex.exp ((a.direction * s : ℝ) * Complex.I), ?_, ?_⟩
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ht.1])]
      exact ht.2
    · rw [discMap_polar (norm_point_lt_one a).le ht.1]
      rfl

/-- **The framing of the collar.** -/
theorem discField_polar {w : ℂ} (hw : ‖w‖ < 1) {r : ℝ} (hr : 1 / 2 ≤ r) (i : Fin 1) (t : ℝ) :
    discField (r * Complex.exp (t * Complex.I), w) =
      ⟨r • (tube 0 i (t, w) : Space), r • sphereVec ((tube 0).parallelField w Complex.I i t)⟩ := by
  refine Bundle.TotalSpace.ext (discMap_polar hw.le hr t) (heq_of_eq ?_)
  have h0 : HasDerivAt (fun s : ℝ => w + s * Complex.I) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add w
  have h1 := (contDiff_discMap.differentiable (by simp)
    (r * Complex.exp (t * Complex.I), w)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (r * Complex.exp (t * Complex.I))).prodMk h0) (by simp)
  have h2 := ((contDiff_tubeFun (tube 0) i).differentiable (by simp)
    (t, w)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).prodMk h0) (by simp)
  have hev : ∀ᶠ s : ℝ in 𝓝 0, ‖w + s * Complex.I‖ < 1 :=
    h0.continuousAt.norm.eventually_lt_const (by simpa using hw)
  have h3 := h1.unique ((h2.const_smul r).congr_of_eventuallyEq ?_)
  · rw [fderiv_tubeFun] at h3
    exact h3
  · filter_upwards [hev] with s hs
    exact discMap_polar hs.le hr t

theorem smul_mem_discNormal {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1)
    {v : TangentBundle (𝓡 3) (sphere (0 : Space) 1)} (hv : v ∈ (cable (tube 0) c).framing) :
    (⟨t • (v.proj : Space), t • sphereVec v⟩ : TangentBundle (𝓡 4) Space) ∈ discNormal c := by
  obtain ⟨a, s, rfl⟩ := hv
  refine ⟨a, t * Complex.exp (s * Complex.I), ?_,
    (discField_polar (norm_point_lt_one a) ht.1 a.1 s).symm⟩
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [ht.1])]
  exact ht.2

end FurtherNotions

end
