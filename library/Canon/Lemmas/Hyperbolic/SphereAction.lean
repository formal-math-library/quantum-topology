/-
The action of Möbius transformations on the Riemann sphere is continuous.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Continuity of the Möbius action on the Riemann sphere

`GL (Fin 2) ℂ` acts on `OnePoint ℂ` by Möbius transformations. Each transformation is continuous,
and the orbit map of every point is continuous, both for `GL (Fin 2) ℂ` and for `SL(2, ℂ)`.

## Main results

* `OnePoint.tendsto_ite_div`: the quotient of a non-zero pair depends continuously on the pair.
* `OnePoint.continuous_gl_smul_left`: the orbit maps are continuous.
* `OnePoint.continuous_gl_smul`: each Möbius transformation is continuous.
* `OnePoint.continuous_sl_smul_left`: the orbit maps of `SL(2, ℂ)` are continuous.
-/

open Filter Topology OnePoint
open scoped MatrixGroups

namespace OnePoint

variable {α : Type*} {l : Filter α}

/-- The point of the Riemann sphere with homogeneous coordinates `(u : v)` depends continuously
on the non-zero pair `(u, v)`. -/
theorem tendsto_ite_div {u v : α → ℂ} {a b : ℂ} (hu : Tendsto u l (𝓝 a))
    (hv : Tendsto v l (𝓝 b)) (h : b = 0 → a ≠ 0) :
    Tendsto (fun i => if v i = 0 then (∞ : OnePoint ℂ) else ((u i / v i : ℂ) : OnePoint ℂ)) l
      (𝓝 (if b = 0 then ∞ else ((a / b : ℂ) : OnePoint ℂ))) := by
  by_cases hb : b = 0
  · subst hb
    rw [if_pos rfl]
    refine hasBasis_nhds_infty.tendsto_right_iff.2 fun s hs => ?_
    obtain ⟨R, hR⟩ := hs.2.isBounded.exists_norm_le
    have hlim : Tendsto (fun i => ‖u i‖ - R * ‖v i‖) l (𝓝 ‖a‖) := by
      simpa using hu.norm.sub (hv.norm.const_mul R)
    filter_upwards [hlim.eventually_const_lt (norm_pos_iff.2 (h rfl))] with i hi
    by_cases hv0 : v i = 0
    · exact Or.inr (if_pos hv0)
    · refine Or.inl ⟨u i / v i, fun hmem => ?_, (if_neg hv0).symm⟩
      have := hR _ hmem
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hv0)] at this
      linarith
  · rw [if_neg hb]
    refine (((continuous_coe.tendsto _).comp (hu.div hv hb))).congr' ?_
    filter_upwards [hv.eventually_ne hb] with i hi
    rw [if_neg hi]
    rfl

/-- The image of a point `x` under a Möbius transformation has the homogeneous coordinates
obtained from the matrix. -/
theorem gl_smul_coe_eq_ite (g : GL (Fin 2) ℂ) (z : ℂ) :
    g • (z : OnePoint ℂ) = if g 1 0 * z + g 1 1 = 0 then ∞
      else (((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) : ℂ) : OnePoint ℂ) :=
  smul_some_eq_ite

/-- The orbit map of each point of the Riemann sphere is continuous on `GL (Fin 2) ℂ`. -/
theorem continuous_gl_smul_left (x : OnePoint ℂ) :
    Continuous fun g : GL (Fin 2) ℂ => g • x := by
  have hent (i j : Fin 2) : Continuous fun g : GL (Fin 2) ℂ => g i j :=
    Units.continuous_val.matrix_elem i j
  refine continuous_iff_continuousAt.2 fun g => ?_
  have hdet := g.det_ne_zero
  rw [Matrix.det_fin_two] at hdet
  induction x using OnePoint.rec with
  | infty =>
    simp only [ContinuousAt, smul_infty_eq_ite]
    exact tendsto_ite_div (hent 0 0).continuousAt (hent 1 0).continuousAt
      fun h1 h0 => hdet (by rw [h0, h1]; ring)
  | coe z =>
    simp only [ContinuousAt, gl_smul_coe_eq_ite]
    exact tendsto_ite_div (((hent 0 0).mul continuous_const).add (hent 0 1)).continuousAt
      (((hent 1 0).mul continuous_const).add (hent 1 1)).continuousAt
      fun h1 h0 => hdet (by linear_combination g 0 0 * h1 - g 1 0 * h0)

/-- Each Möbius transformation is continuous on the Riemann sphere. -/
theorem continuous_gl_smul (g : GL (Fin 2) ℂ) : Continuous fun x : OnePoint ℂ => g • x := by
  have hdet := g.det_ne_zero
  rw [Matrix.det_fin_two] at hdet
  refine (OnePoint.continuous_iff _).2 ⟨?_, continuous_iff_continuousAt.2 fun z => ?_⟩
  · rw [smul_infty_eq_ite]
    have hinv : Tendsto (fun z : ℂ => z⁻¹) (coclosedCompact ℂ) (𝓝 0) := by
      rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact.symm]
      exact tendsto_inv₀_cobounded
    have hne : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ 0 := by
      rw [coclosedCompact_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    have key := tendsto_ite_div (((hinv.const_mul (g 0 1)).const_add (g 0 0)))
      (((hinv.const_mul (g 1 1)).const_add (g 1 0)))
      (fun h1 h0 => hdet (by simp only [mul_zero, add_zero] at h1 h0; rw [h0, h1]; ring))
    simp only [mul_zero, add_zero] at key
    refine key.congr' ?_
    filter_upwards [hne] with z hz
    rw [gl_smul_coe_eq_ite]
    have hn : g 0 0 + g 0 1 * z⁻¹ = (g 0 0 * z + g 0 1) / z := by field_simp
    have hd : g 1 0 + g 1 1 * z⁻¹ = (g 1 0 * z + g 1 1) / z := by field_simp
    rw [hn, hd, div_div_div_cancel_right₀ hz]
    simp [hz]
  · simp only [ContinuousAt, gl_smul_coe_eq_ite]
    exact tendsto_ite_div (tendsto_id.const_mul (g 0 0) |>.add_const (g 0 1))
      (tendsto_id.const_mul (g 1 0) |>.add_const (g 1 1))
      fun h1 h0 => hdet (by linear_combination g 0 0 * h1 - g 1 0 * h0)

/-- The orbit map of each point of the Riemann sphere is continuous on `SL(2, ℂ)`. -/
theorem continuous_sl_smul_left (x : OnePoint ℂ) :
    Continuous fun g : SL(2, ℂ) => Matrix.SpecialLinearGroup.toGL g • x :=
  (continuous_gl_smul_left x).comp Matrix.SpecialLinearGroup.continuous_toGL

end OnePoint
