/-
Cylindrical coordinates about the core circle of the thickened annulus and squeezes onto it.
-/
import Canon.Lemmas.Homfly.Annulus.Radial
import Canon.Lemmas.Braid.ClosedBraid.Link
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Squeezing the thickened annulus onto its core circle

## Main results

* `Homfly.coreSqueeze`: a radial embedding of the thickened annulus into itself whose image lies
  within `3 ε` of the core circle, with a path to it from the identity.
-/

noncomputable section

namespace Homfly

open Set Function Annulus
open Braid.ClosedBraid (cyl)
open scoped ContDiff

/-- Cylindrical coordinates of a point. -/
theorem cyl_axisDist_arg (p : EuclideanSpace ℝ (Fin 3)) :
    cyl (axisDist p, p 2) (Complex.arg (shadow p)) = p := by
  have hn : ‖shadow p‖ = axisDist p := by rw [norm_shadow, axisDist, sq, sq]
  rw [← hn]
  ext i
  fin_cases i
  · simp [cyl, shadow, Complex.norm_mul_cos_arg]
  · simp [cyl, shadow, Complex.norm_mul_sin_arg]
  · simp [cyl]

/-- The point with cylindrical coordinates `(ρ, h, θ)` has distance `ρ` from the axis. -/
theorem axisDist_cyl {ρ : ℝ} (hρ : 0 ≤ ρ) (h θ : ℝ) : axisDist (cyl (ρ, h) θ) = ρ := by
  rw [axisDist, show cyl (ρ, h) θ 0 * cyl (ρ, h) θ 0 + cyl (ρ, h) θ 1 * cyl (ρ, h) θ 1 = ρ * ρ by
    simp [cyl]
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ]
  exact Real.sqrt_mul_self hρ

/-- The radial map in cylindrical coordinates. -/
theorem radialMap_cyl (a b : ℝ) (g : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (h θ : ℝ) :
    radialMap a b g (cyl (ρ, h) θ) = cyl (a * ρ + b, g h) θ := by
  rw [radialMap, axisDist_cyl hρ.le]
  ext i
  fin_cases i <;> simp [cyl] <;> field_simp

/-- A curve of three-space with differentiable coordinates is differentiable. -/
theorem hasDerivAt_of_coord {c : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (h : ∀ i, HasDerivAt (fun s => c s i) (v i) t) : HasDerivAt c v t :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_pi.2 h)

/-- The radial map onto the tube of radius of order `ε` about the core circle. -/
def coreSqueeze (ε : ℝ) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  radialMap ε (3 / 2 * (1 - ε)) fun h => ε * Real.arctan h

/-- The path of radial maps from the identity to `coreSqueeze ε`. -/
def coreSqueezePath (ε u : ℝ) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  radialMap (1 - u * (1 - ε)) (3 / 2 * (u * (1 - ε)))
    fun h => (1 - u) * h + u * (ε * Real.arctan h)

/-- The path of squeezes is a path of embeddings of the thickened annulus into itself. -/
theorem isEmbeddingFamily_coreSqueezePath {ε u : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsEmbeddingFamily (fun _ => region) region fun _ : Fin 1 => coreSqueezePath ε u := by
  refine isEmbeddingFamily_radialMap (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
    (fun _ => (contDiff_const.mul contDiff_id).add
      (contDiff_const.mul (contDiff_const.mul Real.contDiff_arctan)))
    (fun _ t => ?_) fun i j hij => (hij (Subsingleton.elim i j)).elim
  · nlinarith [hu.1, hu.2]
  · nlinarith [hu.1, hu.2]
  · nlinarith [hu.1, hu.2]
  · rw [(((hasDerivAt_id' t).const_mul (1 - u)).fun_add
      (((Real.hasDerivAt_arctan t).const_mul ε).const_mul u)).deriv]
    rcases lt_or_eq_of_le hu.2 with h | rfl
    · have : 0 ≤ u * (ε * (1 / (1 + t ^ 2))) := mul_nonneg hu.1 (by positivity)
      linarith
    · simp only [sub_self, zero_mul, zero_add, one_mul]
      positivity

/-- The path of squeezes ends at the squeeze. -/
theorem coreSqueezePath_one (ε : ℝ) : coreSqueezePath ε 1 = coreSqueeze ε := by
  unfold coreSqueezePath coreSqueeze
  congr 1
  · ring
  · ring
  · funext h
    ring

/-- The path of squeezes starts at the identity of the thickened annulus. -/
theorem coreSqueezePath_zero_eqOn (ε : ℝ) :
    EqOn (coreSqueezePath ε 0) id (thickening region) := fun p hp => by
  have := (mem_thickening_region_axisDist.1 hp).1
  ext l
  fin_cases l <;> simp [coreSqueezePath, radialMap]

/-- The squeeze is an embedding of the thickened annulus into itself. -/
theorem isEmbeddingFamily_coreSqueeze {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsEmbeddingFamily (fun _ => region) region fun _ : Fin 1 => coreSqueeze ε := by
  have h := isEmbeddingFamily_coreSqueezePath hε hε1 (u := 1) ⟨zero_le_one, le_rfl⟩
  rwa [coreSqueezePath_one] at h

/-- The squeeze carries the thickened annulus near the core circle. -/
theorem coreSqueeze_mem_thickening {ε : ℝ} (hε : 0 < ε) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ thickening region) :
    coreSqueeze ε p ∈ Metric.thickening (3 * ε) (range fun θ => cyl (3 / 2, 0) θ) := by
  obtain ⟨h1, h2⟩ := mem_thickening_region_axisDist.1 hp
  refine Metric.mem_thickening_iff.2
    ⟨cyl (3 / 2, 0) (Complex.arg (shadow p)), mem_range_self _, ?_⟩
  have e : coreSqueeze ε p = cyl (ε * axisDist p + 3 / 2 * (1 - ε), ε * Real.arctan (p 2))
      (Complex.arg (shadow p)) := by
    conv_lhs => rw [← cyl_axisDist_arg p]
    exact radialMap_cyl _ _ _ (by linarith) _ _
  rw [e, EuclideanSpace.dist_eq, Real.sqrt_lt' (by positivity), Fin.sum_univ_three]
  simp [cyl, Real.dist_eq, sq_abs]
  have ha : Real.arctan (p 2) ^ 2 < 4 := by
    nlinarith [Real.arctan_lt_pi_div_two (p 2), Real.neg_pi_div_two_lt_arctan (p 2),
      Real.pi_le_four]
  have hb : (axisDist p - 3 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  rw [show ((ε * axisDist p + 3 / 2 * (1 - ε)) * Real.cos (shadow p).arg -
        3 / 2 * Real.cos (shadow p).arg) ^ 2 +
      ((ε * axisDist p + 3 / 2 * (1 - ε)) * Real.sin (shadow p).arg -
        3 / 2 * Real.sin (shadow p).arg) ^ 2 = ε ^ 2 * (axisDist p - 3 / 2) ^ 2 by
    linear_combination ε ^ 2 * (axisDist p - 3 / 2) ^ 2 *
      Real.sin_sq_add_cos_sq (Complex.arg (shadow p)), mul_pow |ε|, sq_abs, sq_abs]
  nlinarith [mul_lt_mul_of_pos_left ha (pow_pos hε 2),
    mul_le_mul_of_nonneg_left hb (sq_nonneg ε)]

/-- The core circle lies in the thickened annulus. -/
theorem mem_thickening_core (θ : ℝ) : cyl (3 / 2, 0) θ ∈ thickening region := by
  rw [mem_thickening_region_axisDist, axisDist_cyl (by norm_num)]
  norm_num

/-- The core circle is compact. -/
theorem isCompact_core : IsCompact (range fun θ => cyl (3 / 2, 0) θ) :=
  Periodic.compact_of_continuous (fun t => by simp [cyl]) Real.two_pi_pos.ne'
    (Braid.ClosedBraid.contDiff_cyl contDiff_const contDiff_id).continuous

end Homfly
