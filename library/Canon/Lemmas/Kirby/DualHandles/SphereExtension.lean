/-
Families of plane diffeomorphisms as diffeomorphisms of the ball, through stereographic charts.
-/
import Canon.Lemmas.Analysis.FamilyInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Extending plane maps over spheres and the ball

On the sphere of radius `ρ` in `ℝ × ℂ` the projection from the pole `(ρ, 0)` is
`(a, b) ↦ b / (ρ - a)`.  A family of maps of the plane indexed by a parameter and the radius,
trivial at small radii and outside a disc, becomes through these projections a family of maps of
`ℝ × ℂ` keeping the radius, trivial near the origin and near the rays through the poles.

## Main definitions

* `Kirby.DualHandles.ballRadius`, `Kirby.DualHandles.poleChart`, `Kirby.DualHandles.polePoint`.
* `Kirby.DualHandles.IsPlaneFamily`: the families that extend.
* `Kirby.DualHandles.sphereExtend`: the extension.

## Main results

* `Kirby.DualHandles.IsPlaneFamily.exists_diffeomorph`: a family of diffeomorphisms extends to a
  diffeomorphism.
-/

open scoped ContDiff Manifold Topology
open Function Filter

noncomputable section

namespace Kirby.DualHandles

/-- The distance of a point of `ℝ × ℂ` from the origin. -/
def ballRadius (x : ℝ × ℂ) : ℝ :=
  √(x.1 ^ 2 + ‖x.2‖ ^ 2)

/-- The projection from the pole `(ρ, 0)` of the sphere of radius `ρ` through a point. -/
def poleChart (x : ℝ × ℂ) : ℂ :=
  (ballRadius x - x.1)⁻¹ • x.2

/-- The point of the sphere of radius `ρ` with the given projection from `(ρ, 0)`. -/
def polePoint (ρ : ℝ) (y : ℂ) : ℝ × ℂ :=
  (ρ * (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1), (2 * ρ / (‖y‖ ^ 2 + 1)) • y)

/-- The radius is nonnegative. -/
theorem ballRadius_nonneg (x : ℝ × ℂ) : 0 ≤ ballRadius x :=
  Real.sqrt_nonneg _

/-- The square of the radius. -/
theorem ballRadius_sq (x : ℝ × ℂ) : ballRadius x ^ 2 = x.1 ^ 2 + ‖x.2‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The first coordinate is at most the radius. -/
theorem fst_le_ballRadius (x : ℝ × ℂ) : x.1 ≤ ballRadius x := by
  refine (le_abs_self _).trans (le_of_sq_le_sq ?_ (ballRadius_nonneg x))
  rw [sq_abs, ballRadius_sq]
  nlinarith [sq_nonneg ‖x.2‖]

/-- The radius is continuous. -/
theorem continuous_ballRadius : Continuous ballRadius := by
  unfold ballRadius
  fun_prop

/-- The radius is smooth away from the origin. -/
theorem contDiffAt_ballRadius {x : ℝ × ℂ} (h : 0 < ballRadius x) :
    ContDiffAt ℝ ∞ ballRadius x := by
  have h0 : x.1 ^ 2 + ‖x.2‖ ^ 2 ≠ 0 := fun h0 => by simp [ballRadius, h0] at h
  exact (Real.contDiffAt_sqrt h0).comp x
    (((contDiff_fst.pow 2).add ((contDiff_norm_sq ℝ).comp contDiff_snd)).contDiffAt)

/-- The point built from the projection lies on its sphere. -/
theorem ballRadius_polePoint {ρ : ℝ} (hρ : 0 ≤ ρ) (y : ℂ) :
    ballRadius (polePoint ρ y) = ρ := by
  have h : 0 < ‖y‖ ^ 2 + 1 := by positivity
  rw [ballRadius, polePoint, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show (ρ * (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1)) ^ 2 + (2 * ρ / (‖y‖ ^ 2 + 1)) ^ 2 * ‖y‖ ^ 2 =
    ρ ^ 2 by field_simp; ring]
  exact Real.sqrt_sq hρ

/-- The distance to the pole of the point built from the projection. -/
theorem ballRadius_sub_fst_polePoint {ρ : ℝ} (hρ : 0 ≤ ρ) (y : ℂ) :
    ballRadius (polePoint ρ y) - (polePoint ρ y).1 = 2 * ρ / (‖y‖ ^ 2 + 1) := by
  have h : 0 < ‖y‖ ^ 2 + 1 := by positivity
  rw [ballRadius_polePoint hρ, polePoint]
  field_simp
  ring

/-- The projection undoes the point built from it. -/
theorem poleChart_polePoint {ρ : ℝ} (hρ : 0 < ρ) (y : ℂ) : poleChart (polePoint ρ y) = y := by
  have h : 0 < ‖y‖ ^ 2 + 1 := by positivity
  rw [poleChart, ballRadius_sub_fst_polePoint hρ.le, polePoint, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

/-- Off the rays through the poles the point is built from its projection. -/
theorem polePoint_poleChart {x : ℝ × ℂ} (h : ballRadius x - x.1 ≠ 0) :
    polePoint (ballRadius x) (poleChart x) = x := by
  set ρ := ballRadius x with hρ
  have hd : 0 < ρ - x.1 := lt_of_le_of_ne (sub_nonneg.2 (fst_le_ballRadius x)) (Ne.symm h)
  have hsq : ‖x.2‖ ^ 2 = ρ ^ 2 - x.1 ^ 2 := by rw [hρ, ballRadius_sq]; ring
  have hρ0 : 0 < ρ := by nlinarith [ballRadius_nonneg x, sq_nonneg ‖x.2‖]
  have hn : ‖poleChart x‖ ^ 2 = (ρ + x.1) / (ρ - x.1) := by
    rw [poleChart, ← hρ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsq]
    field_simp
    ring
  refine Prod.ext ?_ ?_
  · simp only [polePoint, hn]
    field_simp
    ring_nf
    rw [mul_right_comm, mul_inv_cancel₀ hρ0.ne', one_mul]
  · simp only [polePoint, hn]
    rw [poleChart, ← hρ, smul_smul,
      show 2 * ρ / ((ρ + x.1) / (ρ - x.1) + 1) * (ρ - x.1)⁻¹ = 1 by
        field_simp; ring_nf; rw [mul_inv_cancel₀ hρ0.ne'], one_smul]

/-- The projection is large on a cone round the ray through the pole. -/
theorem mul_sub_le_norm {r : ℝ} {x : ℝ × ℂ} (h : r * ‖x.2‖ < ballRadius x + x.1) :
    r * (ballRadius x - x.1) ≤ ‖x.2‖ := by
  have hd := sub_nonneg.2 (fst_le_ballRadius x)
  rcases le_or_gt 0 r with hr | hr
  · have hp : 0 < ballRadius x + x.1 := lt_of_le_of_lt (by positivity) h
    refine le_of_mul_le_mul_right ?_ hp
    calc r * (ballRadius x - x.1) * (ballRadius x + x.1)
        = r * ‖x.2‖ * ‖x.2‖ := by linear_combination r * ballRadius_sq x
      _ ≤ (ballRadius x + x.1) * ‖x.2‖ := by gcongr
      _ = ‖x.2‖ * (ballRadius x + x.1) := mul_comm _ _
  · nlinarith [norm_nonneg x.2]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f g : (P × ℝ) × ℂ → ℂ} {r : ℝ}

/-- A smooth family of maps of the plane, trivial at radii at most `1 / 4` and outside the disc
of radius `r`. -/
structure IsPlaneFamily (f : (P × ℝ) × ℂ → ℂ) (r : ℝ) : Prop where
  /-- The family is smooth. -/
  contDiff : ContDiff ℝ ∞ f
  /-- The maps of small radius are the identity. -/
  eq_of_radius_le : ∀ p ρ y, ρ ≤ 1 / 4 → f ((p, ρ), y) = y
  /-- The maps fix every point outside the disc. -/
  eq_of_le_norm : ∀ p ρ y, r ≤ ‖y‖ → f ((p, ρ), y) = y

/-- The map of `ℝ × ℂ` that a plane family gives at a parameter. -/
def sphereExtend (f : (P × ℝ) × ℂ → ℂ) (q : P × (ℝ × ℂ)) : ℝ × ℂ :=
  if ballRadius q.2 - q.2.1 = 0 then q.2
  else polePoint (ballRadius q.2) (f ((q.1, ballRadius q.2), poleChart q.2))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The extension keeps the radius. -/
theorem ballRadius_sphereExtend (f : (P × ℝ) × ℂ → ℂ) (q : P × (ℝ × ℂ)) :
    ballRadius (sphereExtend f q) = ballRadius q.2 := by
  unfold sphereExtend
  split_ifs
  · rfl
  · exact ballRadius_polePoint (ballRadius_nonneg _) _

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The extension on the points of a sphere given by their projections. -/
theorem sphereExtend_polePoint (f : (P × ℝ) × ℂ → ℂ) (p : P) {ρ : ℝ} (hρ : 0 < ρ) (y : ℂ) :
    sphereExtend f (p, polePoint ρ y) = polePoint ρ (f ((p, ρ), y)) := by
  unfold sphereExtend
  rw [if_neg, ballRadius_polePoint hρ.le, poleChart_polePoint hρ]
  rw [ballRadius_sub_fst_polePoint hρ.le]
  positivity

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The extension fixes the points with fixed projection. -/
theorem sphereExtend_eq_self {f : (P × ℝ) × ℂ → ℂ} {q : P × (ℝ × ℂ)}
    (h : ballRadius q.2 - q.2.1 ≠ 0 →
      f ((q.1, ballRadius q.2), poleChart q.2) = poleChart q.2) :
    sphereExtend f q = q.2 := by
  unfold sphereExtend
  split_ifs with h0
  · rfl
  · rw [h h0, polePoint_poleChart h0]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The extension of the composite is the composite of the extensions. -/
theorem sphereExtend_sphereExtend {f g : (P × ℝ) × ℂ → ℂ} (q : P × (ℝ × ℂ)) :
    sphereExtend f (q.1, sphereExtend g q) = sphereExtend (fun s => f (s.1, g s)) q := by
  by_cases h : ballRadius q.2 - q.2.1 = 0
  · simp [sphereExtend, h]
  · have hρ : 0 < ballRadius q.2 := by
      by_contra h0
      have e : ballRadius q.2 = 0 := le_antisymm (not_lt.1 h0) (ballRadius_nonneg _)
      have h1 := ballRadius_sq q.2
      rw [e] at h1
      exact h (by rw [e]; nlinarith [sq_nonneg ‖q.2.2‖, sq_nonneg q.2.1])
    rw [show sphereExtend g q = polePoint (ballRadius q.2)
      (g ((q.1, ballRadius q.2), poleChart q.2)) from if_neg h, sphereExtend_polePoint f _ hρ]
    exact (if_neg h).symm

/-- At small radii the extension is the identity. -/
theorem IsPlaneFamily.sphereExtend_of_radius_le (hf : IsPlaneFamily f r) {q : P × (ℝ × ℂ)}
    (h : ballRadius q.2 ≤ 1 / 4) : sphereExtend f q = q.2 :=
  sphereExtend_eq_self fun _ => hf.eq_of_radius_le _ _ _ h

/-- Where the projection is outside the disc the extension is the identity. -/
theorem IsPlaneFamily.sphereExtend_of_le_norm (hf : IsPlaneFamily f r) {q : P × (ℝ × ℂ)}
    (h : r * (ballRadius q.2 - q.2.1) ≤ ‖q.2.2‖) : sphereExtend f q = q.2 := by
  refine sphereExtend_eq_self fun h0 => hf.eq_of_le_norm _ _ _ ?_
  have hd : 0 < ballRadius q.2 - q.2.1 :=
    lt_of_le_of_ne (sub_nonneg.2 (fst_le_ballRadius _)) (Ne.symm h0)
  rwa [poleChart, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hd, inv_mul_eq_div,
    le_div_iff₀ hd]

/-- The extension of a plane family is smooth. -/
theorem IsPlaneFamily.contDiff_sphereExtend (hf : IsPlaneFamily f r) :
    ContDiff ℝ ∞ (sphereExtend f) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  have hc : Continuous fun s : P × (ℝ × ℂ) => ballRadius s.2 :=
    continuous_ballRadius.comp continuous_snd
  rcases lt_or_ge (ballRadius q.2) (1 / 4) with h | h
  · refine contDiff_snd.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with s hs
    exact hf.sphereExtend_of_radius_le (le_of_lt hs)
  by_cases hd : ballRadius q.2 - q.2.1 = 0
  · refine contDiff_snd.contDiffAt.congr_of_eventuallyEq ?_
    have hb : ‖q.2.2‖ = 0 := by
      have h1 := ballRadius_sq q.2
      rw [sub_eq_zero.1 hd] at h1
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have h2 : r * ‖q.2.2‖ < ballRadius q.2 + q.2.1 := by
      rw [hb]; linarith [sub_eq_zero.1 hd]
    filter_upwards [(isOpen_lt (f := fun s : P × (ℝ × ℂ) => r * ‖s.2.2‖)
      (g := fun s => ballRadius s.2 + s.2.1) (by fun_prop)
      (hc.add (by fun_prop))).mem_nhds h2] with s hs
    exact hf.sphereExtend_of_le_norm (mul_sub_le_norm hs)
  have hρ : ContDiffAt ℝ ∞ (fun s : P × (ℝ × ℂ) => ballRadius s.2) q :=
    (contDiffAt_ballRadius (lt_of_lt_of_le (by norm_num) h)).comp q contDiff_snd.contDiffAt
  have hchart : ContDiffAt ℝ ∞ (fun s : P × (ℝ × ℂ) => poleChart s.2) q :=
    (((hρ.sub (contDiff_fst.comp contDiff_snd).contDiffAt).inv hd).smul
      (contDiff_snd.comp contDiff_snd).contDiffAt)
  have hy : ContDiffAt ℝ ∞
      (fun s : P × (ℝ × ℂ) => f ((s.1, ballRadius s.2), poleChart s.2)) q :=
    hf.contDiff.contDiffAt.comp q ((contDiff_fst.contDiffAt.prodMk hρ).prodMk hchart)
  have hn : ContDiffAt ℝ ∞
      (fun s : P × (ℝ × ℂ) => ‖f ((s.1, ballRadius s.2), poleChart s.2)‖ ^ 2) q :=
    (contDiff_norm_sq ℝ).contDiffAt.comp q hy
  refine ContDiffAt.congr_of_eventuallyEq
    (f := fun s => polePoint (ballRadius s.2) (f ((s.1, ballRadius s.2), poleChart s.2))) ?_ ?_
  · refine ((hρ.mul (hn.sub contDiffAt_const)).div (hn.add contDiffAt_const) ?_).prodMk
      ((((contDiffAt_const (c := (2 : ℝ))).mul hρ).div (hn.add contDiffAt_const) ?_).smul hy)
    all_goals positivity
  · filter_upwards [(hc.sub (continuous_fst.comp continuous_snd)).continuousAt.eventually_ne hd]
      with s hs
    exact if_neg hs

/-- A plane family of diffeomorphisms extends to a diffeomorphism over the parameters. -/
theorem IsPlaneFamily.exists_diffeomorph [FiniteDimensional ℝ P] (hf : IsPlaneFamily f r)
    (hbij : ∀ s, Bijective fun y => f (s, y))
    (hinj : ∀ s y, Injective (fderiv ℝ (fun y => f (s, y)) y)) :
    ∃ Φ : (P × (ℝ × ℂ)) ≃ₘ^∞⟮𝓘(ℝ, P × (ℝ × ℂ)), 𝓘(ℝ, P × (ℝ × ℂ))⟯ (P × (ℝ × ℂ)),
      ∀ q, Φ q = (q.1, sphereExtend f q) := by
  obtain ⟨g, hg, hgf, hfg⟩ := hf.contDiff.exists_family_inverse hbij hinj
  have hg' : IsPlaneFamily g r := ⟨hg,
    fun p ρ y h => by
      conv_lhs => rw [← hf.eq_of_radius_le p ρ y h]
      exact hgf _ _,
    fun p ρ y h => by
      conv_lhs => rw [← hf.eq_of_le_norm p ρ y h]
      exact hgf _ _⟩
  refine ⟨{ toFun := fun q => (q.1, sphereExtend f q)
            invFun := fun q => (q.1, sphereExtend g q)
            left_inv := fun q => ?_
            right_inv := fun q => ?_
            contMDiff_toFun := (contDiff_fst.prodMk hf.contDiff_sphereExtend).contMDiff
            contMDiff_invFun := (contDiff_fst.prodMk hg'.contDiff_sphereExtend).contMDiff },
    fun q => rfl⟩
  · refine Prod.ext rfl ?_
    show sphereExtend g (q.1, sphereExtend f q) = q.2
    rw [sphereExtend_sphereExtend]
    exact sphereExtend_eq_self fun _ => hgf _ _
  · refine Prod.ext rfl ?_
    show sphereExtend f (q.1, sphereExtend g q) = q.2
    rw [sphereExtend_sphereExtend]
    exact sphereExtend_eq_self fun _ => hfg _ _

end Kirby.DualHandles
