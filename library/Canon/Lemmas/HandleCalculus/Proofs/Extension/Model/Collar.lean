/-
The collared sphere of a handle step.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Domain
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Segment
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Moves
import Canon.Lemmas.Manifold.RadialCollar
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The sphere of a handle step

The segments from the hole `(1/2, 0)` to the unit circle in the directions other than a wedge about
the one to the left spin to parallel two-spheres of the boundary of the body of the configuration;
the middle one lies over the segment `[1/2 + r, 1]` of the horizontal axis.

## Main definitions

* `HandleCalculus.slit m`: the segment.
* `HandleCalculus.collarBase m`: the spun segments, with inverse `HandleCalculus.collarInv m`.

## Main results

* `HandleCalculus.isSphereChart_collarBase`
* `HandleCalculus.exists_collar_step`
-/

open Set Metric Filter Function Topology Manifold Manifold.SpunDomain
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The segment over which the sphere lies. -/
def slit (m : ℕ) : Set Plane :=
  {p | p 1 = 0 ∧ 1 / 2 + stepRadius m ≤ p 0 ∧ p 0 ≤ 1}

/-- The coordinates of a reflected point of the sphere. -/
theorem coe_flipSphere (v : S2) :
    (flipSphere v : E3) = !₂[(v : E3) 0, (v : E3) 1, -(v : E3) 2] := by
  change (ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))ᗮ.reflection (v : E3) = _
  rw [Submodule.reflection_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton]
  ext i
  fin_cases i <;> simp [EuclideanSpace.inner_single_left] <;> ring

/-- The tangent of half the angle of a segment. -/
def collarSlope (t : ℝ) : ℝ :=
  5 / 2 * (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℝ ℝ) t

/-- The tangents lie between `-5/2` and `5/2`. -/
theorem abs_collarSlope_lt (t : ℝ) : |collarSlope t| < 5 / 2 := by
  have h1 : (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℝ ℝ) t ∈ ball (0 : ℝ) 1 :=
    (OpenPartialHomeomorph.univUnitBall (E := ℝ)).map_source (x := t) (mem_univ t)
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at h1
  rw [collarSlope, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
  linarith

/-- The tangent is odd. -/
theorem collarSlope_neg (t : ℝ) : collarSlope (-t) = -collarSlope t := by
  simp [collarSlope, OpenPartialHomeomorph.univUnitBall_apply]

/-- Its sign is the sign of the parameter. -/
theorem collarSlope_pos_iff (t : ℝ) : 0 < collarSlope t ↔ 0 < t := by
  simp only [collarSlope, OpenPartialHomeomorph.univUnitBall_apply, smul_eq_mul]
  rw [mul_pos_iff_of_pos_left (by norm_num),
    mul_pos_iff_of_pos_left (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))]

/-- It vanishes only at zero. -/
theorem collarSlope_eq_zero_iff (t : ℝ) : collarSlope t = 0 ↔ t = 0 := by
  have hne : Real.sqrt (1 + ‖t‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  simp only [collarSlope, OpenPartialHomeomorph.univUnitBall_apply, smul_eq_mul, mul_eq_zero,
    inv_eq_zero, hne, false_or]
  norm_num

/-- It is smooth. -/
theorem contDiff_collarSlope : ContDiff ℝ ∞ collarSlope :=
  contDiff_const.mul OpenPartialHomeomorph.contDiff_univUnitBall

variable (m : ℕ)

/-- The distance from the hole of a point of the spun segments. -/
def collarDist (z : E3 × ℝ) : ℝ :=
  segMid m (segDir (collarSlope z.2)) + segHalf m (segDir (collarSlope z.2)) * z.1 0

/-- The coordinates of a point of the spun segments. -/
def collarCoord (z : E3 × ℝ) : Ambient :=
  (stepCentre m 0 + collarDist m z • segDir (collarSlope z.2),
    (segHalf m (segDir (collarSlope z.2)) *
      Real.sqrt (segFactor m (collarDist m z, segDir (collarSlope z.2)))) • !₂[z.1 1, z.1 2])

variable {m}

/-- The points are on the segments. -/
theorem collarDist_bounds (v : S2) (t : ℝ) :
    stepRadius m ≤ collarDist m ((v : E3), t) ∧ collarDist m ((v : E3), t) ≤
      segMid m (segDir (collarSlope t)) + segHalf m (segDir (collarSlope t)) := by
  have h1 : |(v : E3) 0| ≤ 1 := by
    have := PiLp.norm_apply_le (v : E3) (0 : Fin 3)
    rwa [norm_eq_of_mem_sphere, Real.norm_eq_abs] at this
  have h2 := segHalf_pos (m := m) (norm_segDir (collarSlope t))
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  have e : segMid m (segDir (collarSlope t)) - segHalf m (segDir (collarSlope t)) =
      stepRadius m := by
    simp only [segMid, segHalf]
    ring
  constructor <;> simp only [collarDist] <;> nlinarith

/-- The distance is positive. -/
theorem collarDist_pos (v : S2) (t : ℝ) : 0 < collarDist m ((v : E3), t) :=
  lt_of_lt_of_le (stepRadius_pos m) (collarDist_bounds v t).1

/-- The factor is positive at the points of the spun segments. -/
theorem segFactor_collar_pos (v : S2) (t : ℝ) :
    0 < segFactor m (collarDist m ((v : E3), t), segDir (collarSlope t)) :=
  segFactor_pos (norm_segDir _) (by linarith [lt_segDir_zero (abs_collarSlope_lt t)])
    (collarDist_pos v t)

/-- The spun segments lie in the boundary of the body. -/
theorem spinFun_collarCoord (v : S2) (t : ℝ) :
    spinFun (stepFun m) (collarCoord m ((v : E3), t)) = 0 := by
  have h1 : (v : E3) 0 ^ 2 + (v : E3) 1 ^ 2 + (v : E3) 2 ^ 2 = 1 := by
    have h2 : ‖(v : E3)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h2
  simp only [spinFun, collarCoord, stepFun_segment (norm_segDir _), norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Real.sq_sqrt (segFactor_collar_pos v t).le, plane_norm_sq,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [collarDist, add_sub_cancel_left]
  linear_combination segHalf m (segDir (collarSlope t)) ^ 2 * segFactor m
    (segMid m (segDir (collarSlope t)) + segHalf m (segDir (collarSlope t)) * (v : E3) 0,
      segDir (collarSlope t)) * h1

variable (m)

/-- The spun segments. -/
def collarBase (z : S2 × ℝ) : (isDefining_step m).Carrier :=
  (isDefining_step m).point (collarCoord m ((z.1 : E3), z.2)) (spinFun_collarCoord z.1 z.2)

/-- The direction from the hole. -/
def collarDirection (q : Ambient) : Plane :=
  ‖q.1 - stepCentre m 0‖⁻¹ • (q.1 - stepCentre m 0)

/-- The point of the sphere of a point of the boundary, before normalisation. -/
def collarSphere (q : Ambient) : E3 :=
  !₂[(‖q.1 - stepCentre m 0‖ - segMid m (collarDirection m q)) / segHalf m (collarDirection m q),
    (segHalf m (collarDirection m q) *
      Real.sqrt (segFactor m (‖q.1 - stepCentre m 0‖, collarDirection m q)))⁻¹ * q.2 0,
    (segHalf m (collarDirection m q) *
      Real.sqrt (segFactor m (‖q.1 - stepCentre m 0‖, collarDirection m q)))⁻¹ * q.2 1]

/-- The parameter of a point of the boundary, in the unit interval. -/
def collarHeight (q : Ambient) : ℝ :=
  2 / 5 * (collarDirection m q 1 / (1 + collarDirection m q 0))

/-- The parameters of a point of the boundary. -/
def collarInv (y : (isDefining_step m).Carrier) : S2 × ℝ :=
  (Schoenflies.sphereRetraction 2 (collarSphere m ((isDefining_step m).val y)),
    (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℝ ℝ).symm
      (collarHeight m ((isDefining_step m).val y)))

/-- The boundary points over the directions of the segments. -/
def collarTarget : Set (isDefining_step m).Carrier :=
  {y | -(21 / 29) * ‖((isDefining_step m).val y).1 - stepCentre m 0‖ <
    ((isDefining_step m).val y).1 0 - 1 / 2}

variable {m}

/-- The boundary stays off the hole. -/
theorem stepRadius_le_norm_sub (y : (isDefining_step m).Carrier) :
    stepRadius m ≤ ‖((isDefining_step m).val y).1 - stepCentre m 0‖ := by
  have h1 := (isDefining_step m).spinFun_val y
  have h2 : stepFun m ((isDefining_step m).val y).1 ≤ 0 := by
    simp only [spinFun] at h1
    linarith [sq_nonneg ‖((isDefining_step m).val y).2‖]
  exact ((isRound_step m).roundFun_nonpos_iff.1 h2).2 0

/-- The facts about a point over the directions of the segments. -/
theorem collarTarget_facts {y : (isDefining_step m).Carrier} (hy : y ∈ collarTarget m) :
    let q := (isDefining_step m).val y
    ‖collarDirection m q‖ = 1 ∧ -(21 / 29) < collarDirection m q 0 ∧
      stepCentre m 0 + ‖q.1 - stepCentre m 0‖ • collarDirection m q = q.1 ∧
      ‖collarSphere m q‖ = 1 ∧
      0 < segFactor m (‖q.1 - stepCentre m 0‖, collarDirection m q) ∧
      collarHeight m q ∈ ball (0 : ℝ) 1 := by
  intro q
  set s := ‖q.1 - stepCentre m 0‖ with hs
  have hs0 : 0 < s := lt_of_lt_of_le (stepRadius_pos m) (stepRadius_le_norm_sub y)
  have he : ‖collarDirection m q‖ = 1 := by
    simp only [collarDirection, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hs0.ne'
  have he0 : -(21 / 29) < collarDirection m q 0 := by
    have h1 : -(21 / 29) * s < q.1 0 - 1 / 2 := hy
    have h2 : collarDirection m q 0 = s⁻¹ * (q.1 0 - stepCentre m 0 0) := rfl
    rw [h2, show stepCentre m 0 0 = 1 / 2 by rw [stepCentre_zero]; rfl, inv_mul_eq_div,
      lt_div_iff₀ hs0]
    exact h1
  have hp : stepCentre m 0 + s • collarDirection m q = q.1 := by
    simp only [collarDirection, ← hs, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul,
      add_sub_cancel]
  have h3 : 0 < segFactor m (s, collarDirection m q) := segFactor_pos he (by linarith) hs0
  refine ⟨he, he0, hp, ?_, h3, ?_⟩
  · have h1 : spinFun (stepFun m) q = 0 := (isDefining_step m).spinFun_val y
    simp only [spinFun] at h1
    rw [← hp, stepFun_segment he, plane_norm_sq] at h1
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [collarSphere, ← hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_pow, inv_pow, Real.sq_sqrt h3.le, div_pow]
    have hh := (segHalf_pos (m := m) he).ne'
    field_simp
    linear_combination h1
  · have h1 : collarDirection m q 0 ^ 2 + collarDirection m q 1 ^ 2 = 1 := by
      rw [← plane_norm_sq, he, one_pow]
    have hpos : 0 < 1 + collarDirection m q 0 := by linarith
    rw [collarHeight, mem_ball_zero_iff, Real.norm_eq_abs, ← mul_div_assoc, abs_div, abs_mul,
      abs_of_pos hpos, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5), div_lt_one hpos]
    nlinarith [sq_abs (collarDirection m q 1), abs_nonneg (collarDirection m q 1)]

/-- The spun segments lie over their directions. -/
theorem collarBase_mem (z : S2 × ℝ) : collarBase m z ∈ collarTarget m := by
  have hd := lt_segDir_zero (abs_collarSlope_lt z.2)
  have h1 := collarDist_pos (m := m) z.1 z.2
  show -(21 / 29) * ‖(collarCoord m ((z.1 : E3), z.2)).1 - stepCentre m 0‖ <
    (collarCoord m ((z.1 : E3), z.2)).1 0 - 1 / 2
  simp only [collarCoord, add_sub_cancel_left, norm_smul, norm_segDir, mul_one,
    Real.norm_of_nonneg h1.le, stepCentre_zero, PiLp.add_apply, PiLp.smul_apply,
    Matrix.cons_val_zero, smul_eq_mul]
  nlinarith

/-- The parameters of a spun segment. -/
theorem collarInv_collarBase (z : S2 × ℝ) : collarInv m (collarBase m z) = z := by
  obtain ⟨v, t⟩ := z
  set q := collarCoord m ((v : E3), t) with hq
  have hd0 := collarDist_pos (m := m) v t
  have hs : ‖q.1 - stepCentre m 0‖ = collarDist m ((v : E3), t) := by
    simp only [hq, collarCoord, add_sub_cancel_left, norm_smul, norm_segDir, mul_one,
      Real.norm_of_nonneg hd0.le]
  have hdo : collarDirection m q = segDir (collarSlope t) := by
    rw [collarDirection, hs]
    simp only [hq, collarCoord, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hd0.ne', one_smul]
  have hh := (segHalf_pos (m := m) (norm_segDir (collarSlope t))).ne'
  have hf := (Real.sqrt_pos.2 (segFactor_collar_pos (m := m) v t)).ne'
  have hV : collarSphere m q = (v : E3) := by
    simp only [collarSphere, hs, hdo]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, collarDist, add_sub_cancel_left,
        mul_div_cancel_left₀ _ hh]
    all_goals
      simp [hq, collarCoord, -stepCentre_zero]
      field_simp
  refine Prod.ext ?_ ?_
  · show Schoenflies.sphereRetraction 2 (collarSphere m q) = v
    refine Subtype.ext ?_
    rw [hV, Schoenflies.coe_sphereRetraction (ne_zero_of_mem_unit_sphere v),
      norm_eq_of_mem_sphere, inv_one, one_smul]
  · show OpenPartialHomeomorph.univUnitBall.symm (collarHeight m q) = t
    have h2 : collarHeight m q = OpenPartialHomeomorph.univUnitBall t := by
      rw [collarHeight, hdo, div_segDir, collarSlope]
      ring
    rw [h2]
    exact OpenPartialHomeomorph.left_inv _ (mem_univ _)

/-- A point over the directions of the segments is on one. -/
theorem collarBase_collarInv {y : (isDefining_step m).Carrier} (hy : y ∈ collarTarget m) :
    collarBase m (collarInv m y) = y := by
  obtain ⟨he, he0, hp, hV, h3, hb⟩ := collarTarget_facts hy
  set q := (isDefining_step m).val y with hq
  have hu : segDir (collarSlope (collarInv m y).2) = collarDirection m q := by
    have h1 : collarSlope (collarInv m y).2 =
        collarDirection m q 1 / (1 + collarDirection m q 0) := by
      show 5 / 2 * OpenPartialHomeomorph.univUnitBall
        (OpenPartialHomeomorph.univUnitBall.symm (collarHeight m q)) = _
      rw [OpenPartialHomeomorph.right_inv _ hb, collarHeight]
      ring
    rw [h1, segDir_div he (by linarith)]
  have hv : ((collarInv m y).1 : E3) = collarSphere m q := by
    show (Schoenflies.sphereRetraction 2 (collarSphere m q) : E3) = _
    rw [Schoenflies.coe_sphereRetraction (norm_ne_zero_iff.1 (by rw [hV]; norm_num)), hV,
      inv_one, one_smul]
  have hh := (segHalf_pos (m := m) he).ne'
  have hf := (Real.sqrt_pos.2 h3).ne'
  have hd : collarDist m (((collarInv m y).1 : E3), (collarInv m y).2) =
      ‖q.1 - stepCentre m 0‖ := by
    simp only [collarDist, hu, hv, collarSphere, Matrix.cons_val_zero, mul_div_cancel₀ _ hh]
    ring
  refine (isDefining_step m).val_injective ?_
  show collarCoord m (((collarInv m y).1 : E3), (collarInv m y).2) = q
  simp only [collarCoord, hu, hd, hp]
  refine Prod.ext rfl ?_
  rw [hv]
  ext i
  fin_cases i <;> simp [collarSphere, -stepCentre_zero] <;> field_simp

/-- The distance from the hole depends smoothly on the parameters. -/
theorem contDiff_collarDist (m : ℕ) : ContDiff ℝ ∞ (collarDist m) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have hD : ContDiffAt ℝ ∞ (fun z : E3 × ℝ => segDir (collarSlope z.2)) z :=
    (contDiff_segDir.comp (contDiff_collarSlope.comp contDiff_snd)).contDiffAt
  have he : ‖segDir (collarSlope z.2)‖ = 1 := norm_segDir _
  have h0 : ContDiffAt ℝ ∞ (fun z : E3 × ℝ => z.1 0) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_fst).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun z : E3 × ℝ => segMid m (segDir (collarSlope z.2))) z :=
    ContDiffAt.comp (g := segMid m) z (contDiffAt_segMid he) hD
  have h2 : ContDiffAt ℝ ∞ (fun z : E3 × ℝ => segHalf m (segDir (collarSlope z.2))) z :=
    ContDiffAt.comp (g := segHalf m) z (contDiffAt_segHalf he) hD
  exact h1.add (h2.mul h0)

/-- The coordinates of the spun segments depend smoothly on the parameters. -/
theorem contDiffAt_collarCoord {z : E3 × ℝ}
    (hpos : segFactor m (collarDist m z, segDir (collarSlope z.2)) ≠ 0) :
    ContDiffAt ℝ ∞ (collarCoord m) z := by
  have hD : ContDiffAt ℝ ∞ (fun z : E3 × ℝ => segDir (collarSlope z.2)) z :=
    (contDiff_segDir.comp (contDiff_collarSlope.comp contDiff_snd)).contDiffAt
  have he : ‖segDir (collarSlope z.2)‖ = 1 := norm_segDir _
  have hS := (contDiff_collarDist m).contDiffAt (x := z)
  have hH : ContDiffAt ℝ ∞ (fun z : E3 × ℝ => segHalf m (segDir (collarSlope z.2))) z :=
    ContDiffAt.comp (g := segHalf m) z (contDiffAt_segHalf he) hD
  have hF : ContDiffAt ℝ ∞
      (fun z : E3 × ℝ => segFactor m (collarDist m z, segDir (collarSlope z.2))) z :=
    ContDiffAt.comp (g := segFactor m) z (contDiffAt_segFactor he _) (hS.prodMk hD)
  have hw : ContDiffAt ℝ ∞ (fun z : E3 × ℝ => (!₂[z.1 1, z.1 2] : Plane)) z := by
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    exacts [((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_fst).contDiffAt,
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst).contDiffAt]
  exact (contDiffAt_const.add (hS.smul hD)).prodMk ((hH.mul (hF.sqrt hpos)).smul hw)

/-- The spun segments depend smoothly on the parameters. -/
theorem contMDiff_collarBase (m : ℕ) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (collarBase m) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hin : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3 × ℝ) ∞
      fun z : S2 × ℝ => ((z.1 : E3), z.2) :=
    (contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd
  refine (isDefining_step m).contMDiff_of_comp_val fun z => ?_
  exact ContMDiffAt.comp (g := collarCoord m) z
    (contDiffAt_collarCoord (segFactor_collar_pos z.1 z.2).ne').contMDiffAt (hin z)

/-- The parameters depend smoothly on the point. -/
theorem contMDiffAt_collarInv {y : (isDefining_step m).Carrier} (hy : y ∈ collarTarget m) :
    ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (collarInv m) y := by
  obtain ⟨he, he0, -, hV, h3, hb⟩ := collarTarget_facts hy
  set q₀ : Ambient := (isDefining_step m).val y
  have hs0 : q₀.1 - stepCentre m 0 ≠ 0 :=
    norm_ne_zero_iff.1 (lt_of_lt_of_le (stepRadius_pos m) (stepRadius_le_norm_sub y)).ne'
  have hQ : ContDiffAt ℝ ∞ (fun q : Ambient => q.1 - stepCentre m 0) q₀ :=
    contDiffAt_fst.sub contDiffAt_const
  have hS : ContDiffAt ℝ ∞ (fun q : Ambient => ‖q.1 - stepCentre m 0‖) q₀ := hQ.norm ℝ hs0
  have hD : ContDiffAt ℝ ∞ (collarDirection m) q₀ :=
    (hS.inv (norm_ne_zero_iff.2 hs0)).smul hQ
  have hDi : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun q => collarDirection m q i) q₀ := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp q₀ hD
  have hH : ContDiffAt ℝ ∞ (fun q => segHalf m (collarDirection m q)) q₀ :=
    ContDiffAt.comp (g := segHalf m) q₀ (contDiffAt_segHalf he) hD
  have hF : ContDiffAt ℝ ∞
      (fun q => segFactor m (‖q.1 - stepCentre m 0‖, collarDirection m q)) q₀ :=
    ContDiffAt.comp (g := segFactor m) q₀ (contDiffAt_segFactor he _) (hS.prodMk hD)
  have hfac := (hH.mul (hF.sqrt h3.ne')).inv
    (mul_ne_zero (segHalf_pos he).ne' (Real.sqrt_pos.2 h3).ne')
  have hw : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun q : Ambient => q.2 i) q₀ := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffAt
  have hV' : ContDiffAt ℝ ∞ (collarSphere m) q₀ := by
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    exacts [(hS.sub (ContDiffAt.comp (g := segMid m) q₀ (contDiffAt_segMid he) hD)).div hH
        (segHalf_pos he).ne',
      hfac.mul (hw 0), hfac.mul (hw 1)]
  have hU : ContDiffAt ℝ ∞ (collarHeight m) q₀ :=
    contDiffAt_const.mul ((hDi 1).div (contDiffAt_const.add (hDi 0)) (by linarith))
  refine ContMDiffAt.prodMk ?_ ?_
  · exact (Manifold.contMDiffAt_sphereRetraction
      (norm_ne_zero_iff.1 (by rw [hV]; norm_num))).comp y
        (ContMDiffAt.comp (g := collarSphere m) y hV'.contMDiffAt
          ((isDefining_step m).contMDiff_val y))
  · exact (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
      (isOpen_ball.mem_nhds hb)).contMDiffAt.comp y (ContMDiffAt.comp (g := collarHeight m) y
        hU.contMDiffAt ((isDefining_step m).contMDiff_val y))

/-- **The spun segments form a collared sphere.** -/
theorem isSphereChart_collarBase (m : ℕ) : IsSphereChart (collarBase m) := by
  have hTo : IsOpen (collarTarget m) := by
    have hc : Continuous fun y : (isDefining_step m).Carrier => ((isDefining_step m).val y).1 :=
      continuous_fst.comp (isDefining_step m).isEmbedding_val.continuous
    exact isOpen_lt (continuous_const.mul (hc.sub continuous_const).norm)
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hc).sub continuous_const)
  let Ψ : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (S2 × ℝ) (isDefining_step m).Carrier ∞ :=
    { toFun := collarBase m
      invFun := collarInv m
      source := univ
      target := collarTarget m
      map_source' := fun z _ => collarBase_mem z
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => collarInv_collarBase z
      right_inv' := fun _ hy => collarBase_collarInv hy
      open_source := isOpen_univ
      open_target := hTo
      contMDiffOn_toFun := (contMDiff_collarBase m).contMDiffOn
      contMDiffOn_invFun := fun y hy => (contMDiffAt_collarInv hy).contMDiffWithinAt }
  exact ⟨fun z => ⟨Ψ, mem_univ z, fun _ _ => rfl⟩,
    fun z w e => by rw [← collarInv_collarBase (m := m) z, ← collarInv_collarBase (m := m) w, e]⟩

/-- The height of a point of the spun segments. -/
theorem collarBase_height (v : S2) (t : ℝ) :
    ∃ a : ℝ, 0 < a ∧
      ((isDefining_step m).val (collarBase m (v, t))).1 1 = a * collarSlope t := by
  refine ⟨collarDist m ((v : E3), t) * (2 / (1 + collarSlope t ^ 2)), ?_, ?_⟩
  · have := collarDist_pos (m := m) v t
    positivity
  · show (collarCoord m ((v : E3), t)).1 1 = _
    simp [collarCoord, segDir]
    ring

/-- **The collared sphere of the configuration**, with its band, its sides and its symmetries. -/
theorem exists_collar_step (m : ℕ) :
    ∃ c : S2 × ℝ → (isDefining_step m).Carrier, IsSphereChart c ∧
      core c = {y | ((isDefining_step m).val y).1 ∈ slit m} ∧
      (∀ y, 1 / 2 - 3 / 5 * stepRadius m ≤ ((isDefining_step m).val y).1 0 →
        |((isDefining_step m).val y).1 1| ≤ 5 * stepRadius m * ((isDefining_step m).val y).1 0 →
        y ∈ c '' univ ×ˢ Ioo (-1) 1) ∧
      (∀ v t, (0 < ((isDefining_step m).val (c (v, t))).1 1 ↔ 0 < t) ∧
        (((isDefining_step m).val (c (v, t))).1 1 = 0 ↔ t = 0)) ∧
      (∀ v t, (isDefining_step m).val (c (v, -t)) =
        (flipY ((isDefining_step m).val (c (v, t))).1, ((isDefining_step m).val (c (v, t))).2)) ∧
      ∀ v t, (isDefining_step m).val (c (flipSphere v, t)) =
        (((isDefining_step m).val (c (v, t))).1,
          flipY ((isDefining_step m).val (c (v, t))).2) := by
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  set hf := isDefining_step m
  have hchart := isSphereChart_collarBase m
  set Z : Set hf.Carrier := {y | 1 / 2 - 3 / 5 * stepRadius m ≤ (hf.val y).1 0 ∧
    |(hf.val y).1 1| ≤ 5 * stepRadius m * (hf.val y).1 0}
  have hc : ∀ i : Fin 2, Continuous fun q : Plane => q i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hZc : IsClosed Z := ((isClosed_le continuous_const (hc 0)).inter
    (isClosed_le (hc 1).abs (continuous_const.mul (hc 0)))).preimage
      (continuous_fst.comp hf.isEmbedding_val.continuous)
  have hZr : Z ⊆ range (collarBase m) := fun y hy => by
    refine ⟨collarInv m y, collarBase_collarInv ?_⟩
    have h1 := stepRadius_le_norm_sub y
    show -(21 / 29) * ‖(hf.val y).1 - stepCentre m 0‖ < (hf.val y).1 0 - 1 / 2
    nlinarith [hy.1]
  obtain ⟨R, hR⟩ := ((hchart.isOpenEmbedding.isInducing.isCompact_preimage' hZc.isCompact
    hZr).image continuous_snd).isBounded.subset_closedBall 0
  set k : ℝ := max R 0 + 1 with hk
  have hk0 : 0 < k := by positivity
  let θ := lineReparam k 0 hk0.ne'
  have hval : ∀ v t, (collarBase m ∘ θ) (v, t) = collarBase m (v, k * t) := fun v t => by
    simp [θ]
  have hsign : ∀ v t, (0 < (hf.val ((collarBase m ∘ θ) (v, t))).1 1 ↔ 0 < t) ∧
      ((hf.val ((collarBase m ∘ θ) (v, t))).1 1 = 0 ↔ t = 0) := fun v t => by
    obtain ⟨a, ha, e⟩ := collarBase_height (m := m) v (k * t)
    rw [hval, e, mul_pos_iff_of_pos_left ha, collarSlope_pos_iff, mul_pos_iff_of_pos_left hk0,
      mul_eq_zero, or_iff_right ha.ne', collarSlope_eq_zero_iff, mul_eq_zero, or_iff_right hk0.ne']
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hmem : ∀ y ∈ Z, ∃ v t, |t| < 1 ∧ (collarBase m ∘ θ) (v, t) = y := fun y hy => by
    obtain ⟨⟨v, t⟩, hvt⟩ := hZr hy
    have htR : |t| ≤ R := by
      have h1 : (v, t) ∈ collarBase m ⁻¹' Z := by
        show collarBase m (v, t) ∈ Z
        rwa [hvt]
      simpa using hR ⟨(v, t), h1, rfl⟩
    refine ⟨v, t / k, ?_, by rw [hval, mul_div_cancel₀ _ hk0.ne', hvt]⟩
    rw [abs_div, abs_of_pos hk0, div_lt_one hk0, hk]
    linarith [le_max_left R 0]
  refine ⟨collarBase m ∘ θ, hchart.comp_reparam θ, ?_, fun y h0 h1 => ?_, hsign,
    fun v t => ?_, fun v t => ?_⟩
  · ext y
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨h1, h2⟩ := collarDist_bounds (m := m) v 0
      have h0 : (hf.val ((collarBase m ∘ θ) (v, 0))).1 0 =
          1 / 2 + collarDist m ((v : E3), 0) := by
        rw [hval, mul_zero]
        show (collarCoord m ((v : E3), 0)).1 0 = _
        simp [collarCoord, segDir, collarSlope]
      refine ⟨(hsign v 0).2.2 rfl, ?_, ?_⟩ <;> rw [h0]
      · linarith
      · simp only [segMid, segHalf, segRoot, segDir, collarSlope] at h2
        norm_num at h2
        linarith
    · rintro ⟨hy1, hy0, -⟩
      obtain ⟨v, t, -, rfl⟩ := hmem y ⟨by linarith, by rw [hy1, abs_zero]; nlinarith⟩
      exact ⟨v, by rw [(hsign v t).2.1 hy1]⟩
  · obtain ⟨v, t, ht, hvt⟩ := hmem y ⟨h0, h1⟩
    exact ⟨(v, t), ⟨mem_univ _, abs_lt.1 ht⟩, hvt⟩
  · rw [hval, hval, mul_neg]
    set τ := k * t
    show collarCoord m ((v : E3), -τ) =
      (flipY (collarCoord m ((v : E3), τ)).1, (collarCoord m ((v : E3), τ)).2)
    have hds : collarDist m ((v : E3), -τ) = collarDist m ((v : E3), τ) := by
      simp only [collarDist, collarSlope_neg, segDir_neg, segHalf_flipY, segMid_flipY]
    simp only [collarCoord, hds, collarSlope_neg, segDir_neg, segHalf_flipY, segFactor_flipY,
      map_add, map_smul, flipY_stepCentre_zero]
  · rw [hval, hval]
    set τ := k * t
    show collarCoord m ((flipSphere v : E3), τ) =
      ((collarCoord m ((v : E3), τ)).1, flipY (collarCoord m ((v : E3), τ)).2)
    simp only [collarCoord, collarDist, coe_flipSphere, Matrix.cons_val_zero, map_smul]
    congr 1

end HandleCalculus
