/-
The surfaces of the edges of a cube of resolutions with one ball in Euclidean 3-space.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Piece
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The surfaces of the edges

Inside the unit ball of `ℝ³` the surface from the link `j` to the link `j - 1` is the collared
saddle turned by `Knot.saddleTurn j`.  Near the sphere all of them are the four rays through the
vertices, so they continue by one set outside: the image of the arcs of the link `2` under the
inversion in the sphere.

## Main definitions and results

* `InstantonFloer.CubeExample.exampleSet`, `exampleSurface`: the links as sets and the completed
  surfaces in `ℝ × ℝ³`, time first.
* `InstantonFloer.CubeExample.mem_exampleSurface_of_le`, `mem_exampleSurface_of_ge`: before `1/8`
  the surface is the product of the link `j`, after `7/8` that of the link `j - 1`.
* `InstantonFloer.CubeExample.exists_equation_exampleSurface`: near each of its points it is the
  regular zero set of a smooth map.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace InstantonFloer.CubeExample

/-- The rays from the origin through the four vertices. -/
def IsRayPoint (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  p 1 ^ 2 = p 0 ^ 2 ∧ p 2 ^ 2 = p 0 ^ 2 ∧ 0 ≤ p 0 * p 1 * p 2

/-- A positive multiple of a point lies on a ray exactly when the point does. -/
theorem isRayPoint_smul {c : ℝ} (hc : 0 < c) (p : EuclideanSpace ℝ (Fin 3)) :
    IsRayPoint (c • p) ↔ IsRayPoint p := by
  have h2 : c ^ 2 ≠ 0 := by positivity
  have h3 : c * p 0 * (c * p 1) * (c * p 2) = c ^ 3 * (p 0 * p 1 * p 2) := by ring
  simp only [IsRayPoint, PiLp.smul_apply, smul_eq_mul, mul_pow]
  rw [mul_right_inj' h2, mul_right_inj' h2, h3,
    mul_nonneg_iff_of_pos_left (pow_pos hc 3)]

/-- The turns of the ball permute the rays. -/
theorem isRayPoint_saddleTurn (j : ZMod 3) (p : EuclideanSpace ℝ (Fin 3)) :
    IsRayPoint (Knot.saddleTurn j p) ↔ IsRayPoint p := by
  have one : ∀ q, IsRayPoint (Knot.thirdTurn q) ↔ IsRayPoint q := fun q => by
    rw [Knot.thirdTurn_apply]
    have e : q 1 * q 2 * q 0 = q 0 * q 1 * q 2 := by ring
    constructor <;> rintro ⟨h1, h2, h3⟩ <;>
      simp_all [IsRayPoint]
  fin_cases j
  · exact (one _).trans (one p)
  · exact one p
  · rfl

/-- The saddle equations turned to the link `j`. -/
def turnEquation (j : ZMod 3) (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ballEquation (x.1, (Knot.saddleTurn j).symm x.2)

/-- The inversion in the unit sphere. -/
def invPoint (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := (‖p‖ ^ 2)⁻¹ • p

/-- The norm of an inverted point. -/
theorem norm_invPoint {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) : ‖invPoint p‖ = ‖p‖⁻¹ := by
  rw [invPoint, norm_smul, Real.norm_of_nonneg (by positivity)]
  have := norm_ne_zero_iff.2 hp
  field_simp

/-- The inversion is an involution. -/
theorem invPoint_invPoint {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    invPoint (invPoint p) = p := by
  rw [invPoint, norm_invPoint hp, invPoint, smul_smul]
  have := norm_ne_zero_iff.2 hp
  rw [inv_pow, inv_inv, mul_inv_cancel₀ (pow_ne_zero 2 this), one_smul]

/-- The inversion is smooth off the origin. -/
theorem contDiffAt_invPoint {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ invPoint p :=
  (((contDiffAt_id.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hp))).smul contDiffAt_id)

/-- The inner arcs of the link `2`. -/
def innerArcs : Set (EuclideanSpace ℝ (Fin 3)) := {p | ‖p‖ ≤ 1 ∧ ballEquation (0, p) = 0}

/-- The arcs that all the links share outside the ball. -/
def outerArcs : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 1 ≤ ‖p‖ ∧ ballEquation (0, invPoint p) = 0}

/-- The link `j` as a set. -/
def exampleSet (j : ZMod 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Knot.saddleTurn j '' innerArcs ∪ outerArcs

/-- The completed surface from the link `j` to the link `j - 1`, time first. -/
def exampleSurface (j : ZMod 3) : Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x.2‖ ≤ 1 ∧ turnEquation j x = 0} ∪ univ ×ˢ outerArcs

/-- In the band near the sphere the zero set is the rays. -/
theorem ballEquation_eq_zero_iff_ray {t : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : 7 / 8 ≤ ‖p‖ ^ 2) : ballEquation (t, p) = 0 ↔ IsRayPoint p := by
  have hq : radSq (√3 • p) + (√3 • p) 1 ^ 2 = 3 * ‖p‖ ^ 2 := by
    rw [← norm_sq_eq_radSq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [ballEquation, saddleEquation_eq_zero]
  have ray : IsRayPoint p ↔ (√3 • p) 2 ^ 2 = (√3 • p) 0 ^ 2 ∧ (√3 • p) 1 ^ 2 = (√3 • p) 0 ^ 2 ∧
      0 ≤ (√3 • p) 0 * (√3 • p) 1 * (√3 • p) 2 := by
    rw [← isRayPoint_smul (by positivity : (0 : ℝ) < √3) p, IsRayPoint]
    tauto
  rw [ray]
  rcases le_or_gt (7 / 4) (radSq (√3 • p)) with h74 | h74
  · exact zero_of_seven_fourths_le h74
  · refine iff_of_false (fun hz => ?_) fun ⟨h2, h1, _⟩ => ?_
    · have := sq_one_le_of_plane hz.1
      linarith
    · unfold radSq at h74 hq
      linarith

/-- The same for a turned equation. -/
theorem turnEquation_eq_zero_iff_ray (j : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)}
    (h : 7 / 8 ≤ ‖x.2‖ ^ 2) : turnEquation j x = 0 ↔ IsRayPoint x.2 := by
  rw [turnEquation, ballEquation_eq_zero_iff_ray (by rwa [LinearIsometryEquiv.norm_map]),
    ← isRayPoint_saddleTurn j, LinearIsometryEquiv.apply_symm_apply]

/-- The inverted equation in the band. -/
theorem invEquation_eq_zero_iff_ray {t : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0)
    (h : ‖p‖ ^ 2 ≤ 8 / 7) : ballEquation (t, invPoint p) = 0 ↔ IsRayPoint p := by
  have hn : 0 < ‖p‖ ^ 2 := pow_pos (norm_pos_iff.2 hp) 2
  rw [ballEquation_eq_zero_iff_ray (p := invPoint p), invPoint, isRayPoint_smul (inv_pos.2 hn)]
  rw [norm_invPoint hp, inv_pow, le_inv_comm₀ (by norm_num) hn]
  linarith

/-! ### The two ends -/

/-- With the time `-1` the zero set is `a² - b² = φ`, `|y| = |b|`, with the sign of `a b`. -/
theorem saddleEquation_eq_zero_iff_first {t : ℝ} (ht : t ≤ 1 / 8)
    (q : EuclideanSpace ℝ (Fin 3)) :
    saddleEquation (t, q) = 0 ↔ q 0 ^ 2 - q 2 ^ 2 = bend (2 - radSq q) ∧ q 1 ^ 2 = q 2 ^ 2 ∧
      0 ≤ q 0 * q 1 * q 2 := by
  have hd := shear_radicand_pos (radSq_nonneg q)
  have hμ := shear_pos (radSq_nonneg q)
  have hμ2 : shear (radSq q) ^ 2 * (radSq q + bend (2 - radSq q)) = 2 := by
    rw [shear_sq (radSq_nonneg q), div_mul_cancel₀]
    linarith
  rw [saddleEquation_eq_zero, planeEquation, levelEquation, saddleTime_of_le ht]
  have hs : radSq q = q 0 ^ 2 + q 2 ^ 2 := rfl
  constructor
  · rintro ⟨hy, hl⟩
    have ha : q 0 ^ 2 * shear (radSq q) ^ 2 = 1 := by
      linear_combination hμ2 / 2 - shear (radSq q) ^ 2 / 2 * hl - shear (radSq q) ^ 2 / 2 * hs
    have hy' : q 1 = q 0 * q 2 * shear (radSq q) := by linarith
    refine ⟨by linarith, ?_, ?_⟩
    · rw [hy']
      linear_combination q 2 ^ 2 * ha
    · rw [hy']
      nlinarith [mul_nonneg (sq_nonneg (q 0 * q 2)) hμ.le]
  · rintro ⟨hl, hy, hp⟩
    have ha : q 0 ^ 2 * shear (radSq q) ^ 2 = 1 := by
      linear_combination hμ2 / 2 + shear (radSq q) ^ 2 / 2 * hl - shear (radSq q) ^ 2 / 2 * hs
    refine ⟨?_, by linarith⟩
    have h2 : (q 0 * q 2 * shear (radSq q)) ^ 2 = q 1 ^ 2 := by
      rw [hy]
      linear_combination q 2 ^ 2 * ha
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · linarith
    · have h5 : (q 0 * q 2) ^ 2 * shear (radSq q) ≤ 0 := by nlinarith
      have h6 : q 0 * q 2 = 0 := by
        by_contra hne
        have : 0 < (q 0 * q 2) ^ 2 * shear (radSq q) := by positivity
        linarith
      rw [h6, zero_mul] at h3 ⊢
      linarith

/-- With the time `1` the zero set is `b² - a² = φ`, `|y| = |a|`, with the sign of `a b`. -/
theorem saddleEquation_eq_zero_iff_last {t : ℝ} (ht : 7 / 8 ≤ t)
    (q : EuclideanSpace ℝ (Fin 3)) :
    saddleEquation (t, q) = 0 ↔ q 2 ^ 2 - q 0 ^ 2 = bend (2 - radSq q) ∧ q 1 ^ 2 = q 0 ^ 2 ∧
      0 ≤ q 0 * q 1 * q 2 := by
  set q' : EuclideanSpace ℝ (Fin 3) := !₂[q 2, q 1, q 0] with hq'
  have e : saddleEquation (t, q) = 0 ↔ saddleEquation (0, q') = 0 := by
    rw [saddleEquation_eq_zero, saddleEquation_eq_zero, planeEquation, planeEquation,
      levelEquation, levelEquation, saddleTime_of_ge ht, saddleTime_of_le (by norm_num)]
    simp only [hq', radSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_comm]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e, saddleEquation_eq_zero_iff_first (by norm_num)]
  simp only [hq', radSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_comm]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by nlinarith⟩

/-- The inner arcs of the link `2` are those of all times up to `1/8`. -/
theorem ballEquation_of_le {t : ℝ} (ht : t ≤ 1 / 8) (p : EuclideanSpace ℝ (Fin 3)) :
    ballEquation (t, p) = ballEquation (0, p) := by
  rw [ballEquation, ballEquation, saddleEquation, saddleEquation, levelEquation, levelEquation,
    saddleTime_of_le ht, saddleTime_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)]

/-- From `7/8` on the arcs are the turned inner arcs of the link `2`. -/
theorem ballEquation_of_ge {t : ℝ} (ht : 7 / 8 ≤ t) (p : EuclideanSpace ℝ (Fin 3)) :
    ballEquation (t, p) = 0 ↔ ballEquation (0, Knot.thirdTurn.symm p) = 0 := by
  rw [ballEquation, ballEquation, saddleEquation_eq_zero_iff_last ht,
    saddleEquation_eq_zero_iff_first (by norm_num), Knot.thirdTurn_symm_apply]
  simp only [radSq, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by rw [show 2 - (3 * p 2 ^ 2 + 3 * p 1 ^ 2) = 2 - (3 * p 0 ^ 2 + 3 * p 2 ^ 2) by
      linarith]; linarith, by linarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by rw [show 2 - (3 * p 0 ^ 2 + 3 * p 2 ^ 2) = 2 - (3 * p 2 ^ 2 + 3 * p 1 ^ 2) by
      linarith]; linarith, by linarith, by nlinarith⟩

/-- A turn after a third of a turn is the next turn. -/
theorem saddleTurn_thirdTurn (j : ZMod 3) (p : EuclideanSpace ℝ (Fin 3)) :
    Knot.saddleTurn j (Knot.thirdTurn p) = Knot.saddleTurn (j - 1) p := by
  fin_cases j
  · show Knot.thirdTurn (Knot.thirdTurn (Knot.thirdTurn p)) = p
    simp only [Knot.thirdTurn_apply]
    ext k
    fin_cases k <;> simp
  · rfl
  · rfl

/-- The inner part of a link. -/
theorem mem_image_innerArcs (j : ZMod 3) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ Knot.saddleTurn j '' innerArcs ↔
      ‖p‖ ≤ 1 ∧ ballEquation (0, (Knot.saddleTurn j).symm p) = 0 := by
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    simp [h1, h2]
  · rintro ⟨h1, h2⟩
    exact ⟨_, ⟨by rwa [LinearIsometryEquiv.norm_map], h2⟩,
      LinearIsometryEquiv.apply_symm_apply _ _⟩

/-- Up to the time `1/8` the surface is the product of the link `j`. -/
theorem mem_exampleSurface_of_le (j : ZMod 3) {t : ℝ} (ht : t ≤ 1 / 8)
    (p : EuclideanSpace ℝ (Fin 3)) : (t, p) ∈ exampleSurface j ↔ p ∈ exampleSet j := by
  simp only [exampleSurface, exampleSet, mem_union, mem_ofPred_eq, mem_prod, mem_univ, true_and,
    turnEquation, ballEquation_of_le ht, mem_image_innerArcs]

/-- From the time `7/8` on the surface is the product of the link `j - 1`. -/
theorem mem_exampleSurface_of_ge (j : ZMod 3) {t : ℝ} (ht : 7 / 8 ≤ t)
    (p : EuclideanSpace ℝ (Fin 3)) : (t, p) ∈ exampleSurface j ↔ p ∈ exampleSet (j - 1) := by
  simp only [exampleSurface, exampleSet, mem_union, mem_ofPred_eq, mem_prod, mem_univ, true_and,
    turnEquation, mem_image_innerArcs, ballEquation_of_ge ht]
  have e : Knot.thirdTurn.symm ((Knot.saddleTurn j).symm p) =
      (Knot.saddleTurn (j - 1)).symm p := by
    apply (Knot.saddleTurn (j - 1)).injective
    rw [← saddleTurn_thirdTurn]
    simp
  rw [e]

/-! ### The local equations -/

/-- Over `‖p‖² < 8/7` the surface is the zero set of the turned equation. -/
theorem mem_exampleSurface_iff_inner (j : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)}
    (h : ‖x.2‖ ^ 2 < 8 / 7) : x ∈ exampleSurface j ↔ turnEquation j x = 0 := by
  rcases le_or_gt ‖x.2‖ 1 with h1 | h1
  · constructor
    · rintro (⟨-, h2⟩ | ⟨-, hp, h2⟩)
      · exact h2
      · have hne : x.2 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hp; linarith
        rw [invEquation_eq_zero_iff_ray hne h.le] at h2
        exact (turnEquation_eq_zero_iff_ray j (by nlinarith)).2 h2
    · exact fun h2 => Or.inl ⟨h1, h2⟩
  · have hne : x.2 ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; linarith
    rw [turnEquation_eq_zero_iff_ray j (by nlinarith),
      ← invEquation_eq_zero_iff_ray (t := 0) hne h.le]
    exact ⟨fun hx => hx.elim (fun h2 => absurd h2.1 h1.not_ge) fun h2 => h2.2.2,
      fun h2 => Or.inr ⟨mem_univ _, h1.le, h2⟩⟩

/-- Over `7/8 < ‖p‖²` the surface is the zero set of the inverted equation. -/
theorem mem_exampleSurface_iff_outer (j : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)}
    (h : 7 / 8 < ‖x.2‖ ^ 2) : x ∈ exampleSurface j ↔ ballEquation (0, invPoint x.2) = 0 := by
  have hne : x.2 ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
  rcases le_or_gt ‖x.2‖ 1 with h1 | h1
  · rw [invEquation_eq_zero_iff_ray hne (by nlinarith [norm_nonneg x.2]),
      ← turnEquation_eq_zero_iff_ray j h.le, mem_exampleSurface_iff_inner j
        (by nlinarith [norm_nonneg x.2])]
  · exact ⟨fun hx => hx.elim (fun h2 => absurd h2.1 h1.not_ge) fun h2 => h2.2.2,
      fun h2 => Or.inr ⟨mem_univ _, h1.le, h2⟩⟩

/-- The equations in the ball are smooth. -/
theorem contDiff_ballEquation : ContDiff ℝ ∞ ballEquation :=
  contDiff_saddleEquation.comp (contDiff_fst.prodMk (contDiff_snd.const_smul (√3)))

/-- The equations in the ball are regular. -/
theorem surjective_fderiv_ballEquation {x : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hx : ballEquation x = 0) : Function.Surjective (fderiv ℝ ballEquation x) := by
  intro c
  obtain ⟨⟨r, v⟩, hv⟩ := surjective_fderiv_saddleEquation (x := (x.1, √3 • x.2)) hx c
  refine ⟨(r, (√3)⁻¹ • v), ?_⟩
  have hl : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin 3) => (y.1, √3 • y.2))
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod
        (√3 • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) x :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_smul (√3))
  have h : HasFDerivAt ballEquation _ x :=
    ((contDiff_saddleEquation.differentiable (by simp) _).hasFDerivAt).comp x hl
  rw [h.fderiv, ← hv]
  simp [smul_smul]

/-- The turned equations are smooth. -/
theorem contDiff_turnEquation (j : ZMod 3) : ContDiff ℝ ∞ (turnEquation j) :=
  contDiff_ballEquation.comp (contDiff_fst.prodMk
    ((Knot.saddleTurn j).symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd))

/-- The turned equations are regular. -/
theorem surjective_fderiv_turnEquation (j : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hx : turnEquation j x = 0) : Function.Surjective (fderiv ℝ (turnEquation j) x) := by
  intro c
  obtain ⟨⟨r, v⟩, hv⟩ := surjective_fderiv_ballEquation
    (x := (x.1, (Knot.saddleTurn j).symm x.2)) hx c
  refine ⟨(r, Knot.saddleTurn j v), ?_⟩
  have hl : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin 3) =>
        (y.1, (Knot.saddleTurn j).symm y.2))
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod
        (((Knot.saddleTurn j).symm.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))))) x :=
    hasFDerivAt_fst.prodMk
      ((Knot.saddleTurn j).symm.toContinuousLinearEquiv.hasFDerivAt.comp x hasFDerivAt_snd)
  have h : HasFDerivAt (turnEquation j) _ x :=
    ((contDiff_ballEquation.differentiable (by simp) _).hasFDerivAt).comp x hl
  rw [h.fderiv, ← hv]
  simp

/-- The inverted equation is regular: its differential is onto already on the space directions. -/
theorem surjective_fderiv_invEquation {x : ℝ × EuclideanSpace ℝ (Fin 3)} (hne : x.2 ≠ 0)
    (hx : ballEquation (0, invPoint x.2) = 0) :
    Function.Surjective
      (fderiv ℝ (fun y : ℝ × EuclideanSpace ℝ (Fin 3) => ballEquation (0, invPoint y.2)) x) := by
  set q := invPoint x.2 with hq
  have hqne : q ≠ 0 := fun h0 => hne (by rw [← invPoint_invPoint hne, ← hq, h0]; simp [invPoint])
  set g : EuclideanSpace ℝ (Fin 3) → ℂ := fun p => ballEquation (0, invPoint p) with hg
  have hd : DifferentiableAt ℝ g x.2 :=
    ((contDiff_ballEquation.comp (contDiff_const.prodMk contDiff_id
      (f := fun _ => (0 : ℝ)))).contDiffAt.comp x.2 (contDiffAt_invPoint hne)).differentiableAt
      (by simp)
  -- the equation in space is `g` after the inversion
  have hi := ((contDiffAt_invPoint hqne).differentiableAt (by simp)).hasFDerivAt
  have hgq : HasFDerivAt (fun p => g (invPoint p))
      ((fderiv ℝ g x.2).comp (fderiv ℝ invPoint q)) q := by
    refine HasFDerivAt.comp (g := g) q ?_ hi
    rw [hq, invPoint_invPoint hne]
    exact hd.hasFDerivAt
  have he : (fun p => ballEquation (0, p)) =ᶠ[𝓝 q] fun p => g (invPoint p) := by
    filter_upwards [isOpen_ne.mem_nhds hqne] with p hp
    rw [hg]
    dsimp only
    rw [invPoint_invPoint hp]
  have hsp : HasFDerivAt (fun p => ballEquation (0, p))
      ((fderiv ℝ ballEquation (0, q)).comp (ContinuousLinearMap.inr ℝ ℝ _)) q :=
    (contDiff_ballEquation.differentiable (by simp) (0, q)).hasFDerivAt.comp q
      (hasFDerivAt_prodMk_right 0 q)
  have hcomp := (hgq.congr_of_eventuallyEq he).unique hsp
  -- the time direction is killed
  have h0 : fderiv ℝ ballEquation (0, q) (1, 0) = 0 := by
    have h1 := (contDiff_ballEquation.differentiable (by simp) (0, q)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q))
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (ballEquation (0, q))).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)] with r hr
          exact ballEquation_of_le (le_of_lt hr) q))
  intro c
  obtain ⟨⟨r, v⟩, hv⟩ := surjective_fderiv_ballEquation hx c
  refine ⟨(0, fderiv ℝ invPoint q v), ?_⟩
  have h : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin 3) => g y.2) _ x :=
    hd.hasFDerivAt.comp x hasFDerivAt_snd
  rw [show (fun y : ℝ × EuclideanSpace ℝ (Fin 3) => ballEquation (0, invPoint y.2)) =
    fun y => g y.2 from rfl, h.fderiv, ← hv,
    show ((r, v) : ℝ × EuclideanSpace ℝ (Fin 3)) = r • (1, 0) + (0, v) by simp, map_add,
    map_smul, h0, smul_zero, zero_add]
  simpa using congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => L v) hcomp

/-- **The surface is a regular zero set.** -/
theorem exists_equation_exampleSurface (j : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ exampleSurface j) :
    ∃ (U : Set (ℝ × EuclideanSpace ℝ (Fin 3))) (F : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ),
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ F U ∧ (∀ y ∈ U, y ∈ exampleSurface j ↔ F y = 0) ∧
        Function.Surjective (fderiv ℝ F x) := by
  rcases lt_or_ge (‖x.2‖ ^ 2) (8 / 7) with h | h
  · exact ⟨{y | ‖y.2‖ ^ 2 < 8 / 7}, turnEquation j, isOpen_lt (by fun_prop) continuous_const, h,
      (contDiff_turnEquation j).contDiffOn, fun y hy => mem_exampleSurface_iff_inner j hy,
      surjective_fderiv_turnEquation j ((mem_exampleSurface_iff_inner j h).1 hx)⟩
  · have h' : 7 / 8 < ‖x.2‖ ^ 2 := by linarith
    refine ⟨{y | 7 / 8 < ‖y.2‖ ^ 2}, fun y => ballEquation (0, invPoint y.2),
      isOpen_lt continuous_const (by fun_prop), h', fun y hy => ?_,
      fun y hy => mem_exampleSurface_iff_outer j hy,
      surjective_fderiv_invEquation (fun h0 => by rw [h0, norm_zero] at h'; linarith)
        ((mem_exampleSurface_iff_outer j h').1 hx)⟩
    have hne : y.2 ≠ 0 := fun h0 => by
      rw [mem_ofPred_eq, h0, norm_zero] at hy
      linarith
    exact (contDiff_ballEquation.contDiffAt.comp y (contDiffAt_const.prodMk
      ((contDiffAt_invPoint hne).comp y contDiffAt_snd))).contDiffWithinAt

end InstantonFloer.CubeExample
