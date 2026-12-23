/-
Two copies of the 3-sphere, joined by a tube into one.
-/
import Canon.Lemmas.Knot.BorromeanSplitUnion
import Canon.Lemmas.Knot.SphereRotation
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.Knot.StereoIsotopy
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold.Surgery.TwoLines
import Canon.Manifold.Surgery

/-!
# The 3-sphere as a sum of two 3-spheres

The square of unit quaternions carries each of the two open hemispheres of the 3-sphere onto the
3-sphere without a point. So the 3-sphere is the result of surgery on two copies of itself along a
framed 0-sphere with one ball in each copy. Great circles through the centres of the balls are
joined into one great circle.

## Main definitions

* `Knot.SphereSum.zeroSphere`: the framed 0-sphere in two copies of the 3-sphere.
* `Knot.SphereSum.tube`: the tube about the equator of the 3-sphere.
* `Knot.SphereSum.cut`: the identification off the equator, by the square of quaternions.
* `Knot.SphereSum.poleCircle`, `Knot.SphereSum.poleCircles`: the great circles.

## Main results

* `Knot.SphereSum.cut_tube`, `Knot.SphereSum.cut_image`, `Knot.SphereSum.isLocalDiffeomorphOn_cut`:
  these maps form a surgery.
* `Knot.SphereSum.carrier_poleCircle_eq_closure`: the great circles are joined.
-/

open scoped Manifold ContDiff Topology
open Metric Set Module

noncomputable section

namespace Knot.SphereSum

/-- The square of the quaternion with real part `y 3` and imaginary part `(y 0, y 1, y 2)`. -/
def squareVec (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[2 * y 3 * y 0, 2 * y 3 * y 1, 2 * y 3 * y 2, y 3 ^ 2 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2]

/-- The derivative of the square. -/
def squareDeriv (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := !₂[2 * (y 3 * v 0 + v 3 * y 0), 2 * (y 3 * v 1 + v 3 * y 1),
    2 * (y 3 * v 2 + v 3 * y 2), 2 * (y 3 * v 3 - y 0 * v 0 - y 1 * v 1 - y 2 * v 2)]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a v := by ext i; fin_cases i <;> simp <;> ring

/-- The square of a quaternion has the square of its norm. -/
theorem norm_squareVec (y : EuclideanSpace ℝ (Fin 4)) : ‖squareVec y‖ = ‖y‖ ^ 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq_eq_sum_four, norm_sq_eq_sum_four]
  simp only [squareVec]
  simp
  ring

/-- The square is homogeneous of degree two. -/
theorem squareDeriv_self (y : EuclideanSpace ℝ (Fin 4)) :
    squareDeriv y y = (2 : ℝ) • squareVec y := by
  ext i
  fin_cases i <;> simp [squareDeriv, squareVec] <;> ring

/-- The determinant of the derivative of the square. -/
theorem det_squareDeriv (y : EuclideanSpace ℝ (Fin 4)) :
    LinearMap.det (squareDeriv y) = 16 * y 3 ^ 2 * ‖y‖ ^ 2 := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h := e.det_comp (squareDeriv y) e
  rw [e.det_self, mul_one] at h
  rw [← h, Basis.det_apply, norm_sq_eq_sum_four, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, e, squareDeriv, Basis.toMatrix_apply,
    Fin.succAbove]
  ring

/-- The derivative of the square. -/
theorem hasFDerivAt_squareVec (y : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt squareVec (LinearMap.toContinuousLinearMap (squareDeriv y)) y := by
  have h : ∀ j : Fin 4, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => x j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) y :=
    fun j => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine (((h 3).const_mul 2).mul (h 0)).congr_fderiv ?_
    ext v
    simp [squareDeriv]
    ring
  · refine (((h 3).const_mul 2).mul (h 1)).congr_fderiv ?_
    ext v
    simp [squareDeriv]
    ring
  · refine (((h 3).const_mul 2).mul (h 2)).congr_fderiv ?_
    ext v
    simp [squareDeriv]
    ring
  · refine (((((h 3).pow 2).sub ((h 0).pow 2)).sub ((h 1).pow 2)).sub ((h 2).pow 2)).congr_fderiv ?_
    ext v
    simp [squareDeriv]
    ring

/-- The square of a unit quaternion is a unit quaternion. -/
theorem squareVec_mem_sphere (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    squareVec y ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_squareVec, norm_eq_of_mem_sphere, one_pow]

/-- The square of a unit quaternion. -/
def square (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨squareVec y, squareVec_mem_sphere y⟩

/-- The square is smooth on the 3-sphere. -/
theorem contMDiff_square : ContMDiff (𝓡 3) (𝓡 3) ∞ square := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h1 : ContDiff ℝ ∞ squareVec := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [squareVec] <;> fun_prop
  exact (h1.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere squareVec_mem_sphere

/-- Off the equator the square preserves orientation. -/
theorem preservesAt_square {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0) :
    (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) square y := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := ⟨⟨0, by simp⟩⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) y) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  have hr : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) =
      finrank ℝ (TangentSpace (𝓡 3) y) := Fintype.card_fin _
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) y) :=
    Orientation.someBasis ((Manifold.sphereOrientation 3).toFun y) hr
  have hb : b.orientation = (Manifold.sphereOrientation 3).toFun y :=
    Orientation.someBasis_orientation _ hr
  rw [Manifold.Orientation.preservesAt_sphere_iff_det_pos finrank_euclideanSpace_fin
    ((contMDiff_square y).mdifferentiableAt (by simp)) b hb]
  have h1 := (Manifold.basis_orientation_eq_sphereOrientation_iff 3 y b).1 hb
  set w : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun j =>
    mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      EuclideanSpace ℝ (Fin 4)) y (b (finCongr finrank_euclideanSpace_fin.symm j))
  have hder : ∀ v : TangentSpace (𝓡 3) y,
      (mfderiv (𝓡 3) (𝓡 4) (fun p => (square p : EuclideanSpace ℝ (Fin 4))) y v :
        EuclideanSpace ℝ (Fin 4)) = squareDeriv y (mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) y v) := fun v => by
    have h2 := mfderiv_comp y (hasFDerivAt_squareVec (y : EuclideanSpace ℝ (Fin 4))
      |>.differentiableAt.mdifferentiableAt)
      ((contMDiff_coe_sphere (n := 3) (m := ∞) y).mdifferentiableAt (by simp))
    refine (congrArg (fun L => L v) h2).trans ?_
    simp only [mfderiv_eq_fderiv, (hasFDerivAt_squareVec (y : EuclideanSpace ℝ (Fin 4))).fderiv]
    rfl
  have h3 : (Fin.cons (square y : EuclideanSpace ℝ (Fin 4)) fun j =>
      (mfderiv (𝓡 3) (𝓡 4) (fun p => (square p : EuclideanSpace ℝ (Fin 4))) y
        (b (Fin.cast finrank_euclideanSpace_fin.symm j)) : EuclideanSpace ℝ (Fin 4)) :
          Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      squareDeriv y ∘ Function.update (Fin.cons (y : EuclideanSpace ℝ (Fin 4)) w) 0
        ((2⁻¹ : ℝ) • (y : EuclideanSpace ℝ (Fin 4))) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · show squareVec y = squareDeriv y ((2⁻¹ : ℝ) • (y : EuclideanSpace ℝ (Fin 4)))
      rw [map_smul, squareDeriv_self, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    · simp [hder, w]
  rw [h3, Basis.det_comp, AlternatingMap.map_update_smul, det_squareDeriv]
  have h4 : (0 : ℝ) < (y : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := by positivity
  simp
  positivity

/-- The vector `(-v, s) / √(1 + s²)`. -/
def tubeVec (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  (√(1 + p.1 0 ^ 2))⁻¹ • !₂[-p.2 0, -p.2 1, -p.2 2, p.1 0]

/-- The tube is smooth in the ambient space. -/
theorem contDiff_tubeVec : ContDiff ℝ ∞ tubeVec := by
  have h : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3), 1 + p.1 0 ^ 2 ≠ 0 :=
    fun p => by positivity
  have h' : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3), √(1 + p.1 0 ^ 2) ≠ 0 :=
    fun p => by positivity
  refine ContDiff.smul (ContDiff.inv (ContDiff.sqrt (by fun_prop) h) h') ?_
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- The tube lies on the 3-sphere. -/
theorem tubeVec_mem_sphere
    (p : EuclideanSpace ℝ (Fin 1) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    tubeVec (p.1, p.2) ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have hv := norm_sq_eq_sum_three (p.2 : EuclideanSpace ℝ (Fin 3))
  rw [norm_eq_of_mem_sphere] at hv
  have h : (0 : ℝ) < 1 + p.1 0 ^ 2 := by positivity
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_sum_four]
  simp only [tubeVec]
  simp [mul_pow, Real.sq_sqrt h.le]
  field_simp
  linarith

/-- The tube `(s, v) ↦ (-v, s) / √(1 + s²)` about the equator of the 3-sphere. -/
def tube (p : EuclideanSpace ℝ (Fin 1) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨tubeVec (p.1, p.2), tubeVec_mem_sphere p⟩

/-- The tube is smooth. -/
theorem contMDiff_tube : ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡 3) ∞ tube := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h1 : ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 4) ∞ tubeVec := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_tubeVec.contMDiff
  exact (h1.comp (contMDiff_fst.prodMk
    ((contMDiff_coe_sphere (n := 2)).comp contMDiff_snd))).codRestrict_sphere tubeVec_mem_sphere

/-- The square of a point of the tube in stereographic coordinates. -/
theorem square_tube (p : EuclideanSpace ℝ (Fin 1) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    square (tube p) = stereoInv (-(p.1 0) • (p.2 : EuclideanSpace ℝ (Fin 3))) := by
  have hv := norm_sq_eq_sum_three (p.2 : EuclideanSpace ℝ (Fin 3))
  rw [norm_eq_of_mem_sphere] at hv
  have h : (0 : ℝ) < 1 + p.1 0 ^ 2 := by positivity
  have h' := Real.sq_sqrt h.le
  apply Subtype.ext
  rw [stereoInv_apply, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_neg, Real.norm_eq_abs,
    sq_abs]
  ext i
  fin_cases i <;> simp [square, tube, squareVec, tubeVec, mul_pow, h'] <;> field_simp
  iterate 3
    · rw [h']
      ring
  · linear_combination (p.1 0 ^ 2 + 1) * hv

/-- A left inverse of the tube. -/
def tubeInv (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) :=
  ((√(1 - y 3 ^ 2))⁻¹ • !₂[y 3], -(√(1 - y 3 ^ 2))⁻¹ • !₂[y 0, y 1, y 2])

/-- The left inverse undoes the tube. -/
theorem tubeInv_tubeVec (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) :
    tubeInv (tubeVec p) = p := by
  have h : (0 : ℝ) < 1 + p.1 0 ^ 2 := by positivity
  have h' := Real.sq_sqrt h.le
  have h1 : 1 - tubeVec p 3 ^ 2 = (√(1 + p.1 0 ^ 2))⁻¹ ^ 2 := by
    simp [tubeVec, mul_pow, h']
    field_simp
    ring
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i
    simp [tubeInv, h1]
    simp [tubeVec]
    field_simp
  · ext i
    fin_cases i <;> simp [tubeInv, h1] <;> simp [tubeVec] <;> field_simp

/-- The left inverse is differentiable off the poles. -/
theorem differentiableAt_tubeInv {y : EuclideanSpace ℝ (Fin 4)} (hy : y 3 ^ 2 < 1) :
    DifferentiableAt ℝ tubeInv y := by
  have h : 1 - y 3 ^ 2 ≠ 0 := by linarith
  have h' : √(1 - y 3 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => √(1 - y 3 ^ 2)) y :=
    DifferentiableAt.sqrt (by fun_prop) h
  have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => (√(1 - y 3 ^ 2))⁻¹) y :=
    h0.fun_inv h'
  refine DifferentiableAt.prodMk (h1.smul ?_) (h1.neg.smul ?_)
  · rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    simp
    fun_prop
  · rw [differentiableAt_euclidean]
    intro i
    fin_cases i <;> simp <;> fun_prop

/-- The tube misses the poles. -/
theorem tubeVec_three_sq_lt (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) :
    tubeVec p 3 ^ 2 < 1 := by
  have h : (0 : ℝ) < 1 + p.1 0 ^ 2 := by positivity
  simp only [tubeVec]
  simp [mul_pow, Real.sq_sqrt h.le]
  rw [inv_mul_lt_one₀ h]
  linarith

/-- The tube is injective. -/
theorem tube_injective : Function.Injective tube := fun p q h => by
  have h1 := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => tubeInv y) h
  simp only [tube, tubeInv_tubeVec] at h1
  exact Prod.ext (Prod.mk.inj h1).1 (Subtype.ext (Prod.mk.inj h1).2)

/-- The differential of the tube is bijective. -/
theorem bijective_mfderiv_tube
    (p : EuclideanSpace ℝ (Fin 1) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Function.Bijective (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 3) tube p) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  let ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := Subtype.val
  have hι : MDifferentiableAt (𝓡 2) (𝓡 3) ι p.2 :=
    (contMDiff_coe_sphere (n := 2) (m := ∞) p.2).mdifferentiableAt (by simp)
  have hinv : MDifferentiableAt (𝓡 3) ((𝓡 1).prod (𝓡 3))
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => tubeInv y) (tube p) := by
    have h1 : MDifferentiableAt (𝓡 4) ((𝓡 1).prod (𝓡 3)) tubeInv (tube p) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (differentiableAt_tubeInv (tubeVec_three_sq_lt _)).mdifferentiableAt
    exact h1.comp (tube p) ((contMDiff_coe_sphere (n := 3) (m := ∞) _).mdifferentiableAt (by simp))
  have hcomp : (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => tubeInv y) ∘ tube =
      Prod.map id ι := funext fun q => tubeInv_tubeVec (q.1, q.2)
  have hd := mfderiv_comp p hinv ((contMDiff_tube p).mdifferentiableAt (by simp))
  have hinj : Function.Injective (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 3) tube p) := by
    have h1 : Function.Injective (mfderiv ((𝓡 1).prod (𝓡 2)) ((𝓡 1).prod (𝓡 3))
        (Prod.map id ι) p) := by
      rw [mfderiv_prodMap mdifferentiableAt_id hι]
      refine Function.Injective.prodMap ?_ (injective_mvfderiv_subtypeVal_sphere p.2)
      rw [mfderiv_id]
      exact Function.injective_id
    rw [← hcomp, hd] at h1
    exact Function.Injective.of_comp h1
  refine ⟨hinj, ?_⟩
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 3) tube p).toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D) (by simp)).1 hinj

/-! ### The framed 0-sphere -/

/-- The reflection of `ℝ³` in the origin reverses orientation. -/
theorem preservesAt_neg_neg (x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.Orientation.euclidean 3)
      (fun y => -y) x := by
  refine (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff
    (ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 3)))).2 ?_ x
  have h2 : ((ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 3))).toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = (-1 : ℝ) • LinearMap.id := by
    ext v
    simp
  rw [h2, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  norm_num

/-- The two caps: the inverse stereographic projections into the two copies of the 3-sphere, the
first one after the reflection in the origin. -/
def caps (p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 3)) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if 0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0 then Sum.inl (stereoInv (-p.2))
  else Sum.inr (stereoInv p.2)

/-- The first cap. -/
theorem caps_of_pos {p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 3)}
    (hp : 0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0) : caps p = Sum.inl (stereoInv (-p.2)) :=
  if_pos hp

/-- The second cap. -/
theorem caps_of_neg {p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 3)}
    (hp : (p.1 : EuclideanSpace ℝ (Fin 1)) 0 < 0) : caps p = Sum.inr (stereoInv p.2) :=
  if_neg hp.le.not_gt

/-- The caps near a point of the first one. -/
theorem caps_eventuallyEq_of_pos
    {p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 3)}
    (hp : 0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0) :
    (Sum.inl ∘ (stereoInv ∘ (fun y => -y) ∘ Prod.snd)) =ᶠ[𝓝 p] caps := by
  filter_upwards [(isOpen_lt continuous_const
    Manifold.continuous_coe_sphere_zero_apply_fst).mem_nhds hp] with q hq
  exact (caps_of_pos hq).symm

/-- The caps near a point of the second one. -/
theorem caps_eventuallyEq_of_neg
    {p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 3)}
    (hp : (p.1 : EuclideanSpace ℝ (Fin 1)) 0 < 0) :
    (Sum.inr ∘ (stereoInv ∘ Prod.snd)) =ᶠ[𝓝 p] caps := by
  filter_upwards [(isOpen_lt Manifold.continuous_coe_sphere_zero_apply_fst
    continuous_const).mem_nhds hp] with q hq
  exact (caps_of_neg hq).symm

/-- The caps are smooth. -/
theorem contMDiff_caps : ContMDiff ((𝓡 0).prod (𝓡 3)) (𝓡 3) ∞ caps := by
  intro p
  rcases Manifold.coe_sphere_zero_apply_pos_or_neg p.1 with hp | hp
  · exact ((ContMDiff.inl.comp (contMDiff_stereoInv.comp
      (contDiff_neg.contMDiff.comp contMDiff_snd))) p).congr_of_eventuallyEq
        (caps_eventuallyEq_of_pos hp).symm
  · exact ((ContMDiff.inr.comp (contMDiff_stereoInv.comp contMDiff_snd)) p).congr_of_eventuallyEq
      (caps_eventuallyEq_of_neg hp).symm

/-- The caps reverse orientation. -/
theorem preservesAt_neg_caps
    (p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 3)) :
    ((Manifold.sphereOrientation 0).prod (Manifold.Orientation.euclidean 3)).PreservesAt
      (-((Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3))) caps p := by
  rw [Manifold.Orientation.neg_sum]
  rcases Manifold.coe_sphere_zero_apply_pos_or_neg p.1 with hp | hp
  · refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
      ((Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ p).2 ?_) (caps_eventuallyEq_of_pos hp)
    have h1 := Manifold.Orientation.preservesAt_snd_of_unique (Manifold.sphereOrientation 0)
      (Manifold.Orientation.euclidean 3) p (Manifold.sphereOrientation_zero_toFun_of_pos p.1 hp)
    have h2 := (preserves_stereoInv (-p.2)).neg_neg.comp (preservesAt_neg_neg p.2)
      (contMDiff_stereoInv.mdifferentiableAt (by simp))
      (contDiff_neg.contMDiff (n := ∞) |>.mdifferentiableAt (by simp))
    exact h2.comp h1 ((contMDiff_stereoInv.comp (contDiff_neg.contMDiff (n := ∞)))
      |>.mdifferentiableAt (by simp)) mdifferentiableAt_snd
  · refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
      ((Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ _ p).2 ?_) (caps_eventuallyEq_of_neg hp)
    have h1 := Manifold.Orientation.preservesAt_snd_of_unique (-Manifold.sphereOrientation 0)
      (Manifold.Orientation.euclidean 3) p
      (Manifold.neg_sphereOrientation_zero_toFun_of_neg p.1 hp)
    rw [Manifold.Orientation.neg_prod] at h1
    exact (preserves_stereoInv p.2).neg_neg.comp h1.of_neg_left
      (contMDiff_stereoInv.mdifferentiableAt (by simp)) mdifferentiableAt_snd

/-- The caps are injective. -/
theorem caps_injective : Function.Injective caps := by
  intro p q h
  have hs := isEmbedding_stereoInv.injective
  rcases Manifold.coe_sphere_zero_apply_eq_one_or p.1 with hp | hp <;>
    rcases Manifold.coe_sphere_zero_apply_eq_one_or q.1 with hq | hq
  · rw [caps_of_pos (by rw [hp]; norm_num), caps_of_pos (by rw [hq]; norm_num)] at h
    exact Prod.ext (Manifold.sphere_zero_ext (hp.trans hq.symm))
      (neg_injective (hs (Sum.inl_injective h)))
  · rw [caps_of_pos (by rw [hp]; norm_num), caps_of_neg (by rw [hq]; norm_num)] at h
    exact absurd h Sum.inl_ne_inr
  · rw [caps_of_neg (by rw [hp]; norm_num), caps_of_pos (by rw [hq]; norm_num)] at h
    exact absurd h Sum.inr_ne_inl
  · rw [caps_of_neg (by rw [hp]; norm_num), caps_of_neg (by rw [hq]; norm_num)] at h
    exact Prod.ext (Manifold.sphere_zero_ext (hp.trans hq.symm)) (hs (Sum.inr_injective h))

/-- The framed 0-sphere in two copies of the 3-sphere whose balls are the lower hemispheres. -/
def zeroSphere : Manifold.FramedSphere.Embedding
    ((Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3)) 0 3 where
  toFun p := caps (p.1, p.2)
  injective' p q h := by
    have h' := caps_injective h
    exact Prod.ext (Prod.mk.inj h').1 (Subtype.ext (Prod.mk.inj h').2)
  exists_extension' := ⟨caps, contMDiff_caps, fun _ => rfl, fun _ => preservesAt_neg_caps _⟩

/-! ### The cut -/

/-- The identification of the complement of the equator with two punctured 3-spheres. -/
def cut (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if 0 < (y : EuclideanSpace ℝ (Fin 4)) 3 then Sum.inl (square y) else Sum.inr (square y)

/-- The cut on the upper hemisphere. -/
theorem cut_of_pos {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : 0 < (y : EuclideanSpace ℝ (Fin 4)) 3) : cut y = Sum.inl (square y) :=
  if_pos hy

/-- The cut on the lower hemisphere. -/
theorem cut_of_neg {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : (y : EuclideanSpace ℝ (Fin 4)) 3 < 0) : cut y = Sum.inr (square y) :=
  if_neg hy.le.not_gt

/-- The coordinates are continuous on the 3-sphere. -/
theorem continuous_coord (i : Fin 4) :
    Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (y : EuclideanSpace ℝ (Fin 4)) i :=
  (EuclideanSpace.proj i (𝕜 := ℝ)).continuous.comp continuous_subtype_val

/-- The cut near a point of the upper hemisphere. -/
theorem cut_eventuallyEq_of_pos {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : 0 < (y : EuclideanSpace ℝ (Fin 4)) 3) : Sum.inl ∘ square =ᶠ[𝓝 y] cut := by
  filter_upwards [(isOpen_lt continuous_const (continuous_coord 3)).mem_nhds hy] with z hz
  exact (cut_of_pos hz).symm

/-- The cut near a point of the lower hemisphere. -/
theorem cut_eventuallyEq_of_neg {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : (y : EuclideanSpace ℝ (Fin 4)) 3 < 0) : Sum.inr ∘ square =ᶠ[𝓝 y] cut := by
  filter_upwards [(isOpen_lt (continuous_coord 3) continuous_const).mem_nhds hy] with z hz
  exact (cut_of_neg hz).symm

/-- The cut is smooth off the equator. -/
theorem contMDiffAt_cut {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ cut y := by
  rcases lt_or_gt_of_ne hy with h | h
  · exact ((ContMDiff.inr.comp contMDiff_square) y).congr_of_eventuallyEq
      (cut_eventuallyEq_of_neg h).symm
  · exact ((ContMDiff.inl.comp contMDiff_square) y).congr_of_eventuallyEq
      (cut_eventuallyEq_of_pos h).symm

/-- The cut preserves orientation off the equator. -/
theorem preservesAt_cut {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0) :
    (Manifold.sphereOrientation 3).PreservesAt
      ((Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3)) cut y := by
  rcases lt_or_gt_of_ne hy with h | h
  · exact ((Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ _ y).2
      (preservesAt_square hy)).congr_of_eventuallyEq (cut_eventuallyEq_of_neg h)
  · exact ((Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ y).2
      (preservesAt_square hy)).congr_of_eventuallyEq (cut_eventuallyEq_of_pos h)

/-- Two points of one hemisphere with the same square are equal. -/
theorem eq_of_square_eq {y z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : square y = square z)
    (hyz : 0 < (y : EuclideanSpace ℝ (Fin 4)) 3 * (z : EuclideanSpace ℝ (Fin 4)) 3) : y = z := by
  have hy := norm_sq_eq_sum_four (y : EuclideanSpace ℝ (Fin 4))
  have hz := norm_sq_eq_sum_four (z : EuclideanSpace ℝ (Fin 4))
  rw [norm_eq_of_mem_sphere] at hy hz
  have hc : ∀ i, squareVec y i = squareVec z i := fun i =>
    congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (x : EuclideanSpace ℝ (Fin 4)) i) h
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  simp [squareVec] at h0 h1 h2 h3
  have h4 : (y : EuclideanSpace ℝ (Fin 4)) 3 = (z : EuclideanSpace ℝ (Fin 4)) 3 := by
    have h5 : ((y : EuclideanSpace ℝ (Fin 4)) 3 - (z : EuclideanSpace ℝ (Fin 4)) 3) *
        ((y : EuclideanSpace ℝ (Fin 4)) 3 + (z : EuclideanSpace ℝ (Fin 4)) 3) = 0 := by nlinarith
    rcases mul_eq_zero.1 h5 with h5 | h5
    · linarith
    · have h6 : (y : EuclideanSpace ℝ (Fin 4)) 3 = -(z : EuclideanSpace ℝ (Fin 4)) 3 := by linarith
      rw [h6] at hyz
      nlinarith [sq_nonneg ((z : EuclideanSpace ℝ (Fin 4)) 3)]
  have h5 : (z : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 := fun h => by simp [h] at hyz
  rw [h4] at h0 h1 h2
  apply Subtype.ext
  ext i
  fin_cases i
  · simpa [h5] using h0
  · simpa [h5] using h1
  · simpa [h5] using h2
  · exact h4

/-- The hemisphere in which a point of the tube lies. -/
theorem tube_three_pos_iff
    (p : EuclideanSpace ℝ (Fin 1) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (0 < (tube p : EuclideanSpace ℝ (Fin 4)) 3 ↔ 0 < p.1 0) ∧
      ((tube p : EuclideanSpace ℝ (Fin 4)) 3 < 0 ↔ p.1 0 < 0) := by
  have h : (0 : ℝ) < √(1 + p.1 0 ^ 2) := by positivity
  have h1 : (tube p : EuclideanSpace ℝ (Fin 4)) 3 = (√(1 + p.1 0 ^ 2))⁻¹ * p.1 0 := by
    simp [tube, tubeVec]
  rw [h1]
  exact ⟨mul_pos_iff_of_pos_left (inv_pos.2 h), by
    rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left (inv_pos.2 h), neg_pos]⟩

/-- The cut carries the point `(θu, v)` of the tube to the point `(u, θv)` of the caps. -/
theorem cut_tube (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {θ : ℝ} (hθ : 0 < θ) :
    cut (tube (θ • (u : EuclideanSpace ℝ (Fin 1)), v)) =
      caps (u, θ • (v : EuclideanSpace ℝ (Fin 3))) := by
  rcases Manifold.coe_sphere_zero_apply_eq_one_or u with hu | hu
  · rw [cut_of_pos ((tube_three_pos_iff _).1.2 (by simp [hu, hθ])), square_tube,
      caps_of_pos (by rw [hu]; norm_num)]
    simp [hu]
  · rw [cut_of_neg ((tube_three_pos_iff _).2.2 (by simp [hu, hθ])), square_tube,
      caps_of_neg (by rw [hu]; norm_num)]
    simp [hu]

/-- The equator of the 3-sphere. -/
def equator : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {y | (y : EuclideanSpace ℝ (Fin 4)) 3 = 0}

/-- The belt sphere of the tube is the equator. -/
theorem tube_image_zero : tube '' (({0} : Set (EuclideanSpace ℝ (Fin 1))) ×ˢ
    (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) = equator := by
  ext y
  constructor
  · rintro ⟨⟨s, v⟩, ⟨hs, -⟩, rfl⟩
    obtain rfl : s = 0 := hs
    simp [equator, tube, tubeVec]
  · intro hy
    have h := norm_sq_eq_sum_four (y : EuclideanSpace ℝ (Fin 4))
    rw [norm_eq_of_mem_sphere, show (y : EuclideanSpace ℝ (Fin 4)) 3 = 0 from hy] at h
    refine ⟨(0, ⟨!₂[-(y : EuclideanSpace ℝ (Fin 4)) 0, -(y : EuclideanSpace ℝ (Fin 4)) 1,
      -(y : EuclideanSpace ℝ (Fin 4)) 2], ?_⟩), ⟨rfl, mem_univ _⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_sum_three]
      simp
      linarith
    · apply Subtype.ext
      ext i
      fin_cases i <;> simp [tube, tubeVec]
      exact hy.symm

/-- The cut carries the complement of the equator onto the complement of the centres. -/
theorem cut_image : cut '' equatorᶜ = zeroSphere.coreᶜ := by
  have hcore : ∀ z, z ∈ zeroSphere.core ↔
      z = Sum.inl (stereoInv 0) ∨ z = Sum.inr (stereoInv 0) := by
    intro z
    constructor
    · rintro ⟨u, rfl⟩
      rcases Manifold.coe_sphere_zero_apply_pos_or_neg u with hu | hu
      · exact Or.inl ((caps_of_pos hu).trans (by simp))
      · exact Or.inr (caps_of_neg hu)
    · rintro (rfl | rfl)
      · exact ⟨Manifold.sphereZeroPos, (caps_of_pos (by simp)).trans (by simp)⟩
      · exact ⟨Manifold.sphereZeroNeg, caps_of_neg (by simp)⟩
  have h0 : (stereoInv 0 : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, 0, -1] := stereoInv_zero
  have hsq : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 → square y ≠ stereoInv 0 := by
    intro y hy h
    have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 3) h
    have h2 := norm_sq_eq_sum_four (y : EuclideanSpace ℝ (Fin 4))
    rw [norm_eq_of_mem_sphere] at h2
    simp [square, squareVec, h0] at h1
    exact hy (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  have hpos : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, z ≠ stereoInv 0 →
      ∃ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        0 < (y : EuclideanSpace ℝ (Fin 4)) 3 ∧ square y = z := by
    intro z hz
    have h2 := norm_sq_eq_sum_four (z : EuclideanSpace ℝ (Fin 4))
    rw [norm_eq_of_mem_sphere] at h2
    have hz3 : 0 < (1 + (z : EuclideanSpace ℝ (Fin 4)) 3) / 2 := by
      have h3 : -1 ≤ (z : EuclideanSpace ℝ (Fin 4)) 3 := by
        nlinarith [sq_nonneg ((z : EuclideanSpace ℝ (Fin 4)) 0),
          sq_nonneg ((z : EuclideanSpace ℝ (Fin 4)) 1),
          sq_nonneg ((z : EuclideanSpace ℝ (Fin 4)) 2)]
      rcases h3.eq_or_lt with h3 | h3
      · refine absurd (Subtype.ext ?_) hz
        rw [← h3] at h2
        have h4 : ∀ i : Fin 3, (z : EuclideanSpace ℝ (Fin 4)) i.castSucc = 0 := by
          intro i
          refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
          fin_cases i <;> simp <;> nlinarith [sq_nonneg ((z : EuclideanSpace ℝ (Fin 4)) 0),
            sq_nonneg ((z : EuclideanSpace ℝ (Fin 4)) 1),
            sq_nonneg ((z : EuclideanSpace ℝ (Fin 4)) 2)]
        rw [h0]
        ext i
        fin_cases i
        · exact h4 0
        · exact h4 1
        · exact h4 2
        · exact h3.symm
      · linarith
    set c := √((1 + (z : EuclideanSpace ℝ (Fin 4)) 3) / 2)
    have hc : 0 < c := Real.sqrt_pos.2 hz3
    have hc2 : c ^ 2 = (1 + (z : EuclideanSpace ℝ (Fin 4)) 3) / 2 := Real.sq_sqrt hz3.le
    refine ⟨⟨!₂[(z : EuclideanSpace ℝ (Fin 4)) 0 / (2 * c),
      (z : EuclideanSpace ℝ (Fin 4)) 1 / (2 * c), (z : EuclideanSpace ℝ (Fin 4)) 2 / (2 * c), c],
      ?_⟩, by simpa using hc, ?_⟩
    · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_sum_four]
      simp
      field_simp
      nlinarith
    · apply Subtype.ext
      ext i
      fin_cases i <;> simp [square, squareVec] <;> field_simp
      nlinarith
  have hneg : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, square (-y) = square y := by
    intro y
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [square, squareVec]
  ext z
  simp only [mem_image, mem_compl_iff, hcore, not_or]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases lt_or_gt_of_ne hy with h | h
    · rw [cut_of_neg h]
      exact ⟨Sum.inr_ne_inl, fun h => hsq y hy (Sum.inr_injective h)⟩
    · rw [cut_of_pos h]
      exact ⟨fun h => hsq y hy (Sum.inl_injective h), Sum.inl_ne_inr⟩
  · rintro ⟨h1, h2⟩
    rcases z with z | z
    · obtain ⟨y, hy, rfl⟩ := hpos z fun h => h1 (congrArg _ h)
      exact ⟨y, hy.ne', cut_of_pos hy⟩
    · obtain ⟨y, hy, rfl⟩ := hpos z fun h => h2 (congrArg _ h)
      have hy' : ((-y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) 3 < 0 := by
        simpa using hy
      exact ⟨-y, hy'.ne, (cut_of_neg hy').trans (by rw [hneg])⟩

/-- The cut carries the equator to a centre. -/
theorem cut_mem_core {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ equator) :
    cut y ∈ zeroSphere.core := by
  have hy' : (y : EuclideanSpace ℝ (Fin 4)) 3 = 0 := hy
  have h := norm_sq_eq_sum_four (y : EuclideanSpace ℝ (Fin 4))
  rw [norm_eq_of_mem_sphere, hy'] at h
  refine ⟨Manifold.sphereZeroNeg, (caps_of_neg (by simp)).trans ?_⟩
  rw [cut, if_neg (by simp [hy'])]
  refine congrArg Sum.inr (Subtype.ext (stereoInv_zero.trans ?_))
  ext i
  fin_cases i <;> simp [square, squareVec, hy']
  linarith

/-! ### Directions -/

/-- A function that differs by multiples of the period from an increasing one is not decreasing on
an interval. -/
theorem not_strictAntiOn_of_sub_eq {t f : ℝ → ℝ} (hf : StrictMonoOn f (Icc (-1) 1))
    (h : ∀ y ∈ Icc (-1 : ℝ) 1, ∃ k : ℤ, t y - f y = k * (2 * Real.pi)) :
    ¬ StrictAntiOn t (Icc (-1) 1) := by
  intro ht
  choose! k hk using h
  have hk' : StrictAntiOn k (Icc (-1) 1) := fun y hy z hz hyz => by
    have h1 : (k z : ℝ) * (2 * Real.pi) < k y * (2 * Real.pi) := by
      rw [← hk y hy, ← hk z hz]
      linarith [hf hy hz hyz, ht hy hz hyz]
    exact_mod_cast (mul_lt_mul_iff_left₀ Real.two_pi_pos).1 h1
  refine (Icc_infinite (show (-1 : ℝ) < 1 by norm_num)) (((finite_Icc (k 1) (k (-1))).subset ?_)
    |>.of_finite_image hk'.injOn)
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨hk'.antitoneOn hy (right_mem_Icc.2 (by norm_num)) hy.2,
    hk'.antitoneOn (left_mem_Icc.2 (by norm_num)) hy hy.1⟩

/-! ### The links -/

/-- The great circle `t ↦ (sin t, 0, 0, cos t)` of the 3-sphere, which passes through the pole. -/
def poleCircle : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  SphereTube.greatCircle.rotate (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 4).symm)

/-- The great circle in coordinates. -/
theorem coe_poleCircle (i : Fin 1) (t : ℝ) :
    (poleCircle i t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.sin t, 0, 0, Real.cos t] := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  rw [poleCircle, Link.coe_rotate_apply, SphereTube.coe_greatCircle]
  ext j
  fin_cases j <;> simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- The points of the great circle. -/
theorem mem_carrier_poleCircle {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    y ∈ poleCircle.carrier ↔
      (y : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ (y : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by
  simp only [Link.carrier, mem_iUnion, mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    simp [coe_poleCircle]
  · rintro ⟨h1, h2⟩
    have h := norm_sq_eq_sum_four (y : EuclideanSpace ℝ (Fin 4))
    rw [norm_eq_of_mem_sphere, h1, h2] at h
    obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨⟨(y : EuclideanSpace ℝ (Fin 4)) 3,
      (y : EuclideanSpace ℝ (Fin 4)) 0⟩, by
        show (_ : ℂ) ∈ sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
          Complex.normSq_mk]
        linarith⟩
    have h3 := congrArg (fun z : Circle => (z : ℂ)) ht
    refine ⟨0, t, Subtype.ext ?_⟩
    rw [coe_poleCircle]
    have h4 := congrArg Complex.re h3
    have h5 := congrArg Complex.im h3
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h4 h5
    ext j
    fin_cases j <;> simp [h4, h5, h1, h2]

/-- The first inclusion has an injective differential. -/
theorem injective_mfderiv_inl (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (Sum.inl : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x) := by
  rw [mfderiv_sumInl (p := Sum.inl x)]
  exact Function.injective_id

/-- The second inclusion has an injective differential. -/
theorem injective_mfderiv_inr (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (Sum.inr : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x) := by
  rw [mfderiv_sumInr]
  exact Function.injective_id

/-- The points of the great circle in stereographic coordinates. -/
theorem poleCircle_sub_arctan (i : Fin 1) {w : EuclideanSpace ℝ (Fin 3)} (h1 : w 1 = 0)
    (h2 : w 2 = 0) : poleCircle i (Real.pi - 2 * Real.arctan (w 0)) = stereoInv w := by
  have hw := norm_sq_eq_sum_three w
  rw [h1, h2] at hw
  have h : (0 : ℝ) < 1 + w 0 ^ 2 := by positivity
  have h' := Real.sq_sqrt h.le
  apply Subtype.ext
  rw [coe_poleCircle, stereoInv_apply, hw, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_two_mul,
    Real.cos_two_mul, Real.sin_arctan, Real.cos_arctan]
  ext j
  fin_cases j <;> simp [h1, h2, h'] <;> field_simp
  · rw [h']
    ring
  · ring

/-- The link of two great circles, one in each of two copies of the 3-sphere. -/
def poleCircles : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  (poleCircle.map Sum.inl ContMDiff.inl Sum.inl_injective injective_mfderiv_inl).union
    (poleCircle.map Sum.inr ContMDiff.inr Sum.inr_injective injective_mfderiv_inr)
    fun _ _ _ _ => Sum.inl_ne_inr

/-- The components of the link of two great circles. -/
theorem poleCircles_apply (t : ℝ) :
    poleCircles 0 t = Sum.inl (poleCircle 0 t) ∧ poleCircles 1 t = Sum.inr (poleCircle 0 t) :=
  ⟨rfl, rfl⟩

/-- The first great circle runs through the diameter of the first cap, in the direction of growing
`w 0`. -/
theorem caps_eq_of_pos {u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1}
    (hu : 0 < (u : EuclideanSpace ℝ (Fin 1)) 0) {w : EuclideanSpace ℝ (Fin 3)} (h1 : w 1 = 0)
    (h2 : w 2 = 0) : caps (u, w) = poleCircles 0 (Real.pi + 2 * Real.arctan (w 0)) := by
  rw [caps_of_pos hu, (poleCircles_apply _).1,
    ← poleCircle_sub_arctan 0 (by simp [h1]) (by simp [h2])]
  simp

/-- The second great circle runs through the diameter of the second cap, in the direction of falling
`w 0`. -/
theorem caps_eq_of_neg {u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1}
    (hu : (u : EuclideanSpace ℝ (Fin 1)) 0 < 0) {w : EuclideanSpace ℝ (Fin 3)} (h1 : w 1 = 0)
    (h2 : w 2 = 0) : caps (u, w) = poleCircles 1 (Real.pi - 2 * Real.arctan (w 0)) := by
  rw [caps_of_neg hu, (poleCircles_apply _).2, ← poleCircle_sub_arctan 0 h1 h2]

/-- The points of the two great circles. -/
theorem mem_carrier_poleCircles (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (Sum.inl y ∈ poleCircles.carrier ↔ y ∈ poleCircle.carrier) ∧
      (Sum.inr y ∈ poleCircles.carrier ↔ y ∈ poleCircle.carrier) := by
  simp [Link.carrier, Fin.exists_fin_two, poleCircles_apply]

/-- The equator is closed. -/
theorem isClosed_equator : IsClosed equator :=
  isClosed_eq (continuous_coord 3) continuous_const

/-- The cut is a local diffeomorphism off the equator. -/
theorem isLocalDiffeomorphOn_cut : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ cut equatorᶜ := fun y =>
  (preservesAt_cut y.2).isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' y.1)
    ((isClosed_equator.isOpen_compl.eventually_mem y.2).mono fun _ hz => contMDiffAt_cut hz)

/-- The cut is injective off the equator. -/
theorem injOn_cut : InjOn cut equatorᶜ := by
  intro y hy z hz h
  rcases lt_or_gt_of_ne hy with h1 | h1 <;> rcases lt_or_gt_of_ne hz with h2 | h2
  · rw [cut_of_neg h1, cut_of_neg h2] at h
    exact eq_of_square_eq (Sum.inr_injective h) (mul_pos_of_neg_of_neg h1 h2)
  · rw [cut_of_neg h1, cut_of_pos h2] at h
    exact absurd h Sum.inr_ne_inl
  · rw [cut_of_pos h1, cut_of_neg h2] at h
    exact absurd h Sum.inl_ne_inr
  · rw [cut_of_pos h1, cut_of_pos h2] at h
    exact eq_of_square_eq (Sum.inl_injective h) (mul_pos h1 h2)

/-- The square of unit quaternions doubles the angle on the great circle. -/
theorem square_poleCircle (i : Fin 1) (t : ℝ) : square (poleCircle i t) = poleCircle i (2 * t) := by
  apply Subtype.ext
  have h := Real.sin_sq_add_cos_sq t
  simp only [square, squareVec, coe_poleCircle, Real.sin_two_mul, Real.cos_two_mul]
  ext j
  fin_cases j <;> simp <;> linarith

/-- Off the equator the cut carries the great circle, near each of its points, to one of the two
great circles, in the same direction and with twice the speed. -/
theorem exists_cut_poleCircle (i : Fin 1) {t : ℝ} (ht : poleCircle i t ∉ equator) :
    ∃ l, ∀ᶠ s in 𝓝 t, cut (poleCircle i s) = poleCircles l (2 * s) := by
  obtain rfl := Subsingleton.elim i 0
  have hc := (poleCircle.contMDiff 0).continuous.continuousAt (x := t)
  rcases lt_or_gt_of_ne ht with h | h
  · exact ⟨1, (hc.eventually (cut_eventuallyEq_of_neg h)).mono fun s hs =>
      hs.symm.trans (congrArg Sum.inr (square_poleCircle 0 s))⟩
  · exact ⟨0, (hc.eventually (cut_eventuallyEq_of_pos h)).mono fun s hs =>
      hs.symm.trans (congrArg Sum.inl (square_poleCircle 0 s))⟩

/-- Off the equator the cut carries the great circle to the two great circles. -/
theorem cut_mem_carrier_iff {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∉ equator) :
    cut y ∈ poleCircles.carrier ↔ y ∈ poleCircle.carrier := by
  have h : square y ∈ poleCircle.carrier ↔ y ∈ poleCircle.carrier := by
    have hy' : (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 := hy
    simp [mem_carrier_poleCircle, square, squareVec, hy']
  rcases lt_or_gt_of_ne hy with h1 | h1
  · rw [cut_of_neg h1, (mem_carrier_poleCircles _).2, h]
  · rw [cut_of_pos h1, (mem_carrier_poleCircles _).1, h]

/-- The great circle consists of the points that the cut carries to the two great circles, and of
their limit points. -/
theorem carrier_poleCircle_eq_closure :
    poleCircle.carrier = closure (cut ⁻¹' poleCircles.carrier \ equator) := by
  have h1 : cut ⁻¹' poleCircles.carrier \ equator = poleCircle.carrier \ equator := by
    ext y
    exact and_congr_left fun hy => cut_mem_carrier_iff hy
  have hcl : IsClosed poleCircle.carrier := by
    have h2 : IsClosed {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (y : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ (y : EuclideanSpace ℝ (Fin 4)) 2 = 0} :=
      (isClosed_eq (continuous_coord 1) continuous_const).inter
        (isClosed_eq (continuous_coord 2) continuous_const)
    convert h2 using 1
    exact Set.ext fun y => mem_carrier_poleCircle
  rw [h1]
  refine subset_antisymm (fun y hy => ?_) (closure_minimal sdiff_subset hcl)
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  obtain ⟨t, rfl⟩ := hi
  by_cases ht : Real.cos t = 0
  · have h3 : Filter.Tendsto (fun s => poleCircle i (t + s)) (𝓝[≠] 0) (𝓝 (poleCircle i t)) := by
      have h4 : Filter.Tendsto (fun s => poleCircle i (t + s)) (𝓝 0) (𝓝 (poleCircle i (t + 0))) :=
        ((poleCircle.contMDiff i).continuous.comp (continuous_const.add continuous_id)).tendsto 0
      rw [add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h3 ?_
    have h5 : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ∈ Ioo (-Real.pi) Real.pi :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)
    filter_upwards [h5, self_mem_nhdsWithin] with s hs hs0
    refine ⟨mem_iUnion.2 ⟨i, t + s, rfl⟩, fun h => ?_⟩
    have h6 : Real.cos (t + s) = 0 := by
      have h7 : (poleCircle i (t + s) : EuclideanSpace ℝ (Fin 4)) 3 = 0 := h
      rw [coe_poleCircle] at h7
      simpa using h7
    rw [Real.cos_add, ht, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h6
    have h8 := Real.sin_sq_add_cos_sq t
    rcases h6 with h6 | h6
    · rw [h6, ht] at h8
      norm_num at h8
    · exact hs0 ((Real.sin_eq_zero_iff_of_lt_of_lt hs.1 hs.2).1 h6)
  · refine subset_closure ⟨hy, fun h => ht ?_⟩
    have h7 : (poleCircle i t : EuclideanSpace ℝ (Fin 4)) 3 = 0 := h
    rw [coe_poleCircle] at h7
    simpa using h7

end Knot.SphereSum
