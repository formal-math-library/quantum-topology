/-
A framing of the 3-sphere for the standard Heegaard diagram of genus one: the frame.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Kuperberg.CliffordFrameDefs

/-!
# The turned quaternion frame of the 3-sphere

The frame `Kuperberg.cliffordFrame` is a framing of the 3-sphere. Coordinates of tangent vectors
and derivatives of the height function `x₀² + x₁² - x₂² - x₃²` in this frame, in general and at
the points `(cos A, sin A, cos B, sin B) / √2` of the Clifford torus.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Metric Module

namespace Kuperberg

/-- Every entry of the rotation matrix is continuous in the two parameters. -/
private theorem continuous_cliffordTurnMatrix (i k : Fin 3) :
    Continuous fun v : ℝ × ℝ => cliffordTurnMatrix v.1 v.2 i k := by
  have h : ∀ v : ℝ × ℝ, 1 + v.1 ^ 2 + v.2 ^ 2 ≠ 0 := fun v => by positivity
  have hD : Continuous fun v : ℝ × ℝ => (1 + v.1 ^ 2 + v.2 ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) h
  fin_cases i <;> fin_cases k <;> simp [cliffordTurnMatrix] <;> fun_prop

/-- The two parameters of the rotation are continuous functions of the point of `ℝ⁴`. -/
private theorem continuous_cliffordV :
    Continuous fun x : EuclideanSpace ℝ (Fin 4) => (cliffordV1 x, cliffordV2 x) := by
  unfold cliffordV1 cliffordV2 cliffordW1 cliffordW2
  fun_prop

/-- The rotation at the point `p` applied to the vector `a` is continuous in `p` and `a`. -/
private theorem continuous_cliffordTurn :
    Continuous fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 3) =>
      cliffordTurn (cliffordV1 (q.1 : EuclideanSpace ℝ (Fin 4)))
        (cliffordV2 (q.1 : EuclideanSpace ℝ (Fin 4))) q.2 := by
  refine (PiLp.homeomorph 2 _).comp_continuous_iff.1 (continuous_pi fun i => ?_)
  have h : ∀ k : Fin 3, Continuous
      fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 3) =>
        cliffordTurnMatrix (cliffordV1 (q.1 : EuclideanSpace ℝ (Fin 4)))
          (cliffordV2 (q.1 : EuclideanSpace ℝ (Fin 4))) i k * q.2 k := fun k =>
    ((continuous_cliffordTurnMatrix i k).comp
      (continuous_cliffordV.comp (continuous_subtype_val.comp continuous_fst))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd)
  refine (continuous_finsetSum Finset.univ fun k _ => h k).congr fun q => ?_
  exact (cliffordTurn_apply _ _ _ _).symm

/-- The turned quaternion frame is a framing of the 3-sphere for its standard orientation. -/
theorem isFraming_cliffordFrame :
    Manifold.IsFraming (Manifold.sphereOrientation 3) cliffordFrame := by
  refine ⟨Manifold.continuous_quatFrame.comp (continuous_fst.prodMk continuous_cliffordTurn),
    fun p => ?_⟩
  refine (Manifold.Orientation.map_trans_apply _ (Manifold.quatFrame p) _).trans ?_
  have key : ∀ x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      _root_.Orientation.map _ (cliffordTurn (cliffordV1 (p : EuclideanSpace ℝ (Fin 4)))
        (cliffordV2 (p : EuclideanSpace ℝ (Fin 4)))) x = x := fun x =>
    (_root_.Orientation.map_eq_iff_det_pos x _ (Fintype.card_fin _)).2
      (by rw [det_cliffordTurn]; exact one_pos)
  exact (congrArg _ (key _)).trans (Manifold.quatFrame_orientation p)

/-- The coordinates of a tangent vector in the turned frame: the transposed rotation matrix
applied to its scalar products with `p i`, `p j`, `p k`. -/
theorem cliffordFrame_symm_apply (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (w : TangentSpace (𝓡 3) p) (i : Fin 3) :
    (cliffordFrame p).symm w i =
      ∑ k, cliffordTurnMatrix (cliffordV1 (p : EuclideanSpace ℝ (Fin 4)))
          (cliffordV2 (p : EuclideanSpace ℝ (Fin 4))) k i *
        inner ℝ (mvfderiv (𝓡 3)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p w)
          (Manifold.quatMul (p : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single k 1)) := by
  unfold cliffordFrame
  rw [LinearEquiv.symm_trans_apply, cliffordTurn_symm_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Manifold.quatFrame_symm_apply]

/-- The inverse of the rotation preserves scalar products. -/
private theorem inner_cliffordTurn_symm (v₁ v₂ : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ ((cliffordTurn v₁ v₂).symm a) ((cliffordTurn v₁ v₂).symm b) = inner ℝ a b := by
  have h : 1 + v₁ ^ 2 + v₂ ^ 2 ≠ 0 := by positivity
  simp only [PiLp.inner_apply, cliffordTurn_symm_apply, Fin.sum_univ_three]
  simp [cliffordTurnMatrix]
  field_simp
  ring

/-- The frame is orthonormal for the round metric: scalar products of coordinate columns are
scalar products in `ℝ⁴`. -/
theorem inner_cliffordFrame_symm (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (w w' : TangentSpace (𝓡 3) p) :
    inner ℝ ((cliffordFrame p).symm w) ((cliffordFrame p).symm w') =
      inner ℝ (mvfderiv (𝓡 3)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p w)
        (mvfderiv (𝓡 3)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p
          w') := by
  have hw : w = Manifold.quatFrame p ((Manifold.quatFrame p).symm w) :=
    ((Manifold.quatFrame p).apply_symm_apply w).symm
  have hw' : w' = Manifold.quatFrame p ((Manifold.quatFrame p).symm w') :=
    ((Manifold.quatFrame p).apply_symm_apply w').symm
  conv_rhs => rw [hw, hw']
  rw [Manifold.mvfderiv_coe_quatFrame, Manifold.mvfderiv_coe_quatFrame,
    Manifold.inner_quatMul_quatMul, norm_eq_of_mem_sphere p, one_pow, one_mul]
  unfold cliffordFrame
  rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_trans_apply]
  exact inner_cliffordTurn_symm _ _ _ _

/-- The quadratic form `x₀² + x₁² - x₂² - x₃²` of `ℝ⁴`. -/
private noncomputable def cliffordQuad (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2

/-- The derivative of the quadratic form `x₀² + x₁² - x₂² - x₃²` at `x`. -/
private theorem hasFDerivAt_cliffordQuad (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt cliffordQuad
      ((2 • x 0 ^ (2 - 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) +
        (2 • x 1 ^ (2 - 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) -
        (2 • x 2 ^ (2 - 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) -
        (2 • x 3 ^ (2 - 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))) x := by
  have hp : ∀ k : Fin 4, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) => z k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) x := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  exact ((((hp 0).pow 2).add ((hp 1).pow 2)).sub ((hp 2).pow 2)).sub ((hp 3).pow 2)

/-- The derivative of the quadratic form `x₀² + x₁² - x₂² - x₃²` at `x` along `y`. -/
private theorem fderiv_cliffordQuad_apply (x y : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ cliffordQuad x y = 2 * (x 0 * y 0 + x 1 * y 1 - x 2 * y 2 - x 3 * y 3) := by
  rw [(hasFDerivAt_cliffordQuad x).fderiv]
  simp
  ring

/-- The height function is the restriction of the quadratic form to the sphere. -/
private theorem cliffordHeight_eq_comp : cliffordHeight =
    cliffordQuad ∘
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) :=
  rfl

/-- The quadratic form `x₀² + x₁² - x₂² - x₃²` is smooth. -/
private theorem contDiff_cliffordQuad : ContDiff ℝ ∞ cliffordQuad := by
  have hp : ∀ k : Fin 4, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => z k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  exact ((((hp 0).pow 2).add ((hp 1).pow 2)).sub ((hp 2).pow 2)).sub ((hp 3).pow 2)

/-- The height function is smooth. -/
theorem contMDiff_cliffordHeight : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ cliffordHeight := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  rw [cliffordHeight_eq_comp]
  exact contDiff_cliffordQuad.contMDiff.comp contMDiff_coe_sphere

/-- The derivatives of the height function along the vectors of the turned frame. -/
theorem frameGradient_cliffordFrame (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : Fin 3) :
    frameGradient (I := 𝓡 3) cliffordFrame cliffordHeight p i =
      ∑ k, cliffordTurnMatrix (cliffordV1 (p : EuclideanSpace ℝ (Fin 4)))
          (cliffordV2 (p : EuclideanSpace ℝ (Fin 4))) k i *
        cliffordQuatGradient (p : EuclideanSpace ℝ (Fin 4)) k := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p :=
    (contMDiff_coe_sphere p).mdifferentiableAt one_ne_zero
  have hq : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) cliffordQuad
      (p : EuclideanSpace ℝ (Fin 4)) :=
    (hasFDerivAt_cliffordQuad _).differentiableAt.mdifferentiableAt
  have h1 : mvfderiv (𝓡 3)
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p
      (cliffordFrame p (EuclideanSpace.single i 1)) =
      Manifold.quatMul (p : EuclideanSpace ℝ (Fin 4))
        (cliffordTurn (cliffordV1 (p : EuclideanSpace ℝ (Fin 4)))
          (cliffordV2 (p : EuclideanSpace ℝ (Fin 4))) (EuclideanSpace.single i 1)) :=
    Manifold.mvfderiv_coe_quatFrame p _
  unfold frameGradient
  rw [cliffordHeight_eq_comp, mfderiv_comp p hq hι, mfderiv_eq_fderiv]
  refine (congrArg (fderiv ℝ cliffordQuad (p : EuclideanSpace ℝ (Fin 4))) h1).trans ?_
  rw [fderiv_cliffordQuad_apply]
  simp only [Manifold.quatMul_apply_zero, Manifold.quatMul_apply_one, Manifold.quatMul_apply_two,
    Manifold.quatMul_apply_three, cliffordTurn_apply, Fin.sum_univ_three, cliffordQuatGradient]
  fin_cases i <;> simp <;> ring

/-- The first column of the rotation matrix, paired with a vector. -/
private theorem sum_cliffordTurnMatrix_zero (v₁ v₂ : ℝ) (f : Fin 3 → ℝ) :
    ∑ k, cliffordTurnMatrix v₁ v₂ k 0 * f k =
      ((1 - v₁ ^ 2 - v₂ ^ 2) * f 0 + 2 * v₂ * f 1 - 2 * v₁ * f 2) / (1 + v₁ ^ 2 + v₂ ^ 2) := by
  have h : (1 + v₁ ^ 2 + v₂ ^ 2) ≠ 0 := by positivity
  simp [cliffordTurnMatrix, Fin.sum_univ_three]
  field_simp
  ring

/-- The second column of the rotation matrix, paired with a vector. -/
private theorem sum_cliffordTurnMatrix_one (v₁ v₂ : ℝ) (f : Fin 3 → ℝ) :
    ∑ k, cliffordTurnMatrix v₁ v₂ k 1 * f k =
      (-(2 * v₂) * f 0 + (1 + v₁ ^ 2 - v₂ ^ 2) * f 1 + 2 * v₁ * v₂ * f 2) /
        (1 + v₁ ^ 2 + v₂ ^ 2) := by
  have h : (1 + v₁ ^ 2 + v₂ ^ 2) ≠ 0 := by positivity
  simp [cliffordTurnMatrix, Fin.sum_univ_three]
  field_simp

/-- The third column of the rotation matrix, paired with a vector. -/
private theorem sum_cliffordTurnMatrix_two (v₁ v₂ : ℝ) (f : Fin 3 → ℝ) :
    ∑ k, cliffordTurnMatrix v₁ v₂ k 2 * f k =
      (2 * v₁ * f 0 + 2 * v₁ * v₂ * f 1 + (1 - v₁ ^ 2 + v₂ ^ 2) * f 2) /
        (1 + v₁ ^ 2 + v₂ ^ 2) := by
  have h : (1 + v₁ ^ 2 + v₂ ^ 2) ≠ 0 := by positivity
  simp [cliffordTurnMatrix, Fin.sum_univ_three]
  field_simp

/-- The transposed rotation matrix preserves sums of squares. -/
private theorem sum_sq_sum_cliffordTurnMatrix (v₁ v₂ : ℝ) (f : Fin 3 → ℝ) :
    ∑ i, (∑ k, cliffordTurnMatrix v₁ v₂ k i * f k) ^ 2 = ∑ k, f k ^ 2 := by
  have h : (1 + v₁ ^ 2 + v₂ ^ 2) ≠ 0 := by positivity
  rw [Fin.sum_univ_three, sum_cliffordTurnMatrix_zero, sum_cliffordTurnMatrix_one,
    sum_cliffordTurnMatrix_two, Fin.sum_univ_three]
  field_simp
  ring

/-- The transposed rotation matrix preserves the first coordinate of vector products. -/
private theorem sum_cliffordTurnMatrix_cross (v₁ v₂ : ℝ) (f g : Fin 3 → ℝ) :
    (∑ k, cliffordTurnMatrix v₁ v₂ k 1 * f k) * (∑ k, cliffordTurnMatrix v₁ v₂ k 2 * g k) -
        (∑ k, cliffordTurnMatrix v₁ v₂ k 2 * f k) * (∑ k, cliffordTurnMatrix v₁ v₂ k 1 * g k) =
      ((1 - v₁ ^ 2 - v₂ ^ 2) * (f 1 * g 2 - f 2 * g 1) + 2 * v₂ * (f 2 * g 0 - f 0 * g 2) -
        2 * v₁ * (f 0 * g 1 - f 1 * g 0)) / (1 + v₁ ^ 2 + v₂ ^ 2) := by
  have h : (1 + v₁ ^ 2 + v₂ ^ 2) ≠ 0 := by positivity
  rw [sum_cliffordTurnMatrix_one, sum_cliffordTurnMatrix_two, sum_cliffordTurnMatrix_one,
    sum_cliffordTurnMatrix_two]
  field_simp
  ring

/-- On the Clifford torus the squares of the derivatives of the height function along the
vectors of the turned frame add up to `4`: the height function is regular there. -/
theorem sum_frameGradient_cliffordFrame_sq (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hp : cliffordHeight p = 0) :
    ∑ i, frameGradient (I := 𝓡 3) cliffordFrame cliffordHeight p i ^ 2 = 4 := by
  have hs := Manifold.sum_sq_of_mem_sphere_fin_four p
  unfold cliffordHeight at hp
  have h₁ : (p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 =
      1 / 2 := by
    linarith
  have h₂ : (p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 =
      1 / 2 := by
    linarith
  simp only [frameGradient_cliffordFrame]
  rw [sum_sq_sum_cliffordTurnMatrix, Fin.sum_univ_three]
  simp only [cliffordQuatGradient, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (16 * ((p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
    (p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) * h₁ + 8 * h₂

section Torus

variable {cA sA cB sB : ℝ} {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The polynomial values and the quaternion gradient at a point of the torus, in its angles. -/
private theorem cliffordTorus_values (hA : cA ^ 2 + sA ^ 2 = 1) (hB : cB ^ 2 + sB ^ 2 = 1)
    (hp : (p : EuclideanSpace ℝ (Fin 4)) = !₂[cA / √2, sA / √2, cB / √2, sB / √2]) :
    cliffordV1 (p : EuclideanSpace ℝ (Fin 4)) =
        -(cliffRe cA sA cB sB * (cA * sB - sA * cB) +
          cliffIm cA sA cB sB * (cA * cB + sA * sB)) ∧
      cliffordV2 (p : EuclideanSpace ℝ (Fin 4)) =
        cliffRe cA sA cB sB * (cA * cB + sA * sB) -
          cliffIm cA sA cB sB * (cA * sB - sA * cB) ∧
      cliffordQuatGradient (p : EuclideanSpace ℝ (Fin 4)) =
        ![0, -2 * (cA * cB + sA * sB), -2 * (cA * sB - sA * cB)] ∧
      (cA * cB + sA * sB) ^ 2 + (cA * sB - sA * cB) ^ 2 = 1 := by
  have hr : (√2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hr' : √2 * (√2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hx0 : (p : EuclideanSpace ℝ (Fin 4)) 0 = cA / √2 := by rw [hp]; rfl
  have hx1 : (p : EuclideanSpace ℝ (Fin 4)) 1 = sA / √2 := by rw [hp]; rfl
  have hx2 : (p : EuclideanSpace ℝ (Fin 4)) 2 = cB / √2 := by rw [hp]; rfl
  have hx3 : (p : EuclideanSpace ℝ (Fin 4)) 3 = sB / √2 := by rw [hp]; rfl
  have hW1 : cliffordW1 (p : EuclideanSpace ℝ (Fin 4)) = cliffRe cA sA cB sB := by
    rw [cliffordW1, cliffRe, hx0, hx1, hx2, hx3]
    linear_combination ((cA - cB) + 5 / 6 * (sA * cB + cA * sB)) * hr
  have hW2 : cliffordW2 (p : EuclideanSpace ℝ (Fin 4)) = cliffIm cA sA cB sB := by
    rw [cliffordW2, cliffIm, hx1, hx3]
    linear_combination (5 / 12 * (sA + sB)) * hr'
  have hc : 2 * ((p : EuclideanSpace ℝ (Fin 4)) 0 * (p : EuclideanSpace ℝ (Fin 4)) 2 +
      (p : EuclideanSpace ℝ (Fin 4)) 1 * (p : EuclideanSpace ℝ (Fin 4)) 3) =
      cA * cB + sA * sB := by
    rw [hx0, hx1, hx2, hx3]
    linear_combination (2 * (cA * cB + sA * sB)) * hr
  have hs : 2 * ((p : EuclideanSpace ℝ (Fin 4)) 0 * (p : EuclideanSpace ℝ (Fin 4)) 3 -
      (p : EuclideanSpace ℝ (Fin 4)) 1 * (p : EuclideanSpace ℝ (Fin 4)) 2) =
      cA * sB - sA * cB := by
    rw [hx0, hx1, hx2, hx3]
    linear_combination (2 * (cA * sB - sA * cB)) * hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cliffordV1, hW1, hW2, hs, hc]
  · rw [cliffordV2, hW1, hW2, hs, hc]
  · rw [cliffordQuatGradient, show -4 * ((p : EuclideanSpace ℝ (Fin 4)) 0 *
        (p : EuclideanSpace ℝ (Fin 4)) 2 + (p : EuclideanSpace ℝ (Fin 4)) 1 *
        (p : EuclideanSpace ℝ (Fin 4)) 3) = -2 * (cA * cB + sA * sB) by
        linear_combination (-2 : ℝ) * hc,
      show -4 * ((p : EuclideanSpace ℝ (Fin 4)) 0 * (p : EuclideanSpace ℝ (Fin 4)) 3 -
        (p : EuclideanSpace ℝ (Fin 4)) 1 * (p : EuclideanSpace ℝ (Fin 4)) 2) =
        -2 * (cA * sB - sA * cB) by linear_combination (-2 : ℝ) * hs]
  · linear_combination (cB ^ 2 + sB ^ 2) * hA + hB

/-- The derivatives of the height function along the turned frame at a point of the torus. -/
theorem frameGradient_cliffordFrame_torus (hA : cA ^ 2 + sA ^ 2 = 1) (hB : cB ^ 2 + sB ^ 2 = 1)
    (hp : (p : EuclideanSpace ℝ (Fin 4)) = !₂[cA / √2, sA / √2, cB / √2, sB / √2]) :
    frameGradient (I := 𝓡 3) cliffordFrame cliffordHeight p 0 =
        -4 * cliffRe cA sA cB sB /
          (1 + cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2) ∧
      frameGradient (I := 𝓡 3) cliffordFrame cliffordHeight p 1 =
        2 * cliffN1 cA sA cB sB / (1 + cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2) ∧
      frameGradient (I := 𝓡 3) cliffordFrame cliffordHeight p 2 =
        2 * cliffN2 cA sA cB sB / (1 + cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2) := by
  obtain ⟨hV1, hV2, hN, hD⟩ := cliffordTorus_values hA hB hp
  have hn : 1 + cliffordV1 (p : EuclideanSpace ℝ (Fin 4)) ^ 2 +
      cliffordV2 (p : EuclideanSpace ℝ (Fin 4)) ^ 2 =
      1 + cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2 := by
    rw [hV1, hV2]
    linear_combination (cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2) * hD
  refine ⟨?_, ?_, ?_⟩
  · rw [frameGradient_cliffordFrame, sum_cliffordTurnMatrix_zero, hn, hN]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hV1, hV2]
    linear_combination (-4 * cliffRe cA sA cB sB) * hD
  · rw [frameGradient_cliffordFrame, sum_cliffordTurnMatrix_one, hn, hN]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hV1, hV2, cliffN1]
    linear_combination (2 * (cA * cB + sA * sB) *
      (cliffRe cA sA cB sB ^ 2 - cliffIm cA sA cB sB ^ 2) -
      4 * cliffRe cA sA cB sB * cliffIm cA sA cB sB * (cA * sB - sA * cB)) * hD
  · rw [frameGradient_cliffordFrame, sum_cliffordTurnMatrix_two, hn, hN]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hV1, hV2, cliffN2]
    linear_combination (2 * (cA * sB - sA * cB) *
      (cliffRe cA sA cB sB ^ 2 - cliffIm cA sA cB sB ^ 2) +
      4 * cliffRe cA sA cB sB * cliffIm cA sA cB sB * (cA * cB + sA * sB)) * hD

/-- The scalar products of a tangent vector of the torus with the quaternion frame. -/
private theorem inner_cliffordTorus_quatMul (hA : cA ^ 2 + sA ^ 2 = 1) (hB : cB ^ 2 + sB ^ 2 = 1)
    (hp : (p : EuclideanSpace ℝ (Fin 4)) = !₂[cA / √2, sA / √2, cB / √2, sB / √2]) (a b : ℝ) :
    inner ℝ (a • (!₂[-sA / √2, cA / √2, 0, 0] : EuclideanSpace ℝ (Fin 4)) +
          b • (!₂[0, 0, -sB / √2, cB / √2] : EuclideanSpace ℝ (Fin 4)))
        (Manifold.quatMul (p : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1)) =
        (a - b) / 2 ∧
      inner ℝ (a • (!₂[-sA / √2, cA / √2, 0, 0] : EuclideanSpace ℝ (Fin 4)) +
          b • (!₂[0, 0, -sB / √2, cB / √2] : EuclideanSpace ℝ (Fin 4)))
        (Manifold.quatMul (p : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 1 1)) =
        -((a + b) * (cA * sB - sA * cB)) / 2 ∧
      inner ℝ (a • (!₂[-sA / √2, cA / √2, 0, 0] : EuclideanSpace ℝ (Fin 4)) +
          b • (!₂[0, 0, -sB / √2, cB / √2] : EuclideanSpace ℝ (Fin 4)))
        (Manifold.quatMul (p : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 2 1)) =
        (a + b) * (cA * cB + sA * sB) / 2 := by
  have hr : (√2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hp]
  refine ⟨?_, ?_, ?_⟩
  · simp [PiLp.inner_apply, Fin.sum_univ_four, Manifold.quatMul_apply_zero,
      Manifold.quatMul_apply_one, Manifold.quatMul_apply_two, Manifold.quatMul_apply_three]
    linear_combination (a * (sA ^ 2 + cA ^ 2) - b * (sB ^ 2 + cB ^ 2)) * hr + a / 2 * hA -
      b / 2 * hB
  · simp [PiLp.inner_apply, Fin.sum_univ_four, Manifold.quatMul_apply_zero,
      Manifold.quatMul_apply_one, Manifold.quatMul_apply_two, Manifold.quatMul_apply_three]
    linear_combination ((a + b) * (sA * cB - cA * sB)) * hr
  · simp [PiLp.inner_apply, Fin.sum_univ_four, Manifold.quatMul_apply_zero,
      Manifold.quatMul_apply_one, Manifold.quatMul_apply_two, Manifold.quatMul_apply_three]
    linear_combination ((a + b) * (cA * cB + sA * sB)) * hr

/-- The first coordinate in the turned frame of a tangent vector of the torus, and the quantity
which with it gives the angle from the combing to the vector. -/
theorem cliffordFrame_symm_torus (hA : cA ^ 2 + sA ^ 2 = 1) (hB : cB ^ 2 + sB ^ 2 = 1)
    (hp : (p : EuclideanSpace ℝ (Fin 4)) = !₂[cA / √2, sA / √2, cB / √2, sB / √2])
    {w : TangentSpace (𝓡 3) p} {a b : ℝ}
    (hw : mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p w =
      a • (!₂[-sA / √2, cA / √2, 0, 0] : EuclideanSpace ℝ (Fin 4)) +
        b • (!₂[0, 0, -sB / √2, cB / √2] : EuclideanSpace ℝ (Fin 4))) :
    (cliffordFrame p).symm w 0 =
        (a * cliffXA cA sA cB sB + b * cliffXB cA sA cB sB) /
          (2 * (1 + cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2)) ∧
      (cliffordFrame p).symm w 1 * frameGradient (I := 𝓡 3) cliffordFrame cliffordHeight p 2 -
          (cliffordFrame p).symm w 2 * frameGradient (I := 𝓡 3) cliffordFrame cliffordHeight p 1 =
        (b * cliffXA cA sA cB sB - a * cliffXB cA sA cB sB) /
          (1 + cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2) := by
  obtain ⟨hV1, hV2, hN, hD⟩ := cliffordTorus_values hA hB hp
  obtain ⟨hd0, hd1, hd2⟩ := inner_cliffordTorus_quatMul hA hB hp a b
  have hn : 1 + cliffordV1 (p : EuclideanSpace ℝ (Fin 4)) ^ 2 +
      cliffordV2 (p : EuclideanSpace ℝ (Fin 4)) ^ 2 =
      1 + cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2 := by
    rw [hV1, hV2]
    linear_combination (cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2) * hD
  have hc : ∀ i, (cliffordFrame p).symm w i =
      ∑ k, cliffordTurnMatrix (cliffordV1 (p : EuclideanSpace ℝ (Fin 4)))
          (cliffordV2 (p : EuclideanSpace ℝ (Fin 4))) k i *
        ![(a - b) / 2, -((a + b) * (cA * sB - sA * cB)) / 2,
          (a + b) * (cA * cB + sA * sB) / 2] k := by
    intro i
    rw [cliffordFrame_symm_apply, hw, Fin.sum_univ_three, Fin.sum_univ_three, hd0, hd1, hd2]
    rfl
  constructor
  · rw [hc, sum_cliffordTurnMatrix_zero, hn, ← div_div]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hV1, hV2, cliffXA, cliffXB]
    linear_combination ((a + b) * cliffIm cA sA cB sB -
      (cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2) * (a - b) / 2) * hD
  · rw [hc, hc, frameGradient_cliffordFrame, frameGradient_cliffordFrame, hN,
      sum_cliffordTurnMatrix_cross, hn]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hV1, hV2, cliffXA, cliffXB]
    linear_combination ((a + b) * (1 - (cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2) *
      ((cA * cB + sA * sB) ^ 2 + (cA * sB - sA * cB) ^ 2 + 1)) -
      2 * (a - b) * cliffIm cA sA cB sB) * hD

end Torus

end Kuperberg
