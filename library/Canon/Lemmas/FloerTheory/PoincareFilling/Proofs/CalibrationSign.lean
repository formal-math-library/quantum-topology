/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.EightResolution.CoreClass
import Canon.Lemmas.Manifold.SphereProductCupSquare
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The sign of a calibration

A calibration of the resolution of the `E₈` singularity records a sign `w`, the value of the
cross term of the two rulings on a chain representing the complex orientation at the origin of
`O(-2)`. This sign is one: with the orientations of the two factors of a cube fixed, the same
chain carries a relative cocycle of square `-2`, and the classes of the zero section compare the
two computations. In particular the self-intersection of every sphere of the resolution is `-2`.

## Main results

* `Manifold3.EightResolution.exists_relativeCocycle_cup_eq_neg_two`: the cocycle of square `-2`.
* `Manifold3.EightResolution.Calibration.w_eq_one`: the sign is one.
-/

open Set Topology Filter Module AlgebraicTopology ComplexConjugate
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace EightResolution

/-! ### The reflected cube -/

/-- The linear map changing the signs of the second and the fourth coordinate. -/
def flipCoords : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q 0, -q 1, q 2, -q 3]
      invFun := fun q => !₂[q 0, -q 1, q 2, -q 3]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      left_inv := fun q => by ext i; fin_cases i <;> simp
      right_inv := fun q => by ext i; fin_cases i <;> simp }

/-- The linear map changing the sign of the second coordinate of the plane. -/
def flipSecond : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q 0, -q 1]
      invFun := fun q => !₂[q 0, -q 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      left_inv := fun q => by ext i; fin_cases i <;> simp
      right_inv := fun q => by ext i; fin_cases i <;> simp }

/-- The reflection of the cube that fixes its centre. -/
def cubeReflection : C(EuclideanSpace ℝ (Fin 4), EuclideanSpace ℝ (Fin 4)) :=
  ⟨fun q => flipCoords q + !₂[0, 6 / 5, 0, 2 / 5], by fun_prop⟩

/-- The reflection of a square about the height `k`. -/
def squareReflection (k : ℝ) : C(EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun u => flipSecond u + !₂[0, 2 * k], by fun_prop⟩

/-- The reflection of a square in coordinates. -/
theorem squareReflection_apply (k : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    squareReflection k u = !₂[u 0, 2 * k - u 1] := by
  ext i
  fin_cases i <;> simp [squareReflection, flipSecond]; ring

/-- The reflection of a square fixes the points at its height. -/
theorem squareReflection_self (a k : ℝ) : squareReflection k !₂[a, k] = !₂[a, k] := by
  rw [squareReflection_apply]
  ext i
  fin_cases i <;> simp; ring

/-- The reflection of a square is an involution. -/
theorem squareReflection_squareReflection (k : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    squareReflection k (squareReflection k u) = u := by
  rw [squareReflection_apply, squareReflection_apply]
  ext i
  fin_cases i <;> simp

/-- The derivative of the reflection of a square. -/
theorem hasFDerivAt_squareReflection (k : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (squareReflection k)
      (flipSecond : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) u :=
  (flipSecond.hasFDerivAt).add_const _

/-- The determinant of the change of sign of one coordinate of the plane. -/
theorem det_flipSecond :
    LinearMap.det (flipSecond.toLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = -1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, flipSecond]

/-- The determinant of the change of sign of two coordinates. -/
theorem det_flipCoords :
    LinearMap.det (flipCoords.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_succ_row_zero]
  simp [LinearMap.toMatrix_apply, flipCoords, Matrix.det_fin_three, Fin.succAbove]

/-! ### The derivative of the coordinates at the origin -/

/-- The derivative of the left inverse of the coordinates at the origin. -/
def cubeInverseDeriv : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (32 : ℝ) • !₂[v.2.re, v.2.im, v.1.re - v.2.re, -v.1.im - v.2.im]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }

/-- A scalar multiple of a map which vanishes at the origin. -/
theorem hasFDerivAt_mul_of_eq_zero {f : ℂ × ℂ → ℝ} {g : ℂ × ℂ → ℂ} {g' : ℂ × ℂ →L[ℝ] ℂ}
    (hf : DifferentiableAt ℝ f 0) (hg : HasFDerivAt g g' 0) (h0 : g 0 = 0) :
    HasFDerivAt (fun p => (f p : ℂ) * g p) (f 0 • g') 0 := by
  refine ((hf.hasFDerivAt.smul hg).congr_of_eventuallyEq ?_).congr_fderiv ?_
  · exact Eventually.of_forall fun p => (Complex.real_smul (x := f p) (z := g p)).symm
  · ext v <;> simp [h0]

/-- The left inverse of the coordinates has the derivative `cubeInverseDeriv` at the origin. -/
theorem hasFDerivAt_cubeInverse : HasFDerivAt cubeInverse cubeInverseDeriv 0 := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) 0 := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℂ × ℂ => p.2) (ContinuousLinearMap.snd ℝ ℂ ℂ) 0 := hasFDerivAt_snd
  have hns : DifferentiableAt ℝ (fun p : ℂ × ℂ => Complex.normSq p.2) 0 :=
    (((Complex.reCLM.differentiableAt.comp 0 h2.differentiableAt).mul
      (Complex.reCLM.differentiableAt.comp 0 h2.differentiableAt)).add
      ((Complex.imCLM.differentiableAt.comp 0 h2.differentiableAt).mul
        (Complex.imCLM.differentiableAt.comp 0 h2.differentiableAt))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => Complex.normSq_apply _)
  have hf : DifferentiableAt ℝ (fun p : ℂ × ℂ => 2 / (1 - Complex.normSq p.2)) 0 :=
    (((hns.const_sub 1).inv (by simp)).const_mul 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  have hr : DifferentiableAt ℝ (fun p : ℂ × ℂ => (1 + Complex.normSq p.2)⁻¹) 0 :=
    ((differentiableAt_const (1 : ℝ)).add hns).inv (by simp)
  have hk : DifferentiableAt ℝ (fun p : ℂ × ℂ => (4 * (p.2 * p.1).re -
      (1 + Complex.normSq p.2)⁻¹ * (Complex.normSq p.2 - 1))⁻¹) 0 :=
    (((differentiableAt_const (4 : ℝ)).mul (Complex.reCLM.differentiableAt.comp 0
      (h2.differentiableAt.mul h1.differentiableAt))).sub (hr.mul (hns.sub_const 1))).inv (by simp)
  have hd := hasFDerivAt_mul_of_eq_zero hf h2 rfl
  have hh := ((((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp (0 : ℂ × ℂ) h1).sub
    ((h2.pow 2).mul h1)).const_mul (2 : ℂ)).sub
      (hasFDerivAt_mul_of_eq_zero hr (h2.const_mul (2 : ℂ)) (by simp))
  have he := hasFDerivAt_mul_of_eq_zero hk hh (by simp)
  refine hasFDerivWithinAt_univ.1 ((hasFDerivWithinAt_piLp 2).2 fun i =>
    hasFDerivWithinAt_univ.2 ?_)
  fin_cases i
  · refine (((Complex.reCLM.hasFDerivAt.comp 0 hd).const_mul (16 : ℝ)).add_const
      (4 / 5 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [cubeInverseDeriv]
    ring
  · refine (((Complex.imCLM.hasFDerivAt.comp 0 hd).const_mul (16 : ℝ)).add_const
      (3 / 5 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [cubeInverseDeriv]
    ring
  · refine (((Complex.reCLM.hasFDerivAt.comp 0 he).const_mul (16 : ℝ)).add_const
      (2 / 5 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [cubeInverseDeriv]
    ring
  · refine (((Complex.imCLM.hasFDerivAt.comp 0 he).const_mul (16 : ℝ)).add_const
      (1 / 5 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [cubeInverseDeriv]
    ring

/-- The derivative of the left inverse reverses orientation. -/
theorem det_cubeInverseDeriv_neg :
    LinearMap.det ((cubeInverseDeriv : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).comp
      (coordinates.symm.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℂ × ℂ)) < 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_succ_row_zero]
  simp [LinearMap.toMatrix_apply, cubeInverseDeriv, coordinates, Matrix.det_fin_three,
    Fin.succAbove]

/-- The derivative at the origin of the chart of the plane in the complex coordinates. -/
theorem hasFDerivAt_extChartAt_mk :
    HasFDerivAt (fun p => extChartAt (𝓡∂ 4) (Plane.mk 0) (Plane.mk p))
      (coordinates : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) 0 := by
  have hexp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) =>
      WithLp.toLp 2 (Function.update x.ofLp 0 (Real.exp (x 0))))
      (ContinuousLinearMap.id ℝ _) (coordinates 0) := by
    rw [map_zero]
    refine ((hasStrictFDerivAt_piLp 2).2 fun i => ?_).hasFDerivAt
    have hi : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => x i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) 0 :=
      PiLp.hasStrictFDerivAt_apply 2 0 i
    rcases eq_or_ne i 0 with rfl | h
    · simpa [ContinuousLinearMap.comp_id] using hi.exp
    · simpa [Function.update_of_ne h, ContinuousLinearMap.comp_id] using hi
  exact hexp.comp (0 : ℂ × ℂ) coordinates.hasFDerivAt

/-- The complex orientation at the origin of the plane is the standard one in coordinates. -/
theorem orientation_toFun_mk_zero :
    Plane.orientation.toFun (Plane.mk 0) =
      (Manifold.Orientation.euclidean 4).toFun 0 := by
  have hmk : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) Plane.mk (0 : ℂ × ℂ) :=
    Plane.contMDiff_mk.mdifferentiableAt (by simp)
  have h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) Plane.standard).PreservesAt
      Plane.orientation Plane.mk (0 : ℂ × ℂ) :=
    Manifold.Orientation.PreservesAt.of_comp_left (g := Plane.coe) (Plane.preserves_coe _)
      (Manifold.Orientation.preservesAt_id _ _)
      ((Plane.contMDiff_coe _).mdifferentiableAt (by simp)) hmk
  obtain ⟨A, hA, hAo⟩ := h
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) Plane.mk (0 : ℂ × ℂ)
      (coordinates : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    ⟨Plane.continuous_mk.continuousAt, hasFDerivAt_extChartAt_mk.hasFDerivWithinAt⟩
  have hA' : A = coordinates.toLinearEquiv :=
    LinearEquiv.ext fun v => (hA v).trans (DFunLike.congr_fun hd.mfderiv v)
  rw [← hAo, hA']
  change _ = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
  change _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
    (finCongr coordinates.toLinearEquiv.finrank_eq)
    (_root_.Orientation.map _ coordinates.toLinearEquiv Plane.standard) = _
  rw [Plane.standard, ← Basis.orientation_map, ← Basis.orientation_reindex,
    ← Basis.orientation_reindex]
  congr 1
  refine Basis.eq_of_apply_eq fun i => ?_
  simp

/-! ### The cocycle of square minus two -/

/-- The reflection of the cube in coordinates. -/
theorem cubeReflection_apply (q : EuclideanSpace ℝ (Fin 4)) :
    cubeReflection q = !₂[q 0, 6 / 5 - q 1, q 2, 2 / 5 - q 3] := by
  ext i
  fin_cases i <;> simp [cubeReflection, flipCoords] <;> ring

/-- The reflected affine simplex of the cube lies in the domain of the coordinates. -/
theorem cubeReflection_affine_cubeVertex_mem (t : stdSimplex ℝ (Fin (4 + 1))) :
    cubeReflection (SingularSimplex.affine
      (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4))) t) ∈ cubeDomain := by
  have hb : ∀ j : Fin 4,
      0 ≤ (SingularSimplex.affine (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4))) t) j ∧
      (SingularSimplex.affine (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4))) t) j
        ≤ 1 := by
    intro j
    rw [Manifold.FlatTorus.affine_cubeVertex_apply]
    exact ⟨Manifold.FlatTorus.tailSum_nonneg t.2.1 _,
      (Manifold.FlatTorus.tailSum_le_sum t.2.1 _).trans_eq t.2.2⟩
  generalize SingularSimplex.affine (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4))) t = u
    at hb
  have e : ∀ i, cubeReflection u i = ![u 0, 6 / 5 - u 1, u 2, 2 / 5 - u 3] i := fun i => by
    rw [cubeReflection_apply]
  simp only [cubeDomain, mem_ofPred_eq, shiftDot, firstShift, secondShift, e, Matrix.cons_val,
    Complex.mul_re, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
  nlinarith [hb 0, hb 1, hb 2, hb 3]

/-- At its centre a parametrisation near a pole is differentiable with bijective derivative, and
followed by the outward normal it has the orientation of the sign of the pole: the normalising
factor only moves the two partial derivatives along the normal. -/
theorem poleParam_centre_orientation (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ^ 2 = 1)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hx : (x : EuclideanSpace ℝ (Fin 3)) = s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :
    MDifferentiableAt (𝓡 2) (𝓡 2) (Quadric.poleParam c s hs) c ∧
      Function.Bijective (mfderiv (𝓡 2) (𝓡 2) (Quadric.poleParam c s hs) c) ∧
      ((Manifold.Orientation.euclidean 2).PreservesAt (Manifold.sphereOrientation 2)
        (Quadric.poleParam c s hs) c ↔ 0 < s) := by
  obtain ⟨L, hL⟩ := Quadric.exists_hasFDerivAt_extChartAt_poleParam c hs x hx
  have hd : HasMFDerivAt (𝓡 2) (𝓡 2) (Quadric.poleParam c s hs) c
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    refine ⟨(Quadric.poleParam c s hs).continuous.continuousAt, ?_⟩
    have hc : Quadric.poleParam c s hs c = x :=
      Subtype.ext ((Quadric.poleParam_self c hs).trans hx.symm)
    rw [writtenInExtChartAt, hc]
    simp [Function.comp_def, chartAt_self_eq] at hL ⊢
    exact hL.hasFDerivWithinAt
  refine ⟨hd.mdifferentiableAt, by rw [hd.mfderiv]; exact L.bijective, ?_⟩
  have hv : HasFDerivAt (Quadric.poleVec c s) ((1 / 16 : ℝ) • Quadric.equatorIncl) c :=
    (((Quadric.equatorIncl.hasFDerivAt.comp c ((hasFDerivAt_id c).sub_const c)).const_smul
      (1 / 16 : ℝ)).add_const _).congr_fderiv (by simp)
  have hn : HasFDerivAt (fun u => ‖Quadric.poleVec c s u‖⁻¹ • Quadric.poleVec c s u) _ c :=
    ((hv.differentiableAt.norm ℝ (norm_pos_iff.1 (Quadric.norm_poleVec_pos c hs c))).inv
      (Quadric.norm_poleVec_pos c hs c).ne').hasFDerivAt.fun_smul hv
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 2 hd.mdifferentiableAt,
    show (fun u => (Quadric.poleParam c s hs u : EuclideanSpace ℝ (Fin 3))) =
      fun u => ‖Quadric.poleVec c s u‖⁻¹ • Quadric.poleVec c s u from rfl, hn.fderiv,
    Quadric.poleParam_self, Quadric.poleVec_self,
    show ∀ (y : EuclideanSpace ℝ (Fin 3)) (f : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      (Fin.cons y f : Fin 3 → EuclideanSpace ℝ (Fin 3)) = ![y, f 0, f 1] from fun y f =>
        funext fun i => by fin_cases i <;> rfl,
    Pi.inv_apply, Quadric.norm_poleVec_self c hs, Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, Quadric.equatorIncl_apply]

/-- The two parametrisations of the sphere composed with the reflections: their centres, their
derivatives and their behaviour on the orientations. -/
theorem exists_reflectedParams :
    ∃ (g₁ g₂ : C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (L₁ L₂ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ q, (pairParam (cubeReflection q)).1 = g₁ !₂[q 0, q 1]) ∧
      (∀ q, (pairParam (cubeReflection q)).2 = g₂ !₂[q 2, q 3]) ∧
      g₁ !₂[4 / 5, 3 / 5] = Quadric.southPole ∧
      (∀ u, g₁ u = Quadric.southPole → u = !₂[4 / 5, 3 / 5]) ∧
      g₂ !₂[2 / 5, 1 / 5] = Quadric.northPole ∧
      (∀ u, g₂ u = Quadric.northPole → u = !₂[2 / 5, 1 / 5]) ∧
      HasFDerivAt (fun u => extChartAt (𝓡 2) Quadric.southPole (g₁ u))
        (L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) !₂[4 / 5, 3 / 5] ∧
      HasFDerivAt (fun u => extChartAt (𝓡 2) Quadric.northPole (g₂ u))
        (L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) !₂[2 / 5, 1 / 5] ∧
      (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.sphereOrientation 2)
        g₁ !₂[4 / 5, 3 / 5] ∧
      (Manifold.Orientation.euclidean 2).PreservesAt (-Manifold.sphereOrientation 2)
        g₂ !₂[2 / 5, 1 / 5] := by
  let g₁ : C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    firstParam.comp (squareReflection (3 / 5))
  let g₂ : C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    secondParam.comp (squareReflection (1 / 5))
  have hS : (Quadric.southPole : EuclideanSpace ℝ (Fin 3)) =
      (-1 : ℝ) • EuclideanSpace.single 2 1 := by simp [Quadric.southPole]
  have hN' : (Quadric.northPole : EuclideanSpace ℝ (Fin 3)) =
      (1 : ℝ) • EuclideanSpace.single 2 1 := by simp [Quadric.northPole]
  have hr₁ := squareReflection_self (4 / 5) (3 / 5)
  have hr₂ := squareReflection_self (2 / 5) (1 / 5)
  have hg₁ : g₁ !₂[4 / 5, 3 / 5] = Quadric.southPole := by
    change firstParam (squareReflection (3 / 5) _) = _
    rw [hr₁]
    exact Subtype.ext ((Quadric.poleParam_self _ (by norm_num)).trans hS.symm)
  have hg₂ : g₂ !₂[2 / 5, 1 / 5] = Quadric.northPole := by
    change secondParam (squareReflection (1 / 5) _) = _
    rw [hr₂]
    exact Subtype.ext ((Quadric.poleParam_self _ (by norm_num)).trans hN'.symm)
  have hg₁' : ∀ u, g₁ u = Quadric.southPole → u = !₂[4 / 5, 3 / 5] := fun u hu => by
    have hu' : firstParam (squareReflection (3 / 5) u) = Quadric.southPole := hu
    have h1 : squareReflection (3 / 5) u = firstCentre :=
      Quadric.eq_of_poleParam_eq firstCentre (by norm_num)
        ((congrArg Subtype.val hu').trans hS)
    rw [firstCentre] at h1
    rw [← squareReflection_squareReflection (3 / 5) u, h1, hr₁]
  have hg₂' : ∀ u, g₂ u = Quadric.northPole → u = !₂[2 / 5, 1 / 5] := fun u hu => by
    have hu' : secondParam (squareReflection (1 / 5) u) = Quadric.northPole := hu
    have h1 : squareReflection (1 / 5) u = secondCentre :=
      Quadric.eq_of_poleParam_eq secondCentre (by norm_num)
        ((congrArg Subtype.val hu').trans hN')
    rw [secondCentre] at h1
    rw [← squareReflection_squareReflection (1 / 5) u, h1, hr₂]
  obtain ⟨L₁, hL₁⟩ := Quadric.exists_hasFDerivAt_extChartAt_poleParam firstCentre
    (by norm_num : (-1 : ℝ) ^ 2 = 1) Quadric.southPole hS
  obtain ⟨L₂, hL₂⟩ := Quadric.exists_hasFDerivAt_extChartAt_poleParam secondCentre
    (by norm_num : (1 : ℝ) ^ 2 = 1) Quadric.northPole hN'
  have hL₁' : HasFDerivAt (fun u => extChartAt (𝓡 2) Quadric.southPole (g₁ u))
      ((flipSecond.trans L₁ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] _) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) !₂[4 / 5, 3 / 5] :=
    (HasFDerivAt.comp _ (by rw [hr₁]; exact hL₁) (hasFDerivAt_squareReflection _ _) :)
  have hL₂' : HasFDerivAt (fun u => extChartAt (𝓡 2) Quadric.northPole (g₂ u))
      ((flipSecond.trans L₂ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] _) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) !₂[2 / 5, 1 / 5] :=
    (HasFDerivAt.comp _ (by rw [hr₂]; exact hL₂) (hasFDerivAt_squareReflection _ _) :)
  have hflip : ∀ (k : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      (Manifold.Orientation.euclidean 2).PreservesAt (-Manifold.Orientation.euclidean 2)
        (squareReflection k) u := by
    intro k u
    refine ⟨flipSecond.toLinearEquiv, fun v => ?_, ?_⟩
    · rw [mfderiv_eq_fderiv, (hasFDerivAt_squareReflection k u).fderiv]
      rfl
    · change _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr rfl)
        (_root_.Orientation.map _ flipSecond.toLinearEquiv
          ((Manifold.Orientation.euclidean 2).toFun u)) =
        -(Manifold.Orientation.euclidean 2).toFun u
      rw [finCongr_refl, _root_.Orientation.reindex_refl]
      exact (_root_.Orientation.map_eq_neg_iff_det_neg
        ((Manifold.Orientation.euclidean 2).toFun u) flipSecond.toLinearEquiv
        (Fintype.card_fin _)).2 (det_flipSecond ▸ neg_one_lt_zero)
  have hdiff : ∀ (k : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      MDifferentiableAt (𝓡 2) (𝓡 2) (squareReflection k) u := fun k u =>
    (hasFDerivAt_squareReflection k u).differentiableAt.mdifferentiableAt
  have hor₁ : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.sphereOrientation 2)
      g₁ !₂[4 / 5, 3 / 5] := by
    obtain ⟨hm, hbij, hiff⟩ := poleParam_centre_orientation firstCentre
      (by norm_num : (-1 : ℝ) ^ 2 = 1) Quadric.southPole hS
    have hneg : (Manifold.Orientation.euclidean 2).PreservesAt (-Manifold.sphereOrientation 2)
        firstParam firstCentre :=
      (Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 2)
        (Manifold.sphereOrientation 2) hbij).resolve_left fun h => absurd (hiff.1 h) (by norm_num)
    have h1 : (-Manifold.Orientation.euclidean 2).PreservesAt (Manifold.sphereOrientation 2)
        firstParam (squareReflection (3 / 5) !₂[4 / 5, 3 / 5]) := by
      rw [hr₁]
      exact Manifold.Orientation.preservesAt_neg_left_iff.2 hneg
    exact h1.comp (hflip _ _) (by rw [hr₁]; exact hm) (hdiff _ _)
  have hor₂ : (Manifold.Orientation.euclidean 2).PreservesAt (-Manifold.sphereOrientation 2)
      g₂ !₂[2 / 5, 1 / 5] := by
    obtain ⟨hm, -, hiff⟩ := poleParam_centre_orientation secondCentre
      (by norm_num : (1 : ℝ) ^ 2 = 1) Quadric.northPole hN'
    have h1 : (-Manifold.Orientation.euclidean 2).PreservesAt (-Manifold.sphereOrientation 2)
        secondParam (squareReflection (1 / 5) !₂[2 / 5, 1 / 5]) := by
      rw [hr₂]
      exact (hiff.2 one_pos).neg
    exact h1.comp (hflip _ _) (by rw [hr₂]; exact hm) (hdiff _ _)
  refine ⟨g₁, g₂, flipSecond.trans L₁, flipSecond.trans L₂, fun q => congrArg firstParam ?_,
    fun q => congrArg secondParam ?_, hg₁, hg₁', hg₂, hg₂', hL₁', hL₂', hor₁, hor₂⟩
  · rw [cubeReflection_apply, squareReflection_apply]
    ext i
    fin_cases i <;> simp; norm_num
  · rw [cubeReflection_apply, squareReflection_apply]
    ext i
    fin_cases i <;> simp; norm_num

/-- A chain of `O(-2)` that represents the complex orientation at the origin carries a relative
cocycle of cup square `-2`. -/
theorem exists_relativeCocycle_cup_eq_neg_two {c c₀ : singularChain Ruled 4}
    (hc₀ : Manifold.IsLocalCycleAt Ruled.orientation c₀ (Ruled.inr 0))
    (hc : singularChainBoundary Ruled 4 c ∈ singularChainsIn Ruled Ruled.zeroSectionᶜ 3)
    (h : HomologousRel {Ruled.inr 0}ᶜ c c₀) :
    ∃ κ : relativeCocycles ℝ Ruled ℝ Ruled.zeroSectionᶜ 2,
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 κ.1 κ.1) c = -2 := by
  -- the reflected coordinates
  set q₀ := Manifold.FlatTorus.cubeCentre 4 with hq₀def
  have hRq₀ : cubeReflection q₀ = q₀ := by
    rw [cubeReflection_apply]
    ext i
    fin_cases i <;> simp [q₀, Manifold.FlatTorus.cubeCentre_apply] <;> norm_num
  let D : Set (EuclideanSpace ℝ (Fin 4)) := cubeReflection ⁻¹' cubeDomain
  let gP : EuclideanSpace ℝ (Fin 4) → Plane := fun q => Plane.mk (cubePoint (cubeReflection q))
  have hq₀ : q₀ ∈ cubeDomain := by
    simp [q₀, cubeDomain, shiftDot, shift_centre.1]
  have hgc : ContinuousOn gP D := fun q hq =>
    (Plane.continuous_mk.continuousAt.comp ((differentiableAt_cubePoint hq).continuousAt.comp
      cubeReflection.continuous.continuousAt)).continuousWithinAt
  have hg0 : gP q₀ = Plane.mk 0 := by
    simp only [gP, hRq₀]
    exact congrArg Plane.mk cubePoint_centre
  have huniq : ∀ q ∈ D, gP q = Plane.mk 0 → q = q₀ := by
    intro q hq hqe
    have h1 : cubePoint (cubeReflection q) = cubePoint q₀ := by
      rw [cubePoint_centre]
      exact congrArg Plane.coe hqe
    have h2 : cubeReflection q = cubeReflection q₀ := by
      rw [hRq₀, ← cubeInverse_cubePoint hq, h1, cubeInverse_cubePoint hq₀]
    exact flipCoords.injective (add_right_cancel h2)
  -- the derivative
  have hF := (differentiableAt_cubePoint hq₀).hasFDerivAt
  have hG : HasFDerivAt cubeInverse cubeInverseDeriv (cubePoint q₀) :=
    cubePoint_centre ▸ hasFDerivAt_cubeInverse
  have hid : cubeInverseDeriv.comp (fderiv ℝ cubePoint q₀) = ContinuousLinearMap.id ℝ _ :=
    (hG.comp q₀ hF).unique ((hasFDerivAt_id q₀).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_cubeDomain.mem_nhds hq₀) fun q hq => cubeInverse_cubePoint hq))
  set M : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ((coordinates : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp (fderiv ℝ cubePoint q₀) :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) with hM
  have hdetM : LinearMap.det M < 0 := by
    have h1 : ((cubeInverseDeriv : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).comp
        (coordinates.symm.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℂ × ℂ)).comp M =
          LinearMap.id := by
      ext1 v
      have h' := DFunLike.congr_fun hid v
      simpa [M] using h'
    have h2 := congrArg LinearMap.det h1
    rw [LinearMap.det_comp, LinearMap.det_id] at h2
    nlinarith [det_cubeInverseDeriv_neg]
  set N := M ∘ₗ (flipCoords.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) with hN
  have hdetN : LinearMap.det N < 0 := by
    rw [hN, LinearMap.det_comp, det_flipCoords, mul_one]
    exact hdetM
  let L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearMap.equivOfDetNeZero N hdetN.ne).toContinuousLinearEquiv
  have hL : HasFDerivAt (fun q => extChartAt (𝓡∂ 4) (Plane.mk 0) (gP q))
      (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) q₀ := by
    have hR : HasFDerivAt cubeReflection
        (flipCoords : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) q₀ :=
      (flipCoords.hasFDerivAt).add_const _
    have hmk : HasFDerivAt (fun p => extChartAt (𝓡∂ 4) (Plane.mk 0) (Plane.mk p))
        (coordinates : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) (cubePoint (cubeReflection q₀)) := by
      rw [hRq₀, cubePoint_centre]
      exact hasFDerivAt_extChartAt_mk
    have hF' : HasFDerivAt cubePoint (fderiv ℝ cubePoint q₀) (cubeReflection q₀) := by
      rw [hRq₀]
      exact hF
    exact (hmk.comp q₀ (hF'.comp q₀ hR)).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [L, N, M, LinearMap.equivOfDetNeZero])
  obtain ⟨B, hB1, hB2⟩ := Manifold.FlatTorus.exists_basis_cubeVertex (d := 4) one_pos
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ
      (TangentSpace (𝓡∂ 4) (Plane.mk 0)) := B.map L.toLinearEquiv
  have hb : ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) (k : Fin (4 + 1)),
      (k : ℕ) = i + 1 → b i = L (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4)) k -
        Manifold.FlatTorus.cubeVertex 1 0) := by
    intro i k hk
    have h := hB1 i k hk
    rw [one_smul] at h
    exact (Basis.map_apply B L.toLinearEquiv i).trans (congrArg L h)
  have hor : b.orientation = -Plane.orientation.toFun (Plane.mk 0) := by
    refine (Basis.orientation_map B L.toLinearEquiv).trans ?_
    rw [hB2, orientation_toFun_mk_zero]
    exact (_root_.Orientation.map_eq_neg_iff_det_neg
      ((Manifold.Orientation.euclidean 4).toFun 0) L.toLinearEquiv (Fintype.card_fin _)).2 hdetN
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hD : D ∈ 𝓝 q₀ :=
    (isOpen_cubeDomain.preimage cubeReflection.continuous).mem_nhds (by simpa [D, hRq₀] using hq₀)
  have hloc := Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq (o := Plane.orientation) hfin
    hgc hD hg0 (Plane.isInteriorPoint _) huniq L hL
    (Manifold.FlatTorus.cubeVertex 1) cubeReflection_affine_cubeVertex_mem stdSimplex.barycenter
    (fun k => lt_of_lt_of_eq (by positivity)
      (stdSimplex.barycenter_apply (𝕜 := ℝ) (X := Fin (4 + 1)) k).symm)
    Manifold.FlatTorus.affine_cubeVertex_one_barycenter b hb (-1) (Or.inr ⟨hor, rfl⟩)
  -- the chain in `O(-2)`
  have : IsManifold (𝓡∂ 4) 1 Ruled := IsManifold.of_le (n := ∞) (by simp)
  let ι : C(Plane, Ruled) := ⟨ruledGluing.inr, ruledGluing.continuous_inr⟩
  have hι := Manifold.OpenGluing.isLocalDiffeomorphAt_inr (I := 𝓡∂ 4) isSmooth_ruledGluing
    (Plane.mk (0 : ℂ × ℂ))
  have hpush : Manifold.IsLocalCycleAt Ruled.orientation
      (singularChainPush 4 ι (Finsupp.single
        (affineSimplexOn hgc (Manifold.FlatTorus.cubeVertex 1)
          cubeReflection_affine_cubeVertex_mem) (-1))) (Ruled.inr 0) :=
    Manifold.IsLocalCycleAt.push hfin ι (Plane.isInteriorPoint _)
      (baseStage.isInteriorPoint (Ruled.inr 0))
      (hι.contMDiffAt.mdifferentiableAt (by simp)) (Ruled.preserves_inr _)
      (fun y hy => ruledGluing.inr_injective hy) hloc
  have hint : (𝓡∂ 4).IsInteriorPoint (Ruled.inr 0 : Ruled) :=
    baseStage.isInteriorPoint (Ruled.inr 0)
  have hrel := homologousRel_pairMap (h.trans
    (Manifold.IsLocalCycleAt.homologousRel hfin hint hc₀ hpush))
  have hcube : singularChainPush 4 Ruled.pairMap (singularChainPush 4 ι (Finsupp.single
      (affineSimplexOn hgc (Manifold.FlatTorus.cubeVertex 1)
        cubeReflection_affine_cubeVertex_mem) (-1))) =
      (-1 : ℤ) • affineChain (pairParam.comp cubeReflection)
        (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4))) := by
    rw [singularChainPush_single, singularChainPush_single, affineChain, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    congr 1
    refine SingularSimplex.ext_toMap fun t => ?_
    exact pairMap_cubePoint (cubeReflection_affine_cubeVertex_mem t)
  rw [hcube] at hrel
  obtain ⟨g₁, g₂, L₁, L₂, hp₁, hp₂, hg₁, hg₁', hg₂, hg₂', hL₁, hL₂, hor₁, hor₂⟩ :=
    exists_reflectedParams
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace
    (Manifold.sphereOrientation 2) (n := 2) finrank_euclideanSpace_fin
  obtain ⟨κ, hκ, -⟩ := Manifold.exists_relativeCocycle_cochainCup_eq_of_sphere_prod
    Ruled.pairMap (S := Ruled.zeroSectionᶜ)
    (fun w hw => Ruled.pairMap_mem_antidiagonalCompl_iff.2 hw) hc
    (x₁ := Quadric.southPole) (x₂ := Quadric.northPole)
    (by simp [Quadric.southPole, Quadric.northPole])
    (pairParam.comp cubeReflection) g₁ g₂ hp₁ hp₂ hg₁ hg₁' hg₂ hg₂' L₁ L₂ hL₁ hL₂
    hor₁ hor₂ hrel hμ
  exact ⟨κ, hκ.trans (by norm_num)⟩

/-! ### The sign -/

/-- **The sign of a calibration is one.** -/
theorem Calibration.w_eq_one (C : Calibration) {c : singularChain Ruled 4}
    (hc : singularChainBoundary Ruled 4 c ∈ singularChainsIn Ruled Ruled.zeroSectionᶜ 3)
    (h : HomologousRel {Ruled.inr 0}ᶜ c C.c₀) : C.w = 1 := by
  obtain ⟨κ, hκ⟩ := exists_relativeCocycle_cup_eq_neg_two C.isLocalCycleAt_c₀ hc h
  obtain ⟨hθθ, haθ, hθa⟩ := C.cup_values c hc h
  set θR := singularCochainMap ℝ ℝ 2 Ruled.pairMap C.θ with hθR
  set aR := singularCochainMap ℝ ℝ 2 Ruled.pairMap C.a with haR
  have hθR0 : singularCoboundary ℝ Ruled ℝ 2 θR = 0 := by
    rw [hθR, ← singularCochainMap_singularCoboundary, C.coboundary_θ, map_zero]
  have haR0 : singularCoboundary ℝ Ruled ℝ 2 aR = 0 := by
    rw [haR, ← singularCochainMap_singularCoboundary, C.coboundary_a, map_zero]
  have hθRv : IsVanishingOn θR Ruled.zeroSectionᶜ :=
    (C.vanishing_θ.singularCochainMap ℝ Ruled.pairMap).mono
      fun x hx => Ruled.pairMap_mem_antidiagonalCompl_iff.2 hx
  have hκv : IsVanishingOn κ.1 Ruled.zeroSectionᶜ :=
    mem_relativeCochains_iff_isVanishingOn.1 κ.2.1
  have hκ0 : singularCoboundary ℝ Ruled ℝ 2 κ.1 = 0 := κ.2.2
  let B : singularCochain Ruled ℝ 2 → singularCochain Ruled ℝ 2 → ℝ := fun x y =>
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 x y) c
  -- every cocycle is a multiple of `aR` up to a coboundary
  let val : singularCochain Ruled ℝ 2 → ℝ := fun x =>
    Finsupp.linearCombination ℤ x (singularChainPush 2 Ruled.sectionMap C.μ)
  have haval : val aR = 1 := by
    have he : Ruled.pairMap.comp Ruled.sectionMap = (ContinuousMap.id _).prodMk
        (Ruled.tiltMap.comp Ruled.sectionMap) :=
      ContinuousMap.ext fun y => Prod.ext (Ruled.baseMap_sectionMap y) rfl
    change Finsupp.linearCombination ℤ aR _ = 1
    rw [haR, linearCombination_singularCochainMap_eq, ← singularChainPush_comp, he, C.a_graph]
  have hsplit : ∀ x : singularCochain Ruled ℝ 2, singularCoboundary ℝ Ruled ℝ 2 x = 0 →
      ∃ χ, x = val x • aR + singularCoboundary ℝ Ruled ℝ 1 χ := by
    intro x hx
    obtain ⟨χ, hχ⟩ := exists_coboundary_eq_of_zeroSection C (φ := x - val x • aR)
      (by rw [map_sub, map_smul, hx, haR0, smul_zero, sub_zero])
      (by
        rw [linearCombination_sub_cochain, linearCombination_smul_cochain]
        change val x - val x • val aR = 0
        rw [haval, smul_eq_mul, mul_one, sub_self])
    exact ⟨χ, by rw [← hχ, add_sub_cancel]⟩
  have hleft : ∀ x y : singularCochain Ruled ℝ 2, singularCoboundary ℝ Ruled ℝ 2 x = 0 →
      singularCoboundary ℝ Ruled ℝ 2 y = 0 → IsVanishingOn y Ruled.zeroSectionᶜ →
      B x y = val x * B aR y := by
    intro x y hx hy hyv
    obtain ⟨χ, hχ⟩ := hsplit x hx
    have h0 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        (singularCoboundary ℝ Ruled ℝ 1 χ) y) c = 0 :=
      Manifold.IntersectionForm.linearCombination_cochainCupAux_coboundary_left
        (S := Ruled.zeroSectionᶜ) (p := 1) (q := 2) (N := 4) rfl hc χ hy
        (hyv.cochainCupAux_right (LinearMap.mul ℝ ℝ) 1 (1 + 2) χ)
    change Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 x y) c = _
    conv_lhs => rw [hχ]
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      linearCombination_add_cochain, linearCombination_smul_cochain, h0, add_zero, smul_eq_mul]
  have hθaval : B θR aR = C.w := by
    change Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 θR aR) c = _
    rw [hθR, haR, ← singularCochainMap_cochainCup, linearCombination_singularCochainMap_eq, hθa]
  have haθval : B aR θR = C.w := by
    change Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 aR θR) c = _
    rw [hθR, haR, ← singularCochainMap_cochainCup, linearCombination_singularCochainMap_eq, haθ]
  have hθθval : B θR θR = -2 * C.w := by
    change Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 θR θR) c = _
    rw [hθR, ← singularCochainMap_cochainCup, linearCombination_singularCochainMap_eq, hθθ]
  have hw : C.w ≠ 0 := by rcases C.w_eq with h | h <;> rw [h] <;> norm_num
  have hs : val θR = -2 := by
    refine mul_right_cancel₀ hw ?_
    rw [← hθθval, hleft θR θR hθR0 hθR0 hθRv, haθval]
  -- the value of `θ` on the new class from the right
  obtain ⟨χ, hχ⟩ := hsplit κ.1 hκ0
  have hθκ : B θR κ.1 = val κ.1 * C.w := by
    have h0 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        θR (singularCoboundary ℝ Ruled ℝ 1 χ)) c = 0 :=
      Manifold.IntersectionForm.linearCombination_cochainCupAux_coboundary_right
        (S := Ruled.zeroSectionᶜ) (p := 2) (q := 1) (N := 4) rfl hc χ hθR0
        (hθRv.cochainCupAux_left (LinearMap.mul ℝ ℝ) 1 (2 + 1) χ)
    change Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 θR κ.1) c = _
    conv_lhs => rw [hχ]
    rw [map_add, map_smul,
      linearCombination_add_cochain, linearCombination_smul_cochain, h0, add_zero, smul_eq_mul]
    exact congrArg (val κ.1 * ·) hθaval
  have h1 := hleft θR κ.1 hθR0 hκ0 hκv
  rw [hθκ, hs] at h1
  have h2 : B κ.1 κ.1 = val κ.1 * B aR κ.1 := hleft κ.1 κ.1 hκ0 hκ0 hκv
  have hκ' : B κ.1 κ.1 = -2 := hκ
  rw [hκ'] at h2
  refine C.w_eq.resolve_right fun hneg => ?_
  rw [hneg] at h1
  have h3 : val κ.1 * val κ.1 = -4 := by linear_combination -2 * h2 - val κ.1 * h1
  nlinarith [mul_self_nonneg (val κ.1)]

end EightResolution

end Manifold3
