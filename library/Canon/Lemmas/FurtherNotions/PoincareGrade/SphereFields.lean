/-
Polynomials among the vector-valued functions of the three-sphere.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.SphereSpectrum
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFields
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Mathlib.RingTheory.Finiteness.Bilinear

/-!
# Polynomials on the three-sphere

On the smooth functions of the three-sphere with values in a Euclidean space `P` there are the
derivatives along the quaternion frame and the products with the linear functions.  The
polynomials of degree less than `n` are a subspace `polynomials P n`, and on those of degree at
most `n` the Laplace operator is `n (n + 2)` up to polynomials of smaller degree.

## Main definitions and results

* `FurtherNotions.PoincareGrade.polynomials`: the polynomials of degree less than `n`.
* `FurtherNotions.PoincareGrade.laplacian_sub_smul_mem`: the Laplace operator on them.
-/

open Module InstantonFloer.Closed FarTopology.InstantonClosed
open scoped Manifold ContDiff RealInnerProductSpace
open Manifold (RoundThree)

noncomputable section

namespace FurtherNotions.PoincareGrade

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

variable (P) in
/-- The smooth functions of the three-sphere with values in `P`. -/
abbrev SphereFields : Type _ := FrameFields sphereModel.isFrame P

/-- The derivative along a field of the frame. -/
def along (a : Fin 3) : End ℝ (SphereFields P) where
  toFun u := FrameFields.mk _ _ (contMDiff_frameDeriv_sphereModel a u.contMDiff)
  map_add' u v := FrameFields.ext' <| funext fun _ =>
    Manifold.frameDeriv_fun_add sphereModel.toFun a (u.contMDiff.mdifferentiableAt (by simp))
      (v.contMDiff.mdifferentiableAt (by simp))
  map_smul' c u := FrameFields.ext' <| funext fun _ =>
    Manifold.frameDeriv_clm_apply sphereModel.toFun a (c • ContinuousLinearMap.id ℝ P)
      (u.contMDiff.mdifferentiableAt (by simp))

/-- A linear function is smooth on the three-sphere. -/
theorem contMDiff_inner_left (η : EuclideanSpace ℝ (Fin 4)) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x : RoundThree => ⟪η, x.1⟫ :=
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  (innerSL ℝ η).contMDiff.comp contMDiff_coe_sphere

variable (P) in
/-- The product with the linear function of a vector. -/
def height : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] SphereFields P →ₗ[ℝ] SphereFields P :=
  LinearMap.mk₂ ℝ (fun η u => FrameFields.mk _ _ ((contMDiff_inner_left η).smul u.contMDiff))
    (fun _ _ _ => FrameFields.ext' <| funext fun _ => by simp [inner_add_left, add_smul])
    (fun _ _ _ => FrameFields.ext' <| funext fun _ => by simp [real_inner_smul_left, mul_smul])
    (fun _ _ _ => FrameFields.ext' <| funext fun _ => smul_add _ _ _)
    (fun _ _ _ => FrameFields.ext' <| funext fun _ => smul_comm _ _ _)

/-- The value of a product. -/
theorem height_apply (η : EuclideanSpace ℝ (Fin 4)) (u : SphereFields P) (x : RoundThree) :
    height P η u x = ⟪η, x.1⟫ • u x := rfl

/-- The products with two linear functions commute. -/
theorem height_height (η ξ : EuclideanSpace ℝ (Fin 4)) (u : SphereFields P) :
    height P η (height P ξ u) = height P ξ (height P η u) :=
  FrameFields.ext' <| funext fun _ => smul_comm _ _ _

/-- The product with a unit of the frame from the right. -/
def turn (a : Fin 3) : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Manifold.quatMulRight (EuclideanSpace.single a 1)

/-- A unit has square `-1`. -/
theorem turn_turn (a : Fin 3) (η : EuclideanSpace ℝ (Fin 4)) : turn a (turn a η) = -η := by
  ext k
  fin_cases a <;> fin_cases k <;>
    simp [turn, Manifold.quatMulRight_apply, Manifold.quatMul_apply_zero,
      Manifold.quatMul_apply_one, Manifold.quatMul_apply_two, Manifold.quatMul_apply_three]

/-- The product with a unit is skew. -/
theorem inner_turn (a : Fin 3) (η ξ : EuclideanSpace ℝ (Fin 4)) :
    ⟪η, turn a ξ⟫ = -⟪turn a η, ξ⟫ := by
  fin_cases a <;>
    · simp [turn, Manifold.quatMulRight_apply, Manifold.quatMul_apply_zero,
        Manifold.quatMul_apply_one, Manifold.quatMul_apply_two, Manifold.quatMul_apply_three,
        PiLp.inner_apply, Fin.sum_univ_four]
      ring

/-- The rule of Leibniz for a linear function. -/
theorem along_height (a : Fin 3) (η : EuclideanSpace ℝ (Fin 4)) (u : SphereFields P) :
    along a (height P η u) = height P η (along a u) - height P (turn a η) u := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine FrameFields.ext' (funext fun x => ?_)
  refine (Manifold.frameDeriv_fun_bilin sphereModel.toFun a (ContinuousLinearMap.lsmul ℝ ℝ)
    ((contMDiff_inner_left η).mdifferentiableAt (by simp))
    (u.contMDiff.mdifferentiableAt (x := x) (by simp))).trans ?_
  have h : Manifold.frameDeriv sphereModel.toFun a (fun y : RoundThree => ⟪η, y.1⟫) x =
      -⟪turn a η, x.1⟫ := by
    refine (Manifold.frameDeriv_clm_apply sphereModel.toFun a (innerSL ℝ η)
      ((contMDiff_coe_sphere x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))).trans ?_
    rw [← inner_turn]
    exact congrArg (fun v => ⟪η, v⟫) (Manifold.mvfderiv_coe_quatFrame x (EuclideanSpace.single a 1))
  rw [h]
  simp only [ContinuousLinearMap.lsmul_apply, FrameFields.coe_sub, Pi.sub_apply, height_apply,
    neg_smul]
  rw [neg_add_eq_sub]
  rfl

/-- The gradients of two linear functions. -/
theorem sum_height_turn (η ξ : EuclideanSpace ℝ (Fin 4)) (u : SphereFields P) :
    ∑ a, height P (turn a η) (height P (turn a ξ) u) =
      ⟪η, ξ⟫ • u - height P η (height P ξ u) := by
  refine FrameFields.ext' (funext fun x => ?_)
  have hx : (x.1 0) ^ 2 + (x.1 1) ^ 2 + (x.1 2) ^ 2 + (x.1 3) ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere x
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
    simpa using h
  have key : ∑ a, ⟪turn a η, x.1⟫ * ⟪turn a ξ, x.1⟫ = ⟪η, ξ⟫ - ⟪η, x.1⟫ * ⟪ξ, x.1⟫ := by
    simp [turn, Manifold.quatMulRight_apply, Manifold.quatMul_apply_zero,
      Manifold.quatMul_apply_one, Manifold.quatMul_apply_two, Manifold.quatMul_apply_three,
      PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three]
    linear_combination (η 0 * ξ 0 + η 1 * ξ 1 + η 2 * ξ 2 + η 3 * ξ 3) * hx
  simp only [Fin.sum_univ_three, FrameFields.coe_add, FrameFields.coe_sub, FrameFields.coe_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, height_apply, smul_smul, ← add_smul, ← sub_smul]
    at key ⊢
  rw [key]

variable (P) in
/-- The product of the gradients with a linear function. -/
def steepness (η : EuclideanSpace ℝ (Fin 4)) : End ℝ (SphereFields P) :=
  -∑ a, height P (turn a η) ∘ₗ along a

variable (P) in
/-- The Laplace operator, with the sign that makes it non-negative. -/
def laplacian : End ℝ (SphereFields P) := -∑ a, along a ∘ₗ along a

/-- The gradients of two linear functions and a third factor. -/
theorem steepness_height (η ξ : EuclideanSpace ℝ (Fin 4)) (u : SphereFields P) :
    steepness P η (height P ξ u) =
      height P ξ (steepness P η u) + ⟪η, ξ⟫ • u - height P η (height P ξ u) := by
  rw [add_sub_assoc, ← sum_height_turn]
  simp only [steepness, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    along_height, map_sub, map_neg, map_sum, Finset.sum_sub_distrib, neg_sub]
  rw [neg_add_eq_sub]
  exact congrArg _ (Finset.sum_congr rfl fun a _ => height_height _ _ _)

/-- The Laplace operator on the product with a linear function. -/
theorem laplacian_height (η : EuclideanSpace ℝ (Fin 4)) (u : SphereFields P) :
    laplacian P (height P η u) =
      height P η (laplacian P u) + (3 : ℝ) • height P η u - (2 : ℝ) • steepness P η u := by
  simp only [laplacian, steepness, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply,
    along_height, map_sub, map_neg, Fin.sum_univ_three, turn_turn, map_add]
  module

variable (P) in
/-- A vector as a constant function. -/
def constant : P →ₗ[ℝ] SphereFields P where
  toFun p := FrameFields.mk _ (fun _ => p) contMDiff_const
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of a constant function. -/
@[simp]
theorem constant_apply (p : P) (x : RoundThree) : constant P p x = p := rfl

variable (P) in
/-- The constant functions. -/
def constants : Submodule ℝ (SphereFields P) := LinearMap.range (constant P)

variable (P) in
/-- The polynomials of degree less than `n`. -/
def polynomials : ℕ → Submodule ℝ (SphereFields P)
  | 0 => ⊥
  | n + 1 => constants P ⊔ Submodule.map₂ (height P) ⊤ (polynomials n)

/-- Constants have degree zero. -/
theorem constants_le (n : ℕ) : constants P ≤ polynomials P (n + 1) := le_sup_left

/-- The product with a linear function raises the degree by at most one. -/
theorem height_mem (η : EuclideanSpace ℝ (Fin 4)) {n : ℕ} {u : SphereFields P}
    (hu : u ∈ polynomials P n) : height P η u ∈ polynomials P (n + 1) :=
  Submodule.mem_sup_right (Submodule.apply_mem_map₂ _ trivial hu)

/-- A subspace with the constants and the products contains the polynomials. -/
theorem polynomials_succ_le {n : ℕ} {S : Submodule ℝ (SphereFields P)} (h0 : constants P ≤ S)
    (h1 : ∀ η, ∀ u ∈ polynomials P n, height P η u ∈ S) : polynomials P (n + 1) ≤ S :=
  sup_le h0 (Submodule.map₂_le.2 fun η _ u hu => h1 η u hu)

/-- The degrees filter the polynomials. -/
theorem monotone_polynomials : Monotone (polynomials P) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact bot_le
  | succ n ih => exact polynomials_succ_le (constants_le _) fun η u hu => height_mem η (ih hu)

instance [FiniteDimensional ℝ P] (n : ℕ) : FiniteDimensional ℝ (polynomials P n) := by
  refine Module.Finite.iff_fg.2 ?_
  induction n with
  | zero => exact Submodule.fg_bot
  | succ n ih =>
    have : Module.Finite ℝ (constants P) := by unfold constants; infer_instance
    exact (Module.Finite.iff_fg.1 this).sup (Module.Finite.fg_top.map₂ _ ih)

/-- Constants have no derivative. -/
theorem along_eq_zero {u : SphereFields P} (hu : u ∈ constants P) (a : Fin 3) : along a u = 0 := by
  obtain ⟨p, rfl⟩ := hu
  exact FrameFields.ext' <| funext fun x => Manifold.frameDeriv_fun_const _ a p x

/-- Derivatives do not raise the degree. -/
theorem along_mem (a : Fin 3) {n : ℕ} {u : SphereFields P} (hu : u ∈ polynomials P n) :
    along a u ∈ polynomials P n := by
  induction n generalizing u with
  | zero => exact (Submodule.mem_bot ℝ).2 (by rw [(Submodule.mem_bot ℝ).1 hu, map_zero])
  | succ n ih =>
    refine polynomials_succ_le (S := (polynomials P (n + 1)).comap (along a)) (fun v hv => ?_)
      (fun η v hv => ?_) hu
    · exact Submodule.mem_comap.2 (by rw [along_eq_zero hv]; exact zero_mem _)
    · rw [Submodule.mem_comap, along_height]
      exact Submodule.sub_mem _ (height_mem η (ih hv)) (height_mem _ hv)

/-- The gradients up to smaller degree. -/
theorem steepness_add_smul_mem (η : EuclideanSpace ℝ (Fin 4)) {n : ℕ} {u : SphereFields P}
    (hu : u ∈ polynomials P (n + 1)) :
    steepness P η u + (n : ℝ) • height P η u ∈ polynomials P (n + 1) := by
  induction n generalizing u with
  | zero =>
    refine polynomials_succ_le (S := (polynomials P 1).comap
      (steepness P η + ((0 : ℕ) : ℝ) • height P η)) (fun v hv => ?_) (fun ξ v hv => ?_) hu
    · simp [steepness, along_eq_zero hv]
    · rw [(Submodule.mem_bot ℝ).1 hv, map_zero]
      exact zero_mem _
  | succ n ih =>
    refine polynomials_succ_le (S := (polynomials P (n + 2)).comap
      (steepness P η + ((n + 1 : ℕ) : ℝ) • height P η)) (fun v hv => ?_) (fun ξ v hv => ?_) hu
    · have h : steepness P η v = 0 := by simp [steepness, along_eq_zero hv]
      rw [Submodule.mem_comap, LinearMap.add_apply, h, zero_add]
      exact Submodule.smul_mem _ _ (monotone_polynomials (by omega : 2 ≤ n + 2)
        (height_mem η (constants_le 0 hv)))
    · have h : steepness P η (height P ξ v) + ((n + 1 : ℕ) : ℝ) • height P η (height P ξ v) =
          height P ξ (steepness P η v + (n : ℝ) • height P η v) + ⟪η, ξ⟫ • v := by
        rw [steepness_height, map_add, map_smul, height_height ξ η]
        push_cast
        module
      rw [Submodule.mem_comap, LinearMap.add_apply, LinearMap.smul_apply, h]
      exact Submodule.add_mem _ (height_mem ξ (ih hv))
        (Submodule.smul_mem _ _ (monotone_polynomials (n + 1).le_succ hv))

/-- **The Laplace operator up to smaller degree.** -/
theorem laplacian_sub_smul_mem {n : ℕ} {u : SphereFields P} (hu : u ∈ polynomials P (n + 1)) :
    laplacian P u - ((n : ℝ) * (n + 2)) • u ∈ polynomials P n := by
  induction n generalizing u with
  | zero =>
    refine polynomials_succ_le (S := (polynomials P 0).comap
      (laplacian P - (((0 : ℕ) : ℝ) * ((0 : ℕ) + 2)) • LinearMap.id)) (fun v hv => ?_)
      (fun ξ v hv => ?_) hu
    · simp [laplacian, along_eq_zero hv]
    · rw [(Submodule.mem_bot ℝ).1 hv, map_zero]
      exact zero_mem _
  | succ n ih =>
    refine polynomials_succ_le (S := (polynomials P (n + 1)).comap
      (laplacian P - (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) + 2)) • LinearMap.id)) (fun v hv => ?_)
      (fun ξ v hv => ?_) hu
    · have h : laplacian P v = 0 := by simp [laplacian, along_eq_zero hv]
      rw [Submodule.mem_comap, LinearMap.sub_apply, h, zero_sub]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (constants_le n hv))
    · have h : laplacian P (height P ξ v) -
            (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) + 2)) • height P ξ v =
          height P ξ (laplacian P v - ((n : ℝ) * (n + 2)) • v) -
            (2 : ℝ) • (steepness P ξ v + (n : ℝ) • height P ξ v) := by
        rw [laplacian_height, map_sub, map_smul]
        push_cast
        module
      rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, h]
      exact Submodule.sub_mem _ (height_mem ξ (ih hv))
        (Submodule.smul_mem _ _ (steepness_add_smul_mem ξ hv))

end FurtherNotions.PoincareGrade
