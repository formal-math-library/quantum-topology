/-
Splitting spaces and associativity maps of pointed fusion rules.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Pointed fusion rules with scalar associativity maps

The labels are the elements of a finite additive monoid `G`. The label `c` splits into `a b` in
one way when `a + b = c` and in no way otherwise, so the splitting space `V_c^{ab}` is `ℂ^n` with
`n` equal to `1` or to `0`. The associativity map `F_u^{xyz}` multiplies the only vector of the
tree basis by a scalar `ω x y z`. For `ω = 1` these are the data of the pointed fusion theory of
`G` with trivial associativity; other choices of `ω` serve as models in which one of the triangle
equations fails.

This file imports Mathlib only.
-/

open scoped DirectSum TensorProduct

noncomputable section

namespace PointedSplitting

/-- The Hilbert space `ℂ^1` is identified with `ℂ` by its coordinate. -/
def euclideanOne : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] ℂ where
  toLinearEquiv := (WithLp.linearEquiv 2 ℂ (Fin 1 → ℂ)).trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
    rfl

/-- The Hilbert space `ℂ^n` with `n = 1` is identified with `ℂ`. -/
def euclideanOfEqOne {n : ℕ} (h : n = 1) : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] ℂ :=
  h ▸ euclideanOne

/-- The vector of `ℂ^n` all of whose coordinates are `1`. -/
def ones (n : ℕ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun _ => 1

/-- The sum of the coordinates of a vector of `ℂ^n`, as a linear form. -/
def coordSum (n : ℕ) : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] ℂ :=
  ∑ i, (EuclideanSpace.proj i).toLinearMap

/-- The value of `coordSum` is the sum of the coordinates. -/
theorem coordSum_apply (n : ℕ) (ψ : EuclideanSpace ℂ (Fin n)) : coordSum n ψ = ∑ i, ψ i := by
  simp [coordSum]

/-- In `ℂ^0` the vector of ones is zero. -/
theorem ones_eq_zero {n : ℕ} (h : n = 0) : ones n = 0 := by
  subst h
  exact Subsingleton.elim _ _

/-- In `ℂ^1` the coordinates of the vector of ones sum to `1`. -/
theorem coordSum_ones {n : ℕ} (h : n = 1) : coordSum n (ones n) = 1 := by
  subst h
  simp [coordSum, ones]

/-- The identification of `ℂ^1` with `ℂ` sends the vector of ones to `1`. -/
theorem euclideanOfEqOne_symm_one {n : ℕ} (h : n = 1) : (euclideanOfEqOne h).symm 1 = ones n := by
  subst h
  change euclideanOne.symm 1 = ones 1
  rw [LinearIsometryEquiv.symm_apply_eq]
  rfl

/-- A vector of `ℂ^n` with `n ≤ 1` is the sum of its coordinates times the vector of ones. -/
theorem coordSum_smul_ones {n : ℕ} (h : n ≤ 1) (ψ : EuclideanSpace ℂ (Fin n)) :
    coordSum n ψ • ones n = ψ := by
  interval_cases n
  · exact Subsingleton.elim _ _
  · ext i
    fin_cases i
    simp [coordSum, ones]

/-- The linear map `ℂ^m ⊗ ℂ^n → ℂ^p ⊗ ℂ^q` that sends `ξ ⊗ η` to the product of the sums of the
coordinates of `ξ` and of `η`, times the tensor product of the two vectors of ones. -/
def block (m n p q : ℕ) : EuclideanSpace ℂ (Fin m) ⊗[ℂ] EuclideanSpace ℂ (Fin n) →ₗ[ℂ]
    EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q) :=
  ((TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map (coordSum m) (coordSum n)).smulRight
    (ones p ⊗ₜ[ℂ] ones q)

/-- The value of `block` on a pure tensor. -/
theorem block_tmul (m n p q : ℕ) (ξ : EuclideanSpace ℂ (Fin m)) (η : EuclideanSpace ℂ (Fin n)) :
    block m n p q (ξ ⊗ₜ[ℂ] η) = (coordSum m ξ * coordSum n η) • (ones p ⊗ₜ[ℂ] ones q) := by
  simp [block]

variable {G : Type*} [AddMonoid G] [Fintype G] [DecidableEq G]

/-- The splitting space `V_c^{ab}` of the pointed fusion rules of `G`: it is `ℂ` when
`a + b = c`, and zero otherwise. -/
abbrev Space (a b c : G) : Type :=
  EuclideanSpace ℂ (Fin (if a + b = c then 1 else 0))

/-- The number of splittings is at most one. -/
theorem ite_le_one (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by
  split_ifs <;> simp

omit [Fintype G] in
/-- Where there is no splitting every vector is zero. -/
theorem eq_zero_of_ne {a b c : G} (h : a + b ≠ c) (ψ : Space a b c) : ψ = 0 := by
  rw [← coordSum_smul_ones (ite_le_one _) ψ, ones_eq_zero (if_neg h), smul_zero]

/-- The associativity map `F_u^{xyz}` of the pointed fusion rules of `G` with scalar `ω x y z`:
on each pair of summands it is `ω x y z` times `block`. -/
def assoc (ω : G → G → G → ℂ) (x y z u : G) :
    (⨁ e, Space x y e ⊗[ℂ] Space e z u) →ₗ[ℂ] ⨁ f, Space x f u ⊗[ℂ] Space y z f :=
  DirectSum.toModule ℂ G _ fun _ => ∑ f, ω x y z •
    (DirectSum.lof ℂ G (fun f => Space x f u ⊗[ℂ] Space y z f) f ∘ₗ block _ _ _ _)

/-- The value of the associativity map on a pure tensor in one summand. -/
theorem assoc_lof_tmul (ω : G → G → G → ℂ) (x y z u e : G) (ξ : Space x y e) (η : Space e z u) :
    assoc ω x y z u (DirectSum.lof ℂ G (fun e => Space x y e ⊗[ℂ] Space e z u) e (ξ ⊗ₜ[ℂ] η)) =
      ∑ f, DirectSum.lof ℂ G (fun f => Space x f u ⊗[ℂ] Space y z f) f
        ((ω x y z * (coordSum _ ξ * coordSum _ η)) • (ones _ ⊗ₜ[ℂ] ones _)) := by
  rw [assoc, DirectSum.toModule_lof, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, block_tmul, ← map_smul, smul_smul]

/-- The map from right trees to left trees that is `ω x y z` times `block` on each pair of
summands. -/
def assocRev (ω : G → G → G → ℂ) (x y z u : G) :
    (⨁ f, Space x f u ⊗[ℂ] Space y z f) →ₗ[ℂ] ⨁ e, Space x y e ⊗[ℂ] Space e z u :=
  DirectSum.toModule ℂ G _ fun _ => ∑ e, ω x y z •
    (DirectSum.lof ℂ G (fun e => Space x y e ⊗[ℂ] Space e z u) e ∘ₗ block _ _ _ _)

/-- The value of the reverse map on a pure tensor in one summand. -/
theorem assocRev_lof_tmul (ω : G → G → G → ℂ) (x y z u f : G) (ξ : Space x f u)
    (η : Space y z f) :
    assocRev ω x y z u (DirectSum.lof ℂ G (fun f => Space x f u ⊗[ℂ] Space y z f) f (ξ ⊗ₜ[ℂ] η)) =
      ∑ e, DirectSum.lof ℂ G (fun e => Space x y e ⊗[ℂ] Space e z u) e
        ((ω x y z * (coordSum _ ξ * coordSum _ η)) • (ones _ ⊗ₜ[ℂ] ones _)) := by
  rw [assocRev, DirectSum.toModule_lof, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, block_tmul, ← map_smul, smul_smul]

/-- The associativity map with invertible scalars as an isomorphism. -/
def assocEquiv (ω : G → G → G → ℂˣ) (x y z u : G) :
    (⨁ e, Space x y e ⊗[ℂ] Space e z u) ≃ₗ[ℂ] ⨁ f, Space x f u ⊗[ℂ] Space y z f :=
  LinearEquiv.ofLinearMap (assoc (fun a b c => (ω a b c : ℂ)) x y z u)
    (assocRev (fun a b c => ((ω a b c)⁻¹ : ℂˣ)) x y z u)
    (DirectSum.linearMap_ext ℂ fun f => TensorProduct.ext' fun ξ η => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, assocRev_lof_tmul, map_sum]
      rw [Finset.sum_eq_single (x + y)]
      · rcases eq_or_ne (y + z) f with hf | hf
        · subst hf
          rcases eq_or_ne (x + (y + z)) u with hu | hu
          · subst hu
            rw [map_smul, map_smul, assoc_lof_tmul, Finset.sum_eq_single (y + z)]
            · rw [coordSum_ones (if_pos rfl), coordSum_ones (if_pos (add_assoc x y z)), mul_one,
                mul_one, ← map_smul, smul_smul, mul_right_comm, Units.inv_mul, one_mul, mul_smul,
                ← TensorProduct.tmul_smul, coordSum_smul_ones (ite_le_one _),
                TensorProduct.smul_tmul', coordSum_smul_ones (ite_le_one _)]
            · intro g _ hg
              rw [ones_eq_zero (n := if y + z = g then 1 else 0) (if_neg hg.symm),
                TensorProduct.tmul_zero, smul_zero, map_zero]
            · simp
          · rw [eq_zero_of_ne hu ξ]
            simp
        · rw [eq_zero_of_ne hf η]
          simp
      · intro e _ he
        rw [ones_eq_zero (n := if x + y = e then 1 else 0) (if_neg he.symm),
          TensorProduct.zero_tmul, smul_zero, map_zero, map_zero]
      · simp)
    (DirectSum.linearMap_ext ℂ fun e => TensorProduct.ext' fun ξ η => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, assoc_lof_tmul, map_sum]
      rw [Finset.sum_eq_single (y + z)]
      · rcases eq_or_ne (x + y) e with he | he
        · subst he
          rcases eq_or_ne (x + y + z) u with hu | hu
          · subst hu
            rw [map_smul, map_smul, assocRev_lof_tmul, Finset.sum_eq_single (x + y)]
            · rw [coordSum_ones (if_pos rfl), coordSum_ones (if_pos (add_assoc x y z).symm),
                mul_one, mul_one, ← map_smul, smul_smul, mul_right_comm, Units.mul_inv, one_mul,
                mul_smul, ← TensorProduct.tmul_smul, coordSum_smul_ones (ite_le_one _),
                TensorProduct.smul_tmul', coordSum_smul_ones (ite_le_one _)]
            · intro g _ hg
              rw [ones_eq_zero (n := if x + y = g then 1 else 0) (if_neg hg.symm),
                TensorProduct.zero_tmul, smul_zero, map_zero]
            · simp
          · rw [eq_zero_of_ne hu η]
            simp
        · rw [eq_zero_of_ne he ξ]
          simp
      · intro f _ hf
        rw [ones_eq_zero (n := if y + z = f then 1 else 0) (if_neg hf.symm),
          TensorProduct.tmul_zero, smul_zero, map_zero, map_zero]
      · simp)

/-- The value of the isomorphism is that of the map. -/
theorem assocEquiv_apply (ω : G → G → G → ℂˣ) (x y z u : G)
    (t : ⨁ e, Space x y e ⊗[ℂ] Space e z u) :
    assocEquiv ω x y z u t = assoc (fun a b c => (ω a b c : ℂ)) x y z u t :=
  rfl

/-- The fundamental triangle equation for the pointed rules: it holds for `x` and `w` when
`ω x 0 w = 1`. -/
theorem assoc_triangle (ω : G → G → G → ℂ) (x w u : G) (h : ω x 0 w = 1) (ψ : Space x w u) :
    assoc ω x 0 w u (DirectSum.lof ℂ G (fun e => Space x 0 e ⊗[ℂ] Space e w u) x
      ((euclideanOfEqOne (if_pos (add_zero x))).symm 1 ⊗ₜ[ℂ] ψ)) =
    DirectSum.lof ℂ G (fun f => Space x f u ⊗[ℂ] Space 0 w f) w
      (ψ ⊗ₜ[ℂ] (euclideanOfEqOne (if_pos (zero_add w))).symm 1) := by
  rw [assoc_lof_tmul, Finset.sum_eq_single w]
  · rw [euclideanOfEqOne_symm_one, euclideanOfEqOne_symm_one, coordSum_ones (if_pos (add_zero x)),
      h, one_mul, one_mul, TensorProduct.smul_tmul', coordSum_smul_ones (ite_le_one _)]
  · intro f _ hf
    rw [ones_eq_zero (n := if 0 + w = f then 1 else 0)
      (if_neg fun h' => hf ((zero_add w).symm.trans h').symm), TensorProduct.tmul_zero, smul_zero,
      map_zero]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

/-- The triangle equation with the vacuum on the left for the pointed rules: it holds for `x`
and `w` when `ω 0 x w = 1`. -/
theorem assoc_triangle_left (ω : G → G → G → ℂ) (x w u : G) (h : ω 0 x w = 1)
    (ψ : Space x w u) :
    assoc ω 0 x w u (DirectSum.lof ℂ G (fun e => Space 0 x e ⊗[ℂ] Space e w u) x
      ((euclideanOfEqOne (if_pos (zero_add x))).symm 1 ⊗ₜ[ℂ] ψ)) =
    DirectSum.lof ℂ G (fun f => Space 0 f u ⊗[ℂ] Space x w f) u
      ((euclideanOfEqOne (if_pos (zero_add u))).symm 1 ⊗ₜ[ℂ] ψ) := by
  rw [assoc_lof_tmul, Finset.sum_eq_single u]
  · rw [euclideanOfEqOne_symm_one, euclideanOfEqOne_symm_one, coordSum_ones (if_pos (zero_add x)),
      h, one_mul, one_mul, ← TensorProduct.tmul_smul, coordSum_smul_ones (ite_le_one _)]
  · intro f _ hf
    rw [ones_eq_zero (n := if 0 + f = u then 1 else 0)
      (if_neg fun h' => hf ((zero_add f).symm.trans h')), TensorProduct.zero_tmul, smul_zero,
      map_zero]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

/-- The triangle equation with the vacuum on the right for the pointed rules: it holds for `x`
and `w` when `ω x w 0 = 1`. -/
theorem assoc_triangle_right (ω : G → G → G → ℂ) (x w u : G) (h : ω x w 0 = 1)
    (ψ : Space x w u) :
    assoc ω x w 0 u (DirectSum.lof ℂ G (fun e => Space x w e ⊗[ℂ] Space e 0 u) u
      (ψ ⊗ₜ[ℂ] (euclideanOfEqOne (if_pos (add_zero u))).symm 1)) =
    DirectSum.lof ℂ G (fun f => Space x f u ⊗[ℂ] Space w 0 f) w
      (ψ ⊗ₜ[ℂ] (euclideanOfEqOne (if_pos (add_zero w))).symm 1) := by
  rw [assoc_lof_tmul, Finset.sum_eq_single w]
  · rw [euclideanOfEqOne_symm_one, euclideanOfEqOne_symm_one, coordSum_ones (if_pos (add_zero u)),
      h, one_mul, mul_one, TensorProduct.smul_tmul', coordSum_smul_ones (ite_le_one _)]
  · intro f _ hf
    rw [ones_eq_zero (n := if w + 0 = f then 1 else 0)
      (if_neg fun h' => hf ((add_zero w).symm.trans h').symm), TensorProduct.tmul_zero, smul_zero,
      map_zero]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

end PointedSplitting
