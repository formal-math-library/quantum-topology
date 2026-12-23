/-
The derivations of the cross product of the imaginary octonions.
-/
import Canon.Published2.Octonion.CrossProduct

/-!
# Derivations of the cross product of the imaginary octonions

* `Published2.Octonion.cross_cross_add`: the identity of the double cross product.
* `Published2.Octonion.octDerivation_mulVec`: the matrix `D(s, t)` as a linear map.
* `Published2.Octonion.octDerivation_mem`: the matrix `D(s, t)` is a skew-symmetric derivation of
  the cross product.
* `Published2.Octonion.commutator_mem`: these derivations are closed under the commutator.
-/

open LieSuperalgebraB Matrix

namespace Published2.Octonion

variable {K : Type*} [Field K]

/-- The cross product by the explicit formula of the library. -/
theorem cross_apply (u v : Fin 7 → K) : cross K u v = octCross u v := rfl

/-- The cross product is antisymmetric. -/
theorem cross_swap (u v : Fin 7 → K) : cross K v u = -cross K u v := by
  rw [cross_apply, cross_apply, octCross_eq, octCross_eq]
  ext a
  fin_cases a <;> simp <;> ring

/-- The triple product is cyclic. -/
theorem dotProduct_cross (x y z : Fin 7 → K) : x ⬝ᵥ cross K y z = z ⬝ᵥ cross K x y := by
  rw [cross_apply, cross_apply, octCross_eq, octCross_eq]
  simp [dotProduct, Fin.sum_univ_seven]
  ring

/-- The identity of the double cross product. -/
theorem cross_cross_add (x y z : Fin 7 → K) :
    cross K x (cross K y z) + cross K y (cross K x z) =
      (x ⬝ᵥ z) • y + (y ⬝ᵥ z) • x - (2 * x ⬝ᵥ y) • z := by
  simp only [cross_apply, octCross_eq]
  ext a
  fin_cases a <;> simp [dotProduct, Fin.sum_univ_seven] <;> ring

/-- The matrix `D(s, t)` as a linear map. -/
theorem octDerivation_mulVec (s t x : Fin 7 → K) : octDerivation s t *ᵥ x =
    cross K (cross K s t) x + (3 : K) • cross K s (cross K t x) + (3 * s ⬝ᵥ t) • x -
      (3 * t ⬝ᵥ x) • s := by
  let f : (Fin 7 → K) →ₗ[K] (Fin 7 → K) :=
    cross K (cross K s t) + (3 : K) • (cross K s ∘ₗ cross K t) + (3 * s ⬝ᵥ t) • LinearMap.id -
      (3 : K) • (dotProductBilin K K t).smulRight s
  have hf : (octDerivation s t).mulVecLin = f := by
    refine LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.single_apply, mulVecLin_apply, mulVec_single_one]
    have h : (octDerivation s t).col b =
        cross K (cross K s t) (Pi.single b 1) + (3 : K) • cross K s (cross K t (Pi.single b 1)) +
          (3 * s ⬝ᵥ t) • Pi.single b 1 - (3 * t b) • s := rfl
    rw [h]
    simp [f, mul_smul]
  rw [← mulVecLin_apply, hf]
  simp [f, mul_smul]

/-- The matrix `D(s, t)` is additive in `s`. -/
theorem octDerivation_add_left (s s' t : Fin 7 → K) :
    octDerivation (s + s') t = octDerivation s t + octDerivation s' t :=
  toLin'.injective <| LinearMap.ext fun x => by
    simp only [toLin'_apply, octDerivation_mulVec, map_add, LinearMap.add_apply,
      add_dotProduct]
    module

/-- The matrix `D(s, t)` is homogeneous in `s`. -/
theorem octDerivation_smul_left (c : K) (s t : Fin 7 → K) :
    octDerivation (c • s) t = c • octDerivation s t :=
  toLin'.injective <| LinearMap.ext fun x => by
    simp only [toLin'_apply, octDerivation_mulVec, map_smul, LinearMap.smul_apply,
      smul_dotProduct, smul_eq_mul]
    module

/-- The matrix `D(s, t)` is additive in `t`. -/
theorem octDerivation_add_right (s t t' : Fin 7 → K) :
    octDerivation s (t + t') = octDerivation s t + octDerivation s t' :=
  toLin'.injective <| LinearMap.ext fun x => by
    simp only [toLin'_apply, octDerivation_mulVec, map_add, LinearMap.add_apply,
      dotProduct_add, add_dotProduct]
    module

/-- The matrix `D(s, t)` is homogeneous in `t`. -/
theorem octDerivation_smul_right (c : K) (s t : Fin 7 → K) :
    octDerivation s (c • t) = c • octDerivation s t :=
  toLin'.injective <| LinearMap.ext fun x => by
    simp only [toLin'_apply, octDerivation_mulVec, map_smul, LinearMap.smul_apply,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    module

/-- The matrix `D(s, t)` is skew-symmetric. -/
theorem dotProduct_octDerivation_mulVec (s t x y : Fin 7 → K) :
    y ⬝ᵥ (octDerivation s t *ᵥ x) = -(x ⬝ᵥ (octDerivation s t *ᵥ y)) := by
  have h1 : y ⬝ᵥ cross K s (cross K t x) = x ⬝ᵥ cross K t (cross K s y) := by
    rw [dotProduct_cross y s, dotProduct_comm, dotProduct_cross _ t x, cross_swap t,
      cross_swap s y, map_neg, neg_neg]
  have h2 : y ⬝ᵥ cross K (cross K s t) x = -(x ⬝ᵥ cross K (cross K s t) y) := by
    rw [dotProduct_cross, cross_swap (cross K s t) y, dotProduct_neg]
  have h3 := congrArg (x ⬝ᵥ ·) (cross_cross_add s t y)
  simp only [octDerivation_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    h1, h2] at h3 ⊢
  rw [dotProduct_comm y x, dotProduct_comm y s, dotProduct_comm t x]
  linear_combination 3 * h3

/-- The matrix `D(s, t)` is a skew-symmetric derivation of the cross product. -/
theorem octDerivation_mem (s t : Fin 7 → K) : octDerivation s t ∈ gTwoSubmodule K := by
  refine ⟨?_, fun u v => ?_⟩
  · ext a b
    simpa using dotProduct_octDerivation_mulVec s t (Pi.single a 1) (Pi.single b 1)
  · have h1 := cross_cross_add (cross K s t) u v
    have h2 := cross_cross_add (cross K s t) v u
    have h3 := congrArg (cross K s) (cross_cross_add t v u)
    have h4 := cross_cross_add s v (cross K t u)
    have h5 := congrArg (cross K u) (cross_cross_add s v t)
    simp only [← cross_apply, octDerivation_mulVec, map_add, map_sub, map_smul, map_neg,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      cross_swap u v, cross_swap t v, cross_swap t u, cross_swap s u,
      cross_swap v (cross K (cross K s t) u), cross_swap v (cross K s (cross K t u)),
      cross_swap (cross K s t) v] at h1 h2 h3 h4 h5 ⊢
    linear_combination (norm := skip) (2 : K) • h1 + h2 - (3 : K) • h3 + (3 : K) • h4 + (3 : K) • h5
    rw [dotProduct_cross t u v, dotProduct_cross s t u, dotProduct_comm v u, dotProduct_comm v t,
      dotProduct_comm _ u]
    module

/-- The skew-symmetric derivations of the cross product are closed under the commutator. -/
theorem commutator_mem {X Y : Matrix (Fin 7) (Fin 7) K} (hX : X ∈ gTwoSubmodule K)
    (hY : Y ∈ gTwoSubmodule K) : X * Y - Y * X ∈ gTwoSubmodule K := by
  refine ⟨?_, fun u v => ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, hX.1, hY.1]
    simp
  · have h : ∀ {Z : Matrix (Fin 7) (Fin 7) K}, Z ∈ gTwoSubmodule K → ∀ u v,
        Z *ᵥ cross K u v = cross K (Z *ᵥ u) v + cross K u (Z *ᵥ v) := fun hZ => hZ.2
    simp only [← cross_apply, sub_mulVec, ← mulVec_mulVec, h hX, h hY, mulVec_add, map_sub,
      LinearMap.sub_apply]
    abel

end Published2.Octonion
