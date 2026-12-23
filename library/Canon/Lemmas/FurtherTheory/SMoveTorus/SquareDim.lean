/-
The square of a map whose matrix is a multiple of the S-matrix.
-/
import Canon.Lemmas.TensorCat.ModularRep

/-!
# The square of the S-matrix on a vector space

Let `C` be a modular category and `f` an endomorphism of a vector space whose entries at some
vectors `v i`, one for each class of simple objects, are `s_{ij} / r`.  Then the square of `f`
carries `v i` to `dim C / r²` times the vector of the dual class.  So if the square carries `v i`
to the vector of the dual class itself, `r` is a square root of the dimension.

* `FurtherTheory.SMoveTorus.apply_apply_eq_smul`: the square.
* `FurtherTheory.SMoveTorus.sq_eq_premodularDim`: the square root.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace FurtherTheory.SMoveTorus

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsMultifusion ℂ C] [Fintype (SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C} {V : Type*} [AddCommGroup V] [Module ℂ V] {v : SimpleClass C → V}
  {f : V →ₗ[ℂ] V} {r : ℂ}

/-- The products of the rows of the S-matrix: `∑ j, s_{ij} s_{jk}` is the dimension if `k` is dual
to `i` and zero otherwise. -/
theorem sum_sMatrix_mul_sMatrix (h : IsModular ℂ θ) [DecidableEq (SimpleClass C)]
    (i k : SimpleClass C) :
    ∑ j, sMatrix ℂ θ i j * sMatrix ℂ θ j k =
      if k = SimpleClass.dual ℂ i then premodularDim ℂ θ else 0 := by
  have h1 := congrFun (congrFun (h.sMatrix_mul_dualSMatrix ℂ) i) (SimpleClass.dual ℂ k)
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at h1
  have h2 : ∀ j, dualSMatrix ℂ θ j (SimpleClass.dual ℂ k) = sMatrix ℂ θ j k := fun j => by
    rw [dualSMatrix_apply_eq_sMatrix, h.1.2.sMatrix_dual_dual ℂ]
  simp only [h2] at h1
  rw [h1]
  refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
  · rw [e, SimpleClass.dual_involutive ℂ k]
  · rw [e, SimpleClass.dual_involutive ℂ i]

/-- **The square of the S-matrix.**  A map with the entries `s_{ij} / r` has a square which carries
the vector of `i` to a multiple of that of the dual class, with the factor `dim C / r²`. -/
theorem apply_apply_eq_smul (h : IsModular ℂ θ)
    (hf : ∀ i, f (v i) = ∑ j, (sMatrix ℂ θ i j / r) • v j) (i : SimpleClass C) :
    f (f (v i)) = (premodularDim ℂ θ / r ^ 2) • v (SimpleClass.dual ℂ i) := by
  classical
  simp only [hf i, map_sum, map_smul, hf, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, div_mul_div_comm, ← Finset.sum_div, sum_sMatrix_mul_sMatrix h,
    ← pow_two]
  rw [Finset.sum_eq_single (SimpleClass.dual ℂ i)
    (fun k _ hk => by rw [if_neg hk, zero_div, zero_smul])
    (fun hk => absurd (Finset.mem_univ _) hk), if_pos rfl]

/-- **The square root of the dimension.**  If the square carries one of the vectors to that of the
dual class, then `r² = dim C`. -/
theorem sq_eq_premodularDim (h : IsModular ℂ θ) (hr : r ≠ 0)
    (hf : ∀ i, f (v i) = ∑ j, (sMatrix ℂ θ i j / r) • v j) {i : SimpleClass C}
    (hi : f (f (v i)) = v (SimpleClass.dual ℂ i)) (hv : v (SimpleClass.dual ℂ i) ≠ 0) :
    r ^ 2 = premodularDim ℂ θ := by
  have h1 := (apply_apply_eq_smul h hf i).symm.trans (hi.trans (one_smul ℂ _).symm)
  have h2 := smul_left_injective ℂ hv h1
  exact ((div_eq_one_iff_eq (pow_ne_zero 2 hr)).1 h2).symm

end FurtherTheory.SMoveTorus
