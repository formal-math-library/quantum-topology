import Canon.Lemmas.Subfactor.InnerProductBimodule
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Inner products with finite frames and Hilbert C⋆-modules

Let `A` be a C⋆-algebra. An inner product with values in `A` and a finite frame on an
`A`-`A`-bimodule is the same as the structure of a right Hilbert C⋆-module with a finite frame for
which the left action is by adjointable maps, the adjoint of `a` being `a⋆`.

## Main result

* `Subfactor.exists_bimodForm_iff_cstarModule`.
-/

open Filter ModuleCat.Algebra MulOpposite TensorProduct Topology

universe u

namespace Subfactor

variable {A : Type u} [CStarAlgebra A] {X : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}

/-- A bimodule with an inner product that has a finite frame is complete for `√‖⟨x, x⟩‖`. -/
private theorem exists_tendsto (φ : BimodForm X) (x : ℕ → X)
    (hx : Tendsto (fun p : ℕ × ℕ => √‖φ (x p.1 - x p.2) (x p.1 - x p.2)‖) atTop (𝓝 0)) :
    ∃ y : X, Tendsto (fun n => √‖φ (x n - y) (x n - y)‖) atTop (𝓝 0) := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have F := φ.frame
  have hle (i : Fin F.n) (z : X) : ‖φ (F.u i) z‖ ≤ √‖φ z z‖ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq, ← CStarRing.norm_star_mul_self, φ.self_eq_sum F z]
    exact CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg _)
      (Finset.single_le_sum (f := fun j => star (φ (F.u j) z) * φ (F.u j) z)
        (fun j _ => star_mul_self_nonneg _) (Finset.mem_univ i))
  have hc (i : Fin F.n) : ∃ a : A, Tendsto (fun k => φ (F.u i) (x k)) atTop (𝓝 a) := by
    refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.2
      (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hx))
    rw [dist_eq_norm, ← φ.map_sub_right]
    exact hle i _
  choose a ha using hc
  obtain ⟨y, hy⟩ : ∃ y : X, y = ∑ i, ((1 : A) ⊗ₜ[ℂ] op (a i)) • F.u i := ⟨_, rfl⟩
  have hsub (j : Fin F.n) (k : ℕ) : φ (F.u j) (x k - y) =
      ∑ i, φ (F.u j) (F.u i) * (φ (F.u i) (x k) - a i) := by
    conv_lhs => rw [hy, ← F.sum_eq (x k), ← Finset.sum_sub_distrib, φ.map_sum_right]
    simp only [φ.map_sub_right, φ.map_rsmul_right, mul_sub]
  have h0 (j : Fin F.n) : Tendsto (fun k => φ (F.u j) (x k - y)) atTop (𝓝 0) := by
    simp only [hsub]
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      ((ha i).sub_const (a i)).const_mul (φ (F.u j) (F.u i))
  refine ⟨y, ?_⟩
  have h1 := (tendsto_finsetSum Finset.univ fun j _ => (h0 j).star.mul (h0 j)).norm.sqrt
  simpa [φ.self_eq_sum F] using h1

/-- **Inner products with a finite frame and Hilbert C⋆-modules**: let the right action of the
C⋆-algebra `A` on an `A`-`A`-bimodule `X` be written as an action of the opposite algebra, and let
`X` have the norm `√‖f x x‖` of a function `f : X × X → A`.  Then `f` is an inner product with
values in `A` in the sense of `Subfactor.BimodForm` exactly when

* `X` is a right C⋆-module over `A` with the inner product `f`: it is `A`-linear in its second
  variable, hermitian, positive and definite;
* `X` is complete, so that it is a Hilbert C⋆-module;
* `A` acts on the left by adjointable maps, and `a⋆` acts as the adjoint of `a`;
* there are finitely many elements `u i` with `x = ∑ u i (f (u i) x)` for all `x`. -/
theorem exists_bimodForm_iff_cstarModule [PartialOrder A] [StarOrderedRing A] [SMul Aᵐᵒᵖ X]
    [Norm X] (hs : ∀ (b : Aᵐᵒᵖ) (x : X), b • x = ((1 : A) ⊗ₜ[ℂ] b) • x) (f : X → X → A)
    (hf : ∀ x, ‖x‖ = √‖f x x‖) :
    (∃ φ : BimodForm X, ∀ x y, φ x y = f x y) ↔
      (∃ c : CStarModule Aᵐᵒᵖ X, ∀ x y, c.inner x y = op (f x y)) ∧
      (∀ x : ℕ → X, Tendsto (fun p : ℕ × ℕ => ‖x p.1 - x p.2‖) atTop (𝓝 0) →
        ∃ y, Tendsto (fun n => ‖x n - y‖) atTop (𝓝 0)) ∧
      (∀ (a : A) (x y : X), f ((a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x) y =
        f x ((star a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y)) ∧
      ∃ (n : ℕ) (u : Fin n → X), ∀ x, ∑ i, ((1 : A) ⊗ₜ[ℂ] op (f (u i) x)) • u i = x := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain rfl : φ.1 = f := funext₂ hφ
    have hpos (x : X) : 0 ≤ φ x x := by
      rw [φ.self_eq_sum φ.frame]
      exact Finset.sum_nonneg fun i _ => star_mul_self_nonneg _
    have hdef (x : X) (hx : φ x x = 0) : x = 0 := by
      rw [φ.self_eq_sum φ.frame, Finset.sum_eq_zero_iff_of_nonneg
        fun i _ => star_mul_self_nonneg _] at hx
      refine φ.ext_right fun y => ?_
      rw [← φ.frame.sum_eq y, φ.map_sum_left, φ.map_zero_right]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [φ.map_rsmul_left, (CStarRing.star_mul_self_eq_zero_iff _).1 (hx i hi), mul_zero]
    refine ⟨⟨{ inner := fun x y => op (φ x y)
               inner_add_right := congrArg op (φ.map_add_right _ _ _)
               inner_self_nonneg := hpos _
               inner_self := (op_eq_zero_iff _).trans
                 ⟨hdef _, fun h => by rw [h, φ.map_zero_right]⟩
               inner_op_smul_right := by
                 intro b x y
                 rw [hs]
                 exact congrArg op (φ.map_rsmul_right _ _ _)
               inner_smul_right_complex := congrArg op (φ.map_smul_right _ _ _)
               star_inner := fun x y => congrArg op (φ.star_apply x y)
               norm_eq_sqrt_norm_inner_self := hf }, fun _ _ => rfl⟩,
      fun x hx => ?_, φ.map_lsmul_left, φ.frame.n, φ.frame.u, φ.frame.sum_eq⟩
    simp only [hf] at hx ⊢
    exact exists_tendsto φ x hx
  · rintro ⟨⟨c, hc⟩, -, hl, n, u, hu⟩
    refine ⟨⟨f, fun x y z => ?_, fun x y a => ?_, fun x y => ?_, hl, Fin n, inferInstance, u, hu⟩,
      fun _ _ => rfl⟩
    · simpa only [hc, ← op_add, op_inj] using c.inner_add_right (x := x) (y := y) (z := z)
    · have h := c.inner_op_smul_right (a := op a) (x := x) (y := y)
      simp only [hc, ← op_mul, op_inj, hs] at h
      exact h
    · simpa only [hc, ← op_star, op_inj] using c.star_inner x y

end Subfactor
