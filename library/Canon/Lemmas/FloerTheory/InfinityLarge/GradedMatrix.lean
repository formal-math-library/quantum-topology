/-
Maps of free vector spaces that are bijective on the part of one degree.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Bijective parts of one degree

Let the entries of a linear map of finite free vector spaces join a basis element of degree `q x`
to those of degree at least `q x`.  If its part of one degree is bijective then so is the map: at
the least degree of the support of a vector in the kernel it agrees with that part, and the two
spaces have the same dimension.

## Main results

* `FloerTheory.InfinityLarge.bijective_of_bijective_degreePart`: the criterion.
-/

open Finsupp Module

noncomputable section

namespace FloerTheory.InfinityLarge

variable {K : Type*} [Field K] {X G : Type*} [Finite X] [Finite G] {q : X → ℤ} {p : G → ℤ}

/-- A map that does not lower degrees is bijective where its part of one degree is. -/
theorem bijective_of_bijective_degreePart (f f₀ : (X →₀ K) →ₗ[K] (G →₀ K))
    (hle : ∀ x v, f (single x 1) v ≠ 0 → q x ≤ p v)
    (heq : ∀ x v, p v = q x → f₀ (single x 1) v = f (single x 1) v)
    (hne : ∀ x v, p v ≠ q x → f₀ (single x 1) v = 0) (hf₀ : Function.Bijective f₀) :
    Function.Bijective f := by
  classical
  have := Fintype.ofFinite X
  have expand : ∀ (g : (X →₀ K) →ₗ[K] (G →₀ K)) u v,
      g u v = ∑ x, u x * g (single x 1) v := fun g u v => by
    conv_lhs => rw [← univ_sum_single u]
    simp only [map_sum, finsetSum_apply]
    exact Finset.sum_congr rfl fun x _ => by
      rw [← smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun u hu => by
    by_contra h0
    obtain ⟨x₀, hx₀, hmin⟩ := u.support.exists_min_image q (support_nonempty_iff.2 h0)
    have hw : f₀ (u.filter fun x => q x = q x₀) = 0 := Finsupp.ext fun v => by
      rw [expand, Finsupp.zero_apply]
      by_cases hv : p v = q x₀
      · refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
          ((expand f u v).symm.trans (by rw [hu, Finsupp.zero_apply]))
        by_cases hx : q x = q x₀
        · rw [filter_apply_pos (fun x => q x = q x₀) u hx, heq x v (hv.trans hx.symm)]
        · rw [filter_apply_neg (fun x => q x = q x₀) u hx, zero_mul]
          by_contra h
          obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 (Ne.symm h)
          exact hx (le_antisymm (hv ▸ hle x v h₂) (hmin x (mem_support_iff.2 h₁)))
      · refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : q x = q x₀
        · rw [hne x v (fun e => hv (e.trans hx)), mul_zero]
        · rw [filter_apply_neg (fun x => q x = q x₀) u hx, zero_mul]
    exact mem_support_iff.1 hx₀ (by
      simpa using DFunLike.congr_fun (hf₀.1 (hw.trans (map_zero f₀).symm)) x₀)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (LinearEquiv.ofBijective f₀ hf₀).finrank_eq).1 hinj⟩

end FloerTheory.InfinityLarge

end
