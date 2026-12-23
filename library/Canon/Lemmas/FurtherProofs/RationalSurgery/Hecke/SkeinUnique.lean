/-
Uniqueness of Markov functions with the Conway skein relation.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Hecke.Induced
import Canon.Lemmas.FurtherProofs.RationalSurgery.Hecke.SkeinDescent

/-!
# Uniqueness of Markov functions with the Conway skein relation

A function on the braids with any number of strands that is invariant under conjugation and
under both stabilisations and satisfies the skein relation
`D (x σᵢ y) - D (x σᵢ⁻¹ y) = a • D (x y)` is determined by its value at the braid on one strand,
as soon as multiplication by `a` is injective on the values.

This is the case of the skein relation of the Conway polynomial, in which the two stabilisations
change the value in the same way; there the function vanishes on every braid with a free strand,
so that it is not given by an Ocneanu trace.

* `HeckeAlgebraB.eq_zero_of_skein_of_markov`: such a function that vanishes at the braid on one
  strand vanishes everywhere.
* `HeckeAlgebraB.eq_of_skein_of_markov`: two such functions with the same value at the braid on
  one strand are equal.
-/

open Braid

namespace FurtherProofs.RationalSurgery.HeckeAlgebraB

open _root_.HeckeAlgebraB

variable {R : Type*} [CommRing R] [Invertible (1 : R)] {M : Type*} [AddCommGroup M] [Module R M]
  {a : R}

/-- A function on braids that is invariant under conjugation and under both stabilisations and
satisfies the skein relation `D (x σᵢ y) - D (x σᵢ⁻¹ y) = a • D (x y)`, where multiplication by
`a` is injective on the values, vanishes on all braids with at least one strand if it vanishes
at the braid on one strand. -/
theorem eq_zero_of_skein_of_markov (ha : ∀ m : M, a • m = 0 → m = 0)
    {D : (Σ n, BraidGroup n) → M}
    (hconj : ∀ n (α β : BraidGroup n), D ⟨n, α * β * α⁻¹⟩ = D ⟨n, β⟩)
    (hstab : ∀ n (β : BraidGroup (n + 1)),
      D ⟨n + 2, BraidGroup.inclSucc (n + 1) β * BraidGroup.σ (n := n + 2) (Fin.last n)⟩ =
        D ⟨n + 1, β⟩)
    (hstab' : ∀ n (β : BraidGroup (n + 1)),
      D ⟨n + 2, BraidGroup.inclSucc (n + 1) β * (BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹⟩ =
        D ⟨n + 1, β⟩)
    (hskein : ∀ n (x y : BraidGroup n) (i : Fin (n - 1)),
      D ⟨n, x * BraidGroup.σ i * y⟩ - D ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ = a • D ⟨n, x * y⟩)
    (hone : D ⟨1, 1⟩ = 0) (n : ℕ) (β : BraidGroup (n + 1)) : D ⟨n + 1, β⟩ = 0 := by
  induction n with
  | zero =>
    have := BraidGroup.subsingleton_of_le_one (n := 1) le_rfl
    rw [Subsingleton.elim β 1, hone]
  | succ n ih =>
    -- the functional on the Hecke algebra through which `D` factors on `n + 2` strands
    set t : HeckeAlgebraB R a 1 (n + 2) →ₗ[R] M :=
      skeinDescent a (n + 2) ⟨fun β => D ⟨n + 2, β⟩, hskein (n + 2)⟩ with ht
    have htβ : ∀ β : BraidGroup (n + 2), t (braidHom a 1 (n + 2) β) = D ⟨n + 2, β⟩ := fun β =>
      skeinDescent_apply_of_map_σ a (n + 2) (braidHom a 1 (n + 2)) (braidHom_σ a 1) _ β
    have hext : ∀ f g : HeckeAlgebraB R a 1 (n + 1) →ₗ[R] M,
        (∀ β : BraidGroup (n + 1), f (braidHom a 1 (n + 1) β) = g (braidHom a 1 (n + 1) β)) →
          f = g :=
      fun f g h => linearMap_ext_of_map_σ a (n + 1) (braidHom a 1 (n + 1)) (braidHom_σ a 1) h
    -- it is a trace
    have hcomm : ∀ x y : HeckeAlgebraB R a 1 (n + 2), t (x * y) = t (y * x) := by
      apply map_mul_comm_of_map_σ a (n + 2) (braidHom a 1 (n + 2)) (braidHom_σ a 1)
      intro α γ
      rw [htβ, htβ]
      have h1 := hconj (n + 2) α (γ * α)
      rwa [mul_assoc, mul_inv_cancel_right] at h1
    -- it vanishes on the image of the algebra on `n + 1` strands
    have hup : ∀ x : HeckeAlgebraB R a 1 (n + 1), t (incl a 1 (Nat.le_succ (n + 1)) x) = 0 := by
      have h : t.comp (incl a 1 (Nat.le_succ (n + 1))).toLinearMap = 0 := by
        apply hext
        intro γ
        rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, incl_braidHom, htβ,
          LinearMap.zero_apply]
        apply ha
        have h := hskein (n + 2) (BraidGroup.inclSucc (n + 1) γ) 1 (Fin.last n)
        rw [mul_one, mul_one, mul_one, hstab, hstab', sub_self] at h
        exact h.symm
      exact fun x => congrArg (fun f : HeckeAlgebraB R a 1 (n + 1) →ₗ[R] M => f x) h
    -- and on the products with the last generator
    have hlast : ∀ x : HeckeAlgebraB R a 1 (n + 1),
        t (incl a 1 (Nat.le_succ (n + 1)) x * T a 1 (n := n + 2) (Fin.last n)) = 0 := by
      have h : (compMulRight a (n + 2) t (T a 1 (n := n + 2) (Fin.last n))).comp
          (incl a 1 (Nat.le_succ (n + 1))).toLinearMap = 0 := by
        apply hext
        intro γ
        rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.zero_apply]
        show t (incl a 1 (Nat.le_succ (n + 1)) (braidHom a 1 (n + 1) γ) *
          T a 1 (n := n + 2) (Fin.last n)) = 0
        rw [incl_braidHom, ← braidHom_σ a 1, ← map_mul, htβ, hstab, ih]
      exact fun x => congrArg (fun f : HeckeAlgebraB R a 1 (n + 1) →ₗ[R] M => f x) h
    have hzero : ∀ u : HeckeAlgebraB R a 1 (n + 2), t u = 0 := by
      intro u
      induction u using Induced.induction_up with
      | hup x => exact hup x
      | hmid x y =>
        rw [Induced.gen_of_lt (Nat.lt_succ_self n), hcomm, ← mul_assoc]
        show t (incl a 1 (Nat.le_succ (n + 1)) y * incl a 1 (Nat.le_succ (n + 1)) x *
          T a 1 (n := n + 2) (Fin.last n)) = 0
        rw [← map_mul]
        exact hlast _
      | hadd x y hx hy => rw [map_add, hx, hy, add_zero]
    rw [← htβ, hzero]

/-- Two functions on braids that are invariant under conjugation and under both stabilisations
and satisfy the skein relation `P (x σᵢ y) - P (x σᵢ⁻¹ y) = a • P (x y)`, where multiplication by
`a` is injective on the values, agree on all braids with at least one strand if they agree at
the braid on one strand. -/
theorem eq_of_skein_of_markov (ha : ∀ m : M, a • m = 0 → m = 0)
    {P P' : (Σ n, BraidGroup n) → M}
    (hconj : ∀ n (α β : BraidGroup n), P ⟨n, α * β * α⁻¹⟩ = P ⟨n, β⟩)
    (hconj' : ∀ n (α β : BraidGroup n), P' ⟨n, α * β * α⁻¹⟩ = P' ⟨n, β⟩)
    (hstab : ∀ n (β : BraidGroup (n + 1)),
      P ⟨n + 2, BraidGroup.inclSucc (n + 1) β * BraidGroup.σ (n := n + 2) (Fin.last n)⟩ =
        P ⟨n + 1, β⟩)
    (hstab' : ∀ n (β : BraidGroup (n + 1)),
      P' ⟨n + 2, BraidGroup.inclSucc (n + 1) β * BraidGroup.σ (n := n + 2) (Fin.last n)⟩ =
        P' ⟨n + 1, β⟩)
    (hstabInv : ∀ n (β : BraidGroup (n + 1)),
      P ⟨n + 2, BraidGroup.inclSucc (n + 1) β * (BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹⟩ =
        P ⟨n + 1, β⟩)
    (hstabInv' : ∀ n (β : BraidGroup (n + 1)),
      P' ⟨n + 2, BraidGroup.inclSucc (n + 1) β * (BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹⟩ =
        P' ⟨n + 1, β⟩)
    (hskein : ∀ n (x y : BraidGroup n) (i : Fin (n - 1)),
      P ⟨n, x * BraidGroup.σ i * y⟩ - P ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ = a • P ⟨n, x * y⟩)
    (hskein' : ∀ n (x y : BraidGroup n) (i : Fin (n - 1)),
      P' ⟨n, x * BraidGroup.σ i * y⟩ - P' ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ = a • P' ⟨n, x * y⟩)
    (hone : P ⟨1, 1⟩ = P' ⟨1, 1⟩) (n : ℕ) (β : BraidGroup (n + 1)) :
    P ⟨n + 1, β⟩ = P' ⟨n + 1, β⟩ := by
  have h := eq_zero_of_skein_of_markov ha (D := fun x => P x - P' x)
    (fun n α β => by simp only [hconj, hconj'])
    (fun n β => by simp only [hstab, hstab'])
    (fun n β => by simp only [hstabInv, hstabInv'])
    (fun n x y i => by
      simp only [smul_sub, ← hskein n x y i, ← hskein' n x y i]
      abel)
    (by simp only [hone, sub_self]) n β
  exact sub_eq_zero.mp h

end FurtherProofs.RationalSurgery.HeckeAlgebraB
