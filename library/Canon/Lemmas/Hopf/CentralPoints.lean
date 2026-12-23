/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.GeometricPoints
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Central points of constant group schemes

The points of the constant group scheme of a finite group `Γ` in an arbitrary commutative
algebra `R` are the algebra maps `g : (Γ → k) → R`; such a map is given by the orthogonal
idempotents `g δ_x`, which sum to `1`.  This file computes the convolution product of such
points and determines, for a subgroup `H` of `Γ`, the points of the constant subgroup scheme of
`H` that commute, after every change of the algebra, with all points of that subgroup scheme:
they are the points of the constant subgroup scheme of the centre of `H`.

* `HopfPoint.Constant.convMul_single`, `HopfPoint.Constant.convMul_single'`: the convolution
  product of two points on the functions `δ_z`.
* `HopfPoint.Constant.forall_mem_vanishingIdeal_centre_iff`: the points of the centre of the
  constant subgroup scheme of `H`.
-/

open scoped TensorProduct

open WithConv

universe u

namespace HopfPoint

namespace Constant

variable {k : Type*} [Field k] {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
  {R : Type*} [CommRing R] [Algebra k R]

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

omit [Group Γ] in
/-- An algebra map on the functions on `Γ` is determined by its values on the functions
`δ_x`. -/
theorem apply_eq_sum (g : (Γ → k) →ₐ[k] R) (f : Γ → k) :
    g f = ∑ x, f x • g (Pi.single x 1) := by
  have hf : f = ∑ x, f x • (Pi.single x 1 : Γ → k) := by
    funext y
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf]
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => map_smul _ _ _

omit [Group Γ] in
/-- Two algebra maps on the functions on `Γ` that agree on the functions `δ_x` are equal. -/
theorem algHom_ext {g h : (Γ → k) →ₐ[k] R}
    (H : ∀ x, g (Pi.single x 1) = h (Pi.single x 1)) : g = h :=
  AlgHom.ext fun f => by rw [apply_eq_sum g, apply_eq_sum h]; simp only [H]

omit [Group Γ] [Fintype Γ] in
/-- The values of an algebra map on the functions `δ_x` are orthogonal. -/
theorem apply_single_mul_of_ne (g : (Γ → k) →ₐ[k] R) {x y : Γ} (hxy : x ≠ y) :
    g (Pi.single x 1) * g (Pi.single y 1) = 0 := by
  rw [← map_mul]
  have h0 : (Pi.single x 1 * Pi.single y 1 : Γ → k) = 0 := by
    funext z
    by_cases hz : z = x
    · subst hz; simp [Pi.single_eq_of_ne hxy]
    · simp [Pi.single_eq_of_ne hz]
  rw [h0, map_zero]

omit [Group Γ] [Fintype Γ] in
/-- The values of an algebra map on the functions `δ_x` are idempotent. -/
theorem apply_single_mul_self (g : (Γ → k) →ₐ[k] R) (x : Γ) :
    g (Pi.single x 1) * g (Pi.single x 1) = g (Pi.single x 1) := by
  rw [← map_mul, ← Pi.single_mul, mul_one]

/-- A point lies on the constant subgroup scheme of `H` exactly if its idempotents `g δ_x`
vanish for `x` outside `H`. -/
theorem forall_mem_vanishingIdeal_iff_single {H : Subgroup Γ}
    (g : (Γ → k) →ₐ[k] R) :
    (∀ f ∈ vanishingIdeal k H, g f = 0) ↔ ∀ x, x ∉ H → g (Pi.single x 1) = 0 := by
  constructor
  · intro h x hx
    refine h _ (mem_vanishingIdeal.2 fun y hy => ?_)
    rw [Pi.single_eq_of_ne]
    rintro rfl
    exact hx hy
  · intro h f hf
    rw [apply_eq_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ H
    · rw [mem_vanishingIdeal.1 hf x hx, zero_smul]
    · rw [h x hx, smul_zero]

/-- The convolution product of two points on the function `δ_z`, summed over the first
factor. -/
theorem convMul_single (g h : WithConv ((Γ → k) →ₐ[k] R)) (z : Γ) :
    (g * h).ofConv (Pi.single z 1) =
      ∑ x, g.ofConv (Pi.single x 1) * h.ofConv (Pi.single (x⁻¹ * z) 1) := by
  rw [AlgHom.convMul_apply]
  change Algebra.TensorProduct.lift g.ofConv h.ofConv (fun _ _ => Commute.all _ _)
    (Hadic.FunctionMonoid.comul k Γ (Pi.single z 1)) = _
  rw [Hadic.FunctionMonoid.comul_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum, Finset.sum_eq_single (x⁻¹ * z)]
  · rw [mul_inv_cancel_left, Pi.single_eq_same, one_smul, Algebra.TensorProduct.lift_tmul]
  · intro y _ hy
    rw [Pi.single_eq_of_ne, zero_smul, map_zero]
    rintro rfl
    exact hy (inv_mul_cancel_left x y).symm
  · intro hx
    exact absurd (Finset.mem_univ _) hx

/-- The convolution product of two points on the function `δ_z`, summed over the second
factor. -/
theorem convMul_single' (g h : WithConv ((Γ → k) →ₐ[k] R)) (z : Γ) :
    (g * h).ofConv (Pi.single z 1) =
      ∑ y, g.ofConv (Pi.single (z * y⁻¹) 1) * h.ofConv (Pi.single y 1) := by
  rw [AlgHom.convMul_apply]
  change Algebra.TensorProduct.lift g.ofConv h.ofConv (fun _ _ => Commute.all _ _)
    (Hadic.FunctionMonoid.comul k Γ (Pi.single z 1)) = _
  rw [Hadic.FunctionMonoid.comul_apply]
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (z * y⁻¹)]
  · rw [inv_mul_cancel_right, Pi.single_eq_same, one_smul, Algebra.TensorProduct.lift_tmul]
  · intro x _ hx
    rw [Pi.single_eq_of_ne, zero_smul, map_zero]
    rintro rfl
    exact hx (mul_inv_cancel_right x y).symm
  · intro hx
    exact absurd (Finset.mem_univ _) hx

/-- The centre of the constant subgroup scheme of a subgroup `H` of `Γ`: a point of the constant
group scheme of `Γ` lies on the constant subgroup scheme of the centre of `H`, the subgroup of
the elements of `H` that commute with all of `H`, exactly if it lies on the constant subgroup
scheme of `H` and commutes, after every change of the algebra, with all points of that subgroup
scheme. -/
theorem forall_mem_vanishingIdeal_centre_iff {R : Type u} [CommRing R] [Algebra k R]
    (H : Subgroup Γ) (g : (Γ → k) →ₐ[k] R) :
    (∀ f ∈ vanishingIdeal k (H ⊓ Subgroup.centralizer (H : Set Γ)), g f = 0) ↔
      (∀ f ∈ vanishingIdeal k H, g f = 0) ∧
        ∀ (S : Type u) [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
          (h : WithConv ((Γ → k) →ₐ[k] S)), (∀ f ∈ vanishingIdeal k H, h.ofConv f = 0) →
            toConv (φ.comp g) * h = h * toConv (φ.comp g) := by
  constructor
  · intro hC
    rw [forall_mem_vanishingIdeal_iff_single] at hC ⊢
    refine ⟨fun x hx => hC x fun hxC => hx hxC.1, fun S _ _ φ h hh => ?_⟩
    rw [forall_mem_vanishingIdeal_iff_single] at hh
    refine WithConv.ofConv_injective (algHom_ext fun z => ?_)
    rw [convMul_single, convMul_single']
    refine Finset.sum_congr rfl fun x _ => ?_
    change φ (g (Pi.single x 1)) * _ = _ * φ (g (Pi.single x 1))
    by_cases hx : x ∈ H ⊓ Subgroup.centralizer (H : Set Γ)
    · obtain ⟨hxH, hxc⟩ := hx
      by_cases hz : z ∈ H
      · have hzx : z * x = x * z := Subgroup.mem_centralizer_iff.1 hxc z hz
        have hinv : x⁻¹ * z = z * x⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hzx, mul_inv_cancel_right]
        rw [hinv, mul_comm]
      · have h1 : x⁻¹ * z ∉ H := fun h' => hz (by simpa using H.mul_mem hxH h')
        have h2 : z * x⁻¹ ∉ H := fun h' => hz (by simpa using H.mul_mem h' hxH)
        rw [hh _ h1, hh _ h2, mul_zero, zero_mul]
    · rw [hC x hx, map_zero, zero_mul, mul_zero]
  · rintro ⟨hH, hcomm⟩
    rw [forall_mem_vanishingIdeal_iff_single] at hH ⊢
    intro x hx
    by_cases hxH : x ∈ H
    · have hxc : x ∉ Subgroup.centralizer (H : Set Γ) := fun h' => hx ⟨hxH, h'⟩
      rw [Subgroup.mem_centralizer_iff] at hxc
      push Not at hxc
      obtain ⟨y, hy, hyx⟩ := hxc
      have hev : ∀ w : Γ, ((Algebra.ofId k R).comp (Pi.evalAlgHom k (fun _ : Γ => k) y))
          (Pi.single w 1) = if w = y then 1 else 0 := by
        intro w
        change algebraMap k R ((Pi.single w 1 : Γ → k) y) = _
        by_cases hw : w = y
        · subst hw; rw [Pi.single_eq_same, map_one, if_pos rfl]
        · rw [Pi.single_eq_of_ne (Ne.symm hw), map_zero, if_neg hw]
      have key := congrArg (fun w : WithConv ((Γ → k) →ₐ[k] R) => w.ofConv (Pi.single (x * y) 1))
        (hcomm R (AlgHom.id k R)
          (toConv ((Algebra.ofId k R).comp (Pi.evalAlgHom k (fun _ : Γ => k) y)))
          fun f hf => by
            change algebraMap k R (f y) = 0
            rw [mem_vanishingIdeal.1 hf y hy, map_zero])
      beta_reduce at key
      rw [convMul_single', convMul_single, Finset.sum_eq_single y, Finset.sum_eq_single y] at key
      · simp only [hev, if_pos, mul_one, one_mul, mul_inv_cancel_right, AlgHom.id_comp] at key
        have hne : x ≠ y⁻¹ * (x * y) := by
          intro h'
          exact hyx ((congrArg (y * ·) h').trans (mul_inv_cancel_left y (x * y)))
        calc g (Pi.single x 1) = g (Pi.single x 1) * g (Pi.single x 1) :=
              (apply_single_mul_self g x).symm
          _ = g (Pi.single x 1) * g (Pi.single (y⁻¹ * (x * y)) 1) := by
              conv_lhs => rw [key]
              conv_rhs => rw [key]
          _ = 0 := apply_single_mul_of_ne g hne
      · intro w _ hw
        simp only [hev, if_neg hw, zero_mul]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
      · intro w _ hw
        simp only [hev, if_neg hw, mul_zero]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · exact hH x hxH

omit [Fintype Γ] [DecidableEq Γ] in
/-- Only the zero function vanishes on the whole group: the ideal of `Γ` in its constant group
scheme is zero. -/
theorem vanishingIdeal_top : vanishingIdeal k (⊤ : Subgroup Γ) = ⊥ := by
  refine le_antisymm (fun f hf => ?_) bot_le
  rw [Ideal.mem_bot]
  exact funext fun x => mem_vanishingIdeal.1 hf x (Subgroup.mem_top x)

omit [Fintype Γ] [DecidableEq Γ] in
/-- A subgroup is determined by the ideal of the functions that vanish on it. -/
theorem vanishingIdeal_injective :
    Function.Injective (vanishingIdeal (Γ := Γ) k) := by
  classical
  have key : ∀ (H : Subgroup Γ) (x : Γ), x ∈ H ↔ ∀ f ∈ vanishingIdeal k H, f x = 0 := by
    intro H x
    refine ⟨fun hx f hf => mem_vanishingIdeal.1 hf x hx, fun h => ?_⟩
    by_contra hx
    have := h (fun y : Γ => if y ∈ H then (0 : k) else 1)
      (mem_vanishingIdeal.2 fun y hy => if_pos hy)
    rw [if_neg hx] at this
    exact one_ne_zero this
  intro H H' h
  exact Subgroup.ext fun x => by rw [key H, key H', h]

omit [Fintype Γ] [DecidableEq Γ] in
/-- The elements of the whole group that commute with the whole group form the centre. -/
theorem top_inf_centralizer :
    (⊤ : Subgroup Γ) ⊓ Subgroup.centralizer ((⊤ : Subgroup Γ) : Set Γ) = Subgroup.center Γ := by
  rw [top_inf_eq, Subgroup.coe_top, Subgroup.centralizer_univ]

/-- The point given by `x`, as an element of the convolution monoid. -/
theorem val_evalPoint (R : Type*) [CommRing R] [Algebra k R] (x : Γ) :
    (evalPoint k R x).val =
      toConv ((Algebra.ofId k R).comp (Pi.evalAlgHom k (fun _ : Γ => k) x)) :=
  rfl

end Constant

section Perm

/-- The centre of the symmetric group `S₃` is trivial. -/
theorem center_perm_three : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  rw [Subgroup.mem_center_iff] at hx
  rw [Subgroup.mem_bot]
  revert x
  decide

/-- The alternating group `A₃` is commutative: it is its own centre. -/
theorem alternatingGroup_three_inf_centralizer :
    alternatingGroup (Fin 3) ⊓ Subgroup.centralizer (alternatingGroup (Fin 3) : Set _) =
      alternatingGroup (Fin 3) := by
  refine inf_eq_left.2 fun x hx => ?_
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup] at hy
  rw [Equiv.Perm.mem_alternatingGroup] at hx
  revert x y
  decide

end Perm

section Gm

open scoped LaurentPolynomial

/-- The function `T - 1` on the multiplicative group is not zero. -/
theorem T_sub_one_ne_zero (k : Type*) [Field k] :
    (LaurentPolynomial.T 1 - 1 : k[T;T⁻¹]) ≠ 0 := by
  intro h0
  rw [sub_eq_zero, ← LaurentPolynomial.T_zero] at h0
  exact one_ne_zero ((AddMonoidAlgebra.single_left_inj (one_ne_zero (α := k))).1 h0)

/-- The augmentation ideal of the multiplicative group is not zero: the trivial subgroup is not
the whole group. -/
theorem ker_counit_laurentPolynomial_ne_bot (k : Type*) [Field k] :
    RingHom.ker (Bialgebra.counitAlgHom k k[T;T⁻¹]) ≠ ⊥ := by
  intro h
  refine T_sub_one_ne_zero k ((Ideal.mem_bot).1 (h ▸ ?_))
  rw [RingHom.mem_ker, map_sub, map_one]
  change Coalgebra.counit (R := k) (LaurentPolynomial.T 1 : k[T;T⁻¹]) - 1 = 0
  rw [LaurentPolynomial.counit_T, sub_self]

end Gm

end HopfPoint
