/-
Convolution products of forms at products of elements, expanded in a basis.
-/
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Convolution products of forms at products

In a bialgebra with basis `b` the convolution product of `m` forms at a product of `n` elements
is a sum over the ways of attaching a basis index to the `n × m` pairs: the forms are taken at
the products of basis vectors down the columns, the elements are seen by the convolution products
of coordinate forms along the rows.

## Main results

* `HandleCalculus.convProd_prod_eq_sum`: this expansion.
* `HandleCalculus.antipode_prod`: the antipode of a product.
* `HandleCalculus.lid_integralOn_mul_left`: the form and the integral give the antipode.
-/

open Coalgebra WithConv TensorProduct HopfAlgebra

noncomputable section

namespace HandleCalculus

variable {k C : Type*} [Field k] [Ring C] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- A product of pure tensors is the tensor of the products. -/
theorem prod_ofFn_tmul [Algebra k C] : ∀ {n : ℕ} (x y : Fin n → C),
    (List.ofFn fun t => x t ⊗ₜ[k] y t).prod = (List.ofFn x).prod ⊗ₜ[k] (List.ofFn y).prod := by
  intro n
  induction n with
  | zero => intro x y; simp [Algebra.TensorProduct.one_def]
  | succ n ih =>
    intro x y
    simp only [List.ofFn_succ, List.prod_cons, ih, Algebra.TensorProduct.tmul_mul_tmul]

omit [Fintype ι] in
/-- The reverse of the list of a function is the list of the function behind `Fin.rev`. -/
theorem ofFn_comp_rev {α : Type*} {n : ℕ} (h : Fin n → α) :
    (List.ofFn fun t => h t.rev) = (List.ofFn h).reverse := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  exact congrArg h (Fin.ext (by simp [Fin.val_rev]; omega))

variable [Bialgebra k C]

/-- An element of a tensor square, with its first factor expanded in a basis. -/
theorem sum_basis_tmul_lid_rTensor (b : Module.Basis ι k C) (z : C ⊗[k] C) :
    ∑ i, b i ⊗ₜ[k] TensorProduct.lid k C ((b.coord i).rTensor C z) = z := by
  induction z with
  | zero => simp
  | tmul x y =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, tmul_smul]
    conv_rhs => rw [← b.sum_repr x, sum_tmul]
    simp [smul_tmul']
  | add s t hs ht => simp only [map_add, tmul_add, Finset.sum_add_distrib, hs, ht]

/-- The product of two forms at a product, with the first legs expanded in a basis. -/
theorem convMul_prod_eq_sum (b : Module.Basis ι k C) {n : ℕ} (p P : WithConv (C →ₗ[k] k))
    (x : Fin n → C) :
    (p * P) (List.ofFn x).prod = ∑ f : Fin n → ι, p (List.ofFn fun t => b (f t)).prod *
      P (List.ofFn fun t => TensorProduct.lid k C ((b.coord (f t)).rTensor C (comul (x t)))).prod := by
  classical
  have hΔ : comul (R := k) (List.ofFn x).prod = (List.ofFn fun t => comul (R := k) (x t)).prod := by
    rw [← Bialgebra.comulAlgHom_apply, map_list_prod, List.map_ofFn]
    rfl
  have hs : (fun t => comul (R := k) (x t)) = fun t => ∑ i, b i ⊗ₜ[k]
      TensorProduct.lid k C ((b.coord i).rTensor C (comul (x t))) :=
    funext fun t => (sum_basis_tmul_lid_rTensor b _).symm
  rw [LinearMap.convMul_apply, hΔ, hs, ← MultilinearMap.mkPiAlgebraFin_apply (R := k),
    MultilinearMap.map_sum]
  simp only [MultilinearMap.mkPiAlgebraFin_apply, prod_ofFn_tmul, map_sum,
    TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- **The convolution product of forms at a product of elements**, expanded in a basis. -/
theorem convProd_prod_eq_sum (b : Module.Basis ι k C) {n m : ℕ}
    (p : Fin m → WithConv (C →ₗ[k] k)) (x : Fin n → C) :
    (List.ofFn p).prod (List.ofFn x).prod = ∑ f : Fin n × Fin m → ι,
      (∏ j, p j (List.ofFn fun t => b (f (t, j))).prod) *
        ∏ t, (List.ofFn fun j => toConv (b.coord (f (t, j)))).prod (x t) := by
  classical
  induction m generalizing x with
  | zero =>
    rw [Fintype.sum_subsingleton _ (fun q : Fin n × Fin 0 => q.2.elim0)]
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    simp only [LinearMap.convOne_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← Bialgebra.counitAlgHom_apply, map_list_prod, List.map_ofFn, List.prod_ofFn]
    rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, convMul_prod_eq_sum b]
    have hstep : ∀ (i : ι) (Q : WithConv (C →ₗ[k] k)) (y : C),
        Q (TensorProduct.lid k C ((b.coord i).rTensor C (comul y))) =
          (toConv (b.coord i) * Q) y := by
      intro i Q y
      rw [LinearMap.convMul_apply]
      induction comul (R := k) y with
      | zero => simp
      | tmul u v => simp
      | add s t hs ht => simp only [map_add, hs, ht]
    simp only [ih, Finset.mul_sum, hstep]
    let E : (Fin n → ι) × (Fin n × Fin m → ι) ≃ (Fin n × Fin (m + 1) → ι) :=
      { toFun := fun w q => Fin.cons (α := fun _ => ι) (w.1 q.1) (fun j => w.2 (q.1, j)) q.2
        invFun := fun f => (fun t => f (t, 0), fun q => f (q.1, q.2.succ))
        left_inv := fun w => by ext <;> simp
        right_inv := fun f => by
          funext q
          obtain ⟨t, j⟩ := q
          refine Fin.cases ?_ (fun j => ?_) j <;> simp }
    rw [← E.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    simp [E, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, -LinearMap.convMul_apply,
      mul_assoc]

end HandleCalculus

namespace HandleCalculus

variable {k C : Type*} [Field k] [Ring C] [HopfAlgebra k C]

/-- The antipode of a product is the reversed product of the antipodes. -/
theorem antipode_prod (L : List C) :
    antipode k L.prod = (L.map (antipode k)).reverse.prod := by
  induction L with
  | nil => simp
  | cons x L ih => simp [antipode_mul_antidistrib, ih]

/-- For a left integral `μ` on, and a left integral `e` in, the algebra with `μ e = 1` the
antipode is `u ↦ ∑ e₁ μ (u e₂)`. -/
theorem lid_integralOn_mul_left {μ : C →ₗ[k] k} {e : C}
    (hμ : ∀ x, TensorProduct.rid k C (μ.lTensor C (comul x)) = μ x • 1)
    (he : ∀ x, x * e = counit (R := k) x • e) (h1 : μ e = 1) (u : C) :
    TensorProduct.rid k C ((μ ∘ₗ LinearMap.mulLeft k u).lTensor C (comul e)) = antipode k u := by
  let G : C ⊗[k] C →ₗ[k] C :=
    (TensorProduct.rid k C).toLinearMap ∘ₗ μ.lTensor C ∘ₗ LinearMap.mulRight k (comul (R := k) e)
  let F : C →ₗ[k] C := G ∘ₗ TensorProduct.mk k C C 1
  have hG : ∀ a v, G (a ⊗ₜ v) = a * F v := fun a v => by
    simp only [G, F, LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.mulRight_apply,
      LinearEquiv.coe_coe]
    induction comul (R := k) e with
    | zero => simp
    | tmul x y => simp
    | add s t hs ht => simp only [mul_add, map_add, hs, ht]
  have hF : toConv LinearMap.id * toConv F = 1 := WithConv.ext <| LinearMap.ext fun v => by
    rw [LinearMap.convMul_apply]
    have h : ∀ t : C ⊗[k] C, LinearMap.mul' k C (TensorProduct.map LinearMap.id F t) = G t :=
      fun t => by
        induction t with
        | zero => simp
        | tmul a c => simp [hG]
        | add s t hs ht => simp only [map_add, hs, ht]
    refine (h _).trans ?_
    simp only [G, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearEquiv.coe_coe,
      ← Bialgebra.comul_mul, hμ, he, map_smul, h1]
    simp [LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one]
  have hS : F = antipode k :=
    (congrArg WithConv.ofConv (left_inv_eq_right_inv LinearMap.antipode_mul_id hF)).symm
  rw [← hS]
  simp only [G, F, LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.mulRight_apply,
    LinearEquiv.coe_coe]
  induction comul (R := k) e with
  | zero => simp
  | tmul x y => simp
  | add s t hs ht => simp only [mul_add, map_add, hs, ht]

end HandleCalculus

end
