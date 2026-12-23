/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homology.ExtExternalTotal
import Canon.Lemmas.LanglandsSatake.Fibre.ClassAction
import Canon.Lemmas.LanglandsSatake.Fibre.PairingLinear
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The dimension of the classes of a pair

When the products of two modules satisfy the Künneth formula and their classes are bounded, the
classes of their product are the tensor product of theirs. So a family whose classes are those of
the fibres, with the product of `A` and `B` as one fibre and their convolution as another, gives
the classes of the convolution the product of the dimensions.

## Main results

* `LanglandsSatake.bijective_lift_gradedComp`: the Künneth formula on families of classes.
* `LanglandsSatake.exists_pair_classes_equiv`, `LanglandsSatake.finrank_classes_pair`: the classes
  of a pair.
-/

universe w₁ t v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Abelian
open scoped DirectSum TensorProduct

noncomputable section

namespace LanglandsSatake

section Shift

variable {K : Type*} [Semiring K] {M : ℕ → Type*} [∀ n, AddCommMonoid (M n)] [∀ n, Module K (M n)]
  {N : ℕ → Type*} [∀ n, AddCommMonoid (N n)] [∀ n, Module K (N n)]

/-- Families vanishing from some degree on are direct sums. -/
theorem bijective_coeFn_of_bounded (d : ℕ) (hd : ∀ n, d ≤ n → Subsingleton (M n)) :
    Function.Bijective (fun (x : ⨁ n, M n) n => x n) := by
  refine ⟨fun x y h => DFinsupp.ext fun n => congrFun h n, fun z => ?_⟩
  refine ⟨DFinsupp.mk (Finset.range d) fun n => z n, funext fun n => ?_⟩
  rcases lt_or_ge n d with hn | hn
  · exact DFinsupp.mk_of_mem (Finset.mem_range.2 hn)
  · exact @Subsingleton.elim _ (hd n hn) _ _

end Shift

variable {k : Type t} [Field k]

section Product

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁] [HasExt.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₁} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₁} D] (B : C₁ ⥤ C₂ ⥤ D)
  [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, (B.flip.obj Y).Linear k] [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
  [∀ Y, PreservesFiniteColimits (B.flip.obj Y)] {X X' : C₁} {Y Y' : C₂}

/-- The external product of families of classes is the total pairing. -/
theorem totalPairing_apply_apply (a : ⨁ p, Ext X X' p) (b : ⨁ q, Ext Y Y' q) :
    (fun n => ExtExternal.totalPairing k B X X' Y Y' a b n) =
      gradedComp (gradedMap (B.flip.obj Y) fun p => a p) (gradedMap (B.obj X') fun q => b q) := by
  induction a using DirectSum.induction_on with
  | zero => funext n; simp [gradedComp, gradedMap, Ext.mapExactFunctor_zero]
  | add a a' ha ha' =>
    funext n
    rw [map_add, LinearMap.add_apply, DirectSum.add_apply, congrFun ha n, congrFun ha' n,
      ← Pi.add_apply, ← add_gradedComp, ← gradedMap_add]
    rfl
  | of p a =>
    induction b using DirectSum.induction_on with
    | zero => funext n; simp [gradedComp, gradedMap, Ext.mapExactFunctor_zero]
    | add b b' hb hb' =>
      funext n
      rw [map_add, DirectSum.add_apply, congrFun hb n, congrFun hb' n, ← Pi.add_apply,
        ← gradedComp_add, ← gradedMap_add]
      rfl
    | of q b =>
      funext n
      refine (congrArg (fun z => z n) (ExtExternal.totalPairing_lof (k := k) B rfl a b)).trans ?_
      rw [gradedComp_eq]
      by_cases hn : p + q = n
      · subst hn
        rw [DirectSum.lof_apply, Finset.sum_eq_single (p, q)]
        · rw [compIn, dif_pos rfl, gradedMap, gradedMap, DirectSum.of_eq_same,
            DirectSum.of_eq_same, ExtExternal.pairing_apply]
        · rintro ⟨i, l⟩ hil hne
          by_cases hi : i = p
          · subst hi
            have hl : l ≠ q := fun h => hne (Prod.ext rfl h)
            simp [compIn, gradedMap, DirectSum.of_eq_of_ne _ _ _ hl, Ext.mapExactFunctor_zero]
          · simp [compIn, gradedMap, DirectSum.of_eq_of_ne _ _ _ hi, Ext.mapExactFunctor_zero]
        · simp
      · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn)]
        refine (Finset.sum_eq_zero ?_).symm
        rintro ⟨i, l⟩ hil
        by_cases hi : i = p
        · subst hi
          have hl : l ≠ q := by rintro rfl; exact hn (Finset.mem_antidiagonal.1 hil)
          simp [compIn, gradedMap, DirectSum.of_eq_of_ne _ _ _ hl, Ext.mapExactFunctor_zero]
        · simp [compIn, gradedMap, DirectSum.of_eq_of_ne _ _ _ hi, Ext.mapExactFunctor_zero]

variable (box : (∀ n, Ext X X' n) →ₗ[k] (∀ n, Ext Y Y' n) →ₗ[k]
    ∀ n, Ext ((B.obj X).obj Y) ((B.obj X').obj Y') n)
  (hbox : ∀ a b, box a b = gradedComp (gradedMap (B.flip.obj Y) a) (gradedMap (B.obj X') b))
  (hK : ∀ n, Function.Bijective (ExtExternal.product (k := k) B X' Y Y' X n))
  (d : ℕ) (hX : ∀ n, d ≤ n → Subsingleton (Ext X X' n))
  (hY : ∀ n, d ≤ n → Subsingleton (Ext Y Y' n))
  (hXY : ∀ n, d ≤ n → Subsingleton (Ext ((B.obj X).obj Y) ((B.obj X').obj Y') n))

include hbox hK hX hY hXY in
/-- **The Künneth formula on families of classes.** -/
theorem bijective_lift_gradedComp : Function.Bijective (TensorProduct.lift box) := by
  let eX := LinearEquiv.ofBijective (DFinsupp.coeFnLinearMap k : (⨁ p, Ext X X' p) →ₗ[k] _)
    (bijective_coeFn_of_bounded d hX)
  let eY := LinearEquiv.ofBijective (DFinsupp.coeFnLinearMap k : (⨁ q, Ext Y Y' q) →ₗ[k] _)
    (bijective_coeFn_of_bounded d hY)
  have h : TensorProduct.lift box ∘ₗ TensorProduct.map eX.toLinearMap eY.toLinearMap =
      DFinsupp.coeFnLinearMap k ∘ₗ
        TensorProduct.lift (ExtExternal.totalPairing k B X X' Y Y') :=
    TensorProduct.ext' fun a b => (hbox _ _).trans (totalPairing_apply_apply B a b).symm
  refine ((TensorProduct.congr eX eY).bijective.of_comp_iff _).1 ?_
  refine (congrArg Function.Bijective (congrArg DFunLike.coe h)).mpr ?_
  exact (bijective_coeFn_of_bounded d hXY).comp (ExtExternal.bijective_totalPairing B X X' Y Y' hK)

end Product

section Pair

variable {Γ V₀ V₁ HA HB : Type*} [AddCommGroup Γ] [Module k Γ] [AddCommGroup V₀] [Module k V₀]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (r₀ : Γ ≃ₗ[k] V₀) (r₁ : Γ ≃ₗ[k] V₁) {box : HA →ₗ[k] HB →ₗ[k] V₁}
  (hbox : Function.Bijective (TensorProduct.lift box))

include r₀ r₁ hbox in
/-- **The classes of a pair.** The fibre at the origin has the classes `H A ⊗ H B` of the other. -/
theorem exists_pair_classes_equiv : ∃ e₁ : V₁ ≃ₗ[k] HA ⊗[k] HB,
    Nonempty (V₀ ≃ₗ[k] V₁) ∧ ∀ a b, e₁ (box a b) = a ⊗ₜ b := by
  refine ⟨(LinearEquiv.ofBijective _ hbox).symm, ⟨r₀.symm.trans r₁⟩, fun a b => ?_⟩
  exact (LinearEquiv.symm_apply_eq _).2 (TensorProduct.lift.tmul a b).symm

include r₀ r₁ hbox in
/-- **The dimension of the classes of a pair** is the product of the two dimensions, and the
classes of the family have it too. -/
theorem finrank_classes_pair [FiniteDimensional k HA] [FiniteDimensional k HB] :
    FiniteDimensional k V₀ ∧ FiniteDimensional k V₁ ∧
      Module.finrank k V₀ = Module.finrank k HA * Module.finrank k HB ∧
      Module.finrank k V₀ = Module.finrank k Γ ∧ Module.finrank k V₁ = Module.finrank k Γ := by
  let e := LinearEquiv.ofBijective _ hbox
  have hV₁ : FiniteDimensional k V₁ := Module.Finite.equiv e
  refine ⟨Module.Finite.equiv (r₁.symm.trans r₀), hV₁, ?_, r₀.finrank_eq.symm, r₁.finrank_eq.symm⟩
  rw [← r₀.finrank_eq, r₁.finrank_eq, ← e.finrank_eq, Module.finrank_tensorProduct]

end Pair

end LanglandsSatake

end
