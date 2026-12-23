/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsStatement.DeRhamStrata
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The exact size of compactly supported de Rham cohomology

A trace on `Ext^{2n}(O, O)` whose pairing with the endomorphisms of `O` is perfect identifies the
maps from `Ext^{n-j}(M_Z, O)` to `Ext^{2n}(O, O)` that commute with these endomorphisms with all
functionals on `Ext^{n-j}(M_Z, O)`. So when only one dimension contributes, compactly supported de
Rham cohomology has exactly the dimension of that group of extensions.

## Main results

* `LanglandsSatake.exists_linearEquiv_equivariant_dual`: the identification.
* `LanglandsSatake.nonempty_linearEquiv_compactDeRham_dual`: compactly supported cohomology as
  a dual space.
* `LanglandsSatake.finrank_compactDeRham_eq`: the dimension.
-/

noncomputable section

universe u v w

open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry LanglandsStatement DerivedCategory

namespace LanglandsSatake

/-- A perfect trace stays one when the category is written differently. -/
private theorem exists_perfect_trace_of_heq {k : Type u} [Field k] {C C' : Type v}
    {i : Category.{w} C} {i' : Category.{w} C'} {a : Abelian C} {a' : Abelian C'}
    {l : Linear k C} {l' : Linear k C'} [HasExt.{u} C] [HasExt.{u} C'] {O : C} {O' : C'}
    {n : ℕ} (h : ∃ τ : Ext.{u} O O (2 * n) →ₗ[k] k,
      Function.Bijective ((yonedaMap k O (2 * n) O (2 * n) 0 (add_zero _)).compr₂ τ))
    (hC : C = C') (hi : HEq i i') (ha : HEq a a') (hl : HEq l l') (hO : HEq O O') :
    ∃ τ : Ext.{u} O' O' (2 * n) →ₗ[k] k,
      Function.Bijective ((yonedaMap k O' (2 * n) O' (2 * n) 0 (add_zero _)).compr₂ τ) := by
  subst hC
  cases hi
  cases ha
  cases hl
  cases hO
  exact h

section Trace

variable {k : Type u} [Field k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt.{u} (SheafOfModules.{u} R)] {O M : SheafOfModules.{u} R} {Z : Set T}
  (hZ : IsLocallyClosed Z) {n : ℕ} (j : ℤ)

/-- A perfect trace turns equivariant maps into functionals, and every functional occurs. -/
theorem exists_linearEquiv_equivariant_dual (τ : Ext.{u} O O (2 * n) →ₗ[k] k)
    (hτ : Function.Bijective ((yonedaMap k O (2 * n) O (2 * n) 0 (add_zero _)).compr₂ τ)) :
    ∃ e : SupportDual.equivariant (k := k) O M hZ n j ≃ₗ[k]
        Module.Dual k (IntExt ((extendByZero hZ).obj M) O ((n : ℤ) - j)),
      ∀ φ b, e φ b = τ (φ.1 b) := by
  let B := IntExt ((extendByZero hZ).obj M) O ((n : ℤ) - j)
  let e₀ : Ext.{u} O O (2 * n) ≃ₗ[k] Module.Dual k (Ext.{u} O O 0) :=
    LinearEquiv.ofBijective _ hτ
  let act : B →ₗ[k] Ext.{u} O O 0 →ₗ[k] B := LinearMap.mk₂ k
    (fun b f m => (b m).comp f (add_zero m.1))
    (fun b b' f => funext fun m => Ext.add_comp (b m) (b' m) f _)
    (fun c b f => funext fun m => Ext.smul_comp (b m) f _ c)
    (fun b f f' => funext fun m => Ext.comp_add (b m) f f' _)
    (fun c b f => funext fun m => Ext.comp_smul (b m) f _ c)
  let L : SupportDual.equivariant (k := k) O M hZ n j →ₗ[k] Module.Dual k B :=
    (LinearMap.llcomp k _ _ _ τ).comp (SupportDual.equivariant (k := k) O M hZ n j).subtype
  refine ⟨LinearEquiv.ofBijective L ⟨(injective_iff_map_eq_zero L).2 fun φ hφ => ?_,
    fun lam => ?_⟩, fun φ b => rfl⟩
  · refine Subtype.ext (LinearMap.ext fun b => hτ.1 ((LinearMap.ext fun f => ?_).trans
      (map_zero _).symm))
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective O O).2 f
    rw [LinearMap.compr₂_apply, yonedaMap_apply, ← φ.2 g b]
    exact LinearMap.congr_fun hφ _
  · let φ : B →ₗ[k] Ext.{u} O O (2 * n) := e₀.symm.toLinearMap ∘ₗ act.compr₂ lam
    have hφ : ∀ b f, τ ((φ b).comp f (add_zero _)) = lam (act b f) := fun b f =>
      LinearMap.congr_fun (e₀.apply_symm_apply (act.compr₂ lam b)) f
    refine ⟨⟨φ, fun g b => hτ.1 (LinearMap.ext fun f => ?_)⟩, LinearMap.ext fun b => ?_⟩
    · rw [LinearMap.compr₂_apply, LinearMap.compr₂_apply, yonedaMap_apply, yonedaMap_apply,
        hφ, Ext.comp_assoc_of_third_deg_zero, hφ]
      exact congrArg lam (funext fun m =>
        Ext.comp_assoc_of_third_deg_zero (b m) (Ext.mk₀ g) f (add_zero _))
    · refine Eq.trans (congrArg τ (Ext.comp_mk₀_id (φ b)).symm) ((hφ b _).trans ?_)
      exact congrArg lam (funext fun m => Ext.comp_mk₀_id (b m))

/-- The product over all dimensions of the equivariant maps is dual to the extensions in the one
dimension that contributes. -/
private theorem nonempty_linearEquiv_moduleProduct_dual (O : ℕ → SheafOfModules.{u} R) {j : ℤ}
    {n₀ q : ℕ} (hq : (q : ℤ) = n₀ - j)
    (hother : ∀ n p : ℕ, n ≠ n₀ → (p : ℤ) = n - j →
      Subsingleton (Ext.{u} ((extendByZero hZ).obj M) (O n) p))
    (h : ∃ τ : Ext.{u} (O n₀) (O n₀) (2 * n₀) →ₗ[k] k, Function.Bijective
      ((yonedaMap k (O n₀) (2 * n₀) (O n₀) (2 * n₀) 0 (add_zero _)).compr₂ τ)) :
    Nonempty ((moduleProduct fun n => SupportDual.equivariantFunctor k (O n) hZ n j).obj M ≃ₗ[k]
      Module.Dual k (Ext.{u} ((extendByZero hZ).obj M) (O n₀) q)) := by
  obtain ⟨τ, hτ⟩ := h
  obtain ⟨e, -⟩ := exists_linearEquiv_equivariant_dual (M := M) hZ j τ hτ
  have hsub : ∀ n, n ≠ n₀ → Subsingleton
      (SupportDual.equivariant (k := k) (O n) M hZ n j) := fun n hn => by
    have : Subsingleton
        (IntExt ((extendByZero hZ).obj M) (O n) ((n : ℤ) - j)) :=
      ⟨fun a b => funext fun m => (hother n m.1 hn m.2).elim _ _⟩
    exact ⟨fun φ ψ => Subtype.ext (LinearMap.ext fun b => by
      rw [Subsingleton.elim b 0, map_zero, map_zero])⟩
  let E := fun n => SupportDual.equivariantFunctor k (R := R)
    (O n) hZ n j
  let p : ((moduleProduct E).obj M) →ₗ[k] (E n₀).obj M :=
    LinearMap.proj (R := k) (φ := fun n => (E n).obj M) n₀
  have hp : Function.Bijective p := ⟨fun a b hab => funext fun n => by
    rcases eq_or_ne n n₀ with rfl | hn
    · exact hab
    · exact (hsub n hn).elim _ _,
    fun x => Function.surjective_eval (β := fun n => (E n).obj M) n₀ x⟩
  let d := (intExtEquiv (k := k) ((extendByZero hZ).obj M) (O n₀) hq).symm
  exact ⟨((LinearEquiv.ofBijective p hp).trans e).trans d.dualMap⟩

end Trace

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {Z : Set X.left}
  (hZ : IsLocallyClosed Z)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))))
  [P.IsClosedUnderIsomorphisms]
  (hO : ∀ n (a : ℤ), P (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦a⟧))
  (hd : ∀ n, HasNatDuality P k ((singleFunctor _ 0).obj (structureModuleOfDim X n))
    (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦((2 * n : ℕ) : ℤ)⟧))

include hO hd in
/-- **Compactly supported cohomology is dual to extensions** when only one dimension
contributes. -/
theorem nonempty_linearEquiv_compactDeRham_dual {j : ℤ} {n₀ q : ℕ} (hq : (q : ℤ) = n₀ - j)
    (hother : ∀ n p : ℕ, n ≠ n₀ → (p : ℤ) = n - j →
      Subsingleton (Ext.{u} ((extendByZero hZ).obj M) (structureModuleOfDim X n) p)) :
    Nonempty ((compactDeRham X hZ j).obj M ≃ₗ[k]
      Module.Dual k (Ext.{u} ((extendByZero hZ).obj M) (structureModuleOfDim X n₀) q)) := by
  obtain ⟨τ, hτ, -⟩ := exists_perfect_yonedaMap P hO hd (hO n₀) n₀
  refine nonempty_linearEquiv_moduleProduct_dual hZ (structureModuleOfDim X) hq hother ?_
  apply exists_perfect_trace_of_heq ⟨τ, hτ⟩
  all_goals rfl

include hO hd in
/-- **The dimension of compactly supported cohomology** when only one dimension contributes. -/
theorem finrank_compactDeRham_eq {j : ℤ} {n₀ q : ℕ} (hq : (q : ℤ) = n₀ - j)
    (hother : ∀ n p : ℕ, n ≠ n₀ → (p : ℤ) = n - j →
      Subsingleton (Ext.{u} ((extendByZero hZ).obj M) (structureModuleOfDim X n) p)) :
    Module.finrank k ((compactDeRham X hZ j).obj M) =
      Module.finrank k (Ext.{u} ((extendByZero hZ).obj M) (structureModuleOfDim X n₀) q) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_compactDeRham_dual hZ P hO hd hq hother
  exact e.finrank_eq.trans Subspace.dual_finrank_eq

end LanglandsSatake

end
