import Canon.LanglandsStatement.CompactSupportDeRham
import Canon.Lemmas.LanglandsStatement.NaturalDuality

/-!
# De Rham cohomology and its compactly supported form on a proper scheme

On a smooth proper scheme, restriction from de Rham cohomology to the compactly supported de Rham
cohomology of the whole space is bijective for every module lying, with its shifts, in a class on
which the parts of the structure module in each dimension satisfy a natural duality.

## Main results

* `LanglandsStatement.bijective_deRhamRestriction_univ`.
-/

noncomputable section

open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands DerivedCategory

universe u w

namespace LanglandsStatement

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsProper X.hom] [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- A natural bijection `Hom(O_n, M) ≅ Hom(M, O_n⟦2n⟧)^*` in the derived category, for each `n`,
on a class containing the shifts of `O_n` and of `M`, makes `H^e(X, M) ⟶ H_c^e(X, M)`
bijective. -/
theorem bijective_deRhamRestriction_univ
    (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))))
    [P.IsClosedUnderIsomorphisms]
    (hO : ∀ n (a : ℤ), P (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦a⟧))
    (Φ : ∀ n M, ((singleFunctor _ 0).obj (structureModuleOfDim X n) ⟶ M) → Module.Dual k
      (M ⟶ ((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦((2 * n : ℕ) : ℤ)⟧))
    (hbij : ∀ n M, P M → Function.Bijective (Φ n M))
    (hnat : ∀ n ⦃M M'⦄, P M → P M' → ∀ (x : (singleFunctor _ 0).obj (structureModuleOfDim X n) ⟶ M)
      (f : M ⟶ M') (y : M' ⟶ ((singleFunctor _ 0).obj
        (structureModuleOfDim X n))⟦((2 * n : ℕ) : ℤ)⟧), Φ n M' (x ≫ f) y = Φ n M x (f ≫ y))
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (hM : ∀ a : ℤ, P (((singleFunctor _ 0).obj M)⟦a⟧)) {Z : Set X.left} (hZ : IsClosed Z)
    (hZu : Z = Set.univ) (e : ℤ) :
    Function.Bijective ((deRhamRestriction X hZ e).app M).hom := by
  suffices h : ∀ n, Function.Bijective ((SupportDual.equivariantOfExt (k := k)
      (R := differentialOperatorSheaf X) (structureModuleOfDim X n) hZ n e).app M).hom from
    Function.Bijective.piMap h
  intro n
  have hOn : P ((singleFunctor _ 0).obj (structureModuleOfDim X n)) :=
    P.prop_of_iso ((shiftFunctorZero _ ℤ).app _) (hO n 0)
  obtain ⟨τ, hτ⟩ := bijective_ext_comp_of_natBijective (structureModuleOfDim X n) (2 * n) hOn
    (Φ n) (hbij n) (hnat n)
  exact bijective_equivariantOfExt_univ hZ hZu τ (hτ M hM) (hτ _ (hO n) _ 0 (add_zero _)).1
    (fun i hi => (subsingleton_ext_of_natBijective _ _ (Φ n) (hbij n) M hM hi).1)
    (fun i hi => (subsingleton_ext_of_natBijective _ _ (Φ n) (hbij n) M hM hi).2) e

end LanglandsStatement
