import Canon.InfinityCat.ExchangeEquivalence
import Canon.Lemmas.CategoryTheory.Adjunction.ExchangeEquivalence
import Canon.Lemmas.CategoryTheory.Monoidal.ExchangeProjection
import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaClass
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange

/-!
# The projection formula from base change to a jointly conservative family

Let `f` be a symmetric monoidal functor with a right adjoint and, for each index, a commutative
square of symmetric monoidal functors comparing it with another one, `f'`.  If the functors out of
the source of `f` jointly reflect isomorphisms, the exchange maps of the squares are invertible
and each `f'` satisfies the projection formula, then the projection maps of `f` are invertible in
homotopy categories.  For stacks this reduces the projection formula of an affine map to the
modules at each point, without generators of the sheaves on the target.

See more: Ben-Zvi, Francis and Nadler, proof of Proposition 3.10.

## Main results

* `InfinityCat.Operators.isIso_projectionMap_of_pointwise`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {Y X₁ X₂ X : SymmetricMonoidalInfinityCategory.{u}} {f : Y.total ⟶ X₁.total}
  (hf : IsSymmetricMonoidalFunctor Y X₁ f) {g : Y.total ⟶ X₂.total}
  (hg : IsSymmetricMonoidalFunctor Y X₂ g) {p₁ : X₁.total ⟶ X.total}
  (hp₁ : IsSymmetricMonoidalFunctor X₁ X p₁) {p₂ : X₂.total ⟶ X.total}
  (hp₂ : IsSymmetricMonoidalFunctor X₂ X p₂)

/-- An exchange equivalence of a commutative square of symmetric monoidal functors makes the
exchange maps of the square of homotopy categories invertible. -/
theorem isIso_exchangeMap_of_isExchangeEquivalence (hsq : g ≫ p₂ = f ≫ p₁)
    {G : underlyingQCat X₁ ⟶ underlyingQCat Y}
    {adj : InfinityCat.Adjunction (underlyingFunctor hf) G}
    {G' : underlyingQCat X ⟶ underlyingQCat X₂}
    {adj' : InfinityCat.Adjunction (underlyingFunctor hp₂) G'}
    (hexch : IsExchangeEquivalence adj adj' (underlyingFunctor hg) (underlyingFunctor hp₁)
      (fst _ Δ[1] ≫ (underlyingFunctor hg ≫ underlyingFunctor hp₂).hom))
    {Γ : Colours (isOperatorCategory_homotopyIndex X₁) ⥤
      Colours (isOperatorCategory_homotopyIndex Y)}
    (adjC : colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₁)
      (ofSymMon hf) ⊣ Γ)
    {Ψ : Colours (isOperatorCategory_homotopyIndex X) ⥤
      Colours (isOperatorCategory_homotopyIndex X₂)}
    (adjD : colourFunctor (isOperatorCategory_homotopyIndex X₂) (isOperatorCategory_homotopyIndex X)
      (ofSymMon hp₂) ⊣ Ψ)
    (e : colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₂)
          (ofSymMon hg) ⋙
        colourFunctor (isOperatorCategory_homotopyIndex X₂) (isOperatorCategory_homotopyIndex X)
          (ofSymMon hp₂) ≅
        colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₁)
          (ofSymMon hf) ⋙
        colourFunctor (isOperatorCategory_homotopyIndex X₁) (isOperatorCategory_homotopyIndex X)
          (ofSymMon hp₁))
    (he : ∀ A, ∃ h, e.hom.app A = eqToHom h)
    (A : Colours (isOperatorCategory_homotopyIndex X₁)) :
    IsIso (Adjunction.exchangeMap adjC adjD e.hom A) := by
  have hu := underlyingFunctor_square hf hg hp₁ hp₂ hsq
  obtain ⟨d, hd, hdi⟩ := hexch
  obtain ⟨d', d₀', d₁', hd', hiff⟩ :=
    exists_isExchangeMap_iff_isIso_exchangeMap hf hg hp₁ hp₂
      (fst _ Δ[1] ≫ (underlyingFunctor hg ≫ underlyingFunctor hp₂).hom) (ι₀_fst_assoc _ _)
      ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu)) adj adj' adjC adjD e.hom
      fun k => by
        obtain ⟨h, hh⟩ := he (colourAt Y k)
        rw [hh, HoCat.component_fst_eqToHom hu, eqToHom_map]
        rfl
  obtain ⟨M, ⟨i⟩⟩ := exists_iso_colourAt A
  have : IsIso (Adjunction.exchangeMap adjC adjD e.hom (colourAt X₁ M)) := (hiff M).1 (by
    rw [← TwoCells.component_eq_of_twoCell_eq (Adjunction.twoCell_eq_of_isExchangeMap hd hd') M]
    exact (isInvertibleEdge_iff_isIso_class _).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hdi M)))
  exact Adjunction.isIso_exchangeMap_of_iso adjC adjD e.hom i

variable {ι : Type*} {C' D' : ι → SymmetricMonoidalInfinityCategory.{u}}
  {p : ∀ i, Y.total ⟶ (C' i).total} (hp : ∀ i, IsSymmetricMonoidalFunctor Y (C' i) (p i))
  {p' : ∀ i, X₁.total ⟶ (D' i).total} (hp' : ∀ i, IsSymmetricMonoidalFunctor X₁ (D' i) (p' i))
  {f' : ∀ i, (C' i).total ⟶ (D' i).total}
  (hf' : ∀ i, IsSymmetricMonoidalFunctor (C' i) (D' i) (f' i))

/-- **The projection formula from a family of squares.** -/
theorem isIso_projectionMap_of_pointwise {G : underlyingQCat X₁ ⟶ underlyingQCat Y}
    (adj : InfinityCat.Adjunction (underlyingFunctor hf) G)
    (hsq : ∀ i, p i ≫ f' i = f ≫ p' i)
    (hcons : ∀ {M N : ((truncation 2).obj (underlyingQCat Y).obj).HomotopyCategory} (d : M ⟶ N),
      (∀ i, IsIso ((HoCat.functor (underlyingFunctor (hp i))).map d)) → IsIso d)
    (hloc : ∀ i, ∃ (G' : underlyingQCat (D' i) ⟶ underlyingQCat (C' i))
      (adj' : InfinityCat.Adjunction (underlyingFunctor (hf' i)) G'),
      IsExchangeEquivalence adj adj' (underlyingFunctor (hp i)) (underlyingFunctor (hp' i))
        (fst _ Δ[1] ≫ (underlyingFunctor (hp i) ≫ underlyingFunctor (hf' i)).hom) ∧
      SatisfiesProjectionFormula (hf' i) adj')
    {Γ : Colours (isOperatorCategory_homotopyIndex X₁) ⥤
      Colours (isOperatorCategory_homotopyIndex Y)}
    (adjC : colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₁)
      (ofSymMon hf) ⊣ Γ)
    (B : Colours (isOperatorCategory_homotopyIndex Y))
    (A : Colours (isOperatorCategory_homotopyIndex X₁)) :
    IsIso (adjC.projectionMap B A) := by
  have hall : ∀ i, IsIso ((colourFunctor (isOperatorCategory_homotopyIndex Y)
      (isOperatorCategory_homotopyIndex (C' i)) (ofSymMon (hp i))).map
        (adjC.projectionMap B A)) := fun i => by
    obtain ⟨G', adj', hexch, hpf⟩ := hloc i
    have := isLeftAdjoint_colourFunctor (hf' i) adj'
    let adjD := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourFunctor
      (isOperatorCategory_homotopyIndex (C' i)) (isOperatorCategory_homotopyIndex (D' i))
      (ofSymMon (hf' i)))
    obtain ⟨e, hmon, he⟩ := exists_strictColourSquare hf (hp i) (hp' i) (hf' i) (hsq i)
    have := isIso_exchangeMap_of_isExchangeEquivalence hf (hp i) (hp' i) (hf' i) (hsq i) hexch
      adjC adjD e he
    have := isIso_projectionMap (hf' i) adj' hpf adjD
    exact CategoryTheory.Adjunction.isIso_map_projectionMap adjC adjD e.hom B A
  have := isEquivalence_underlyingToColours Y
  generalize adjC.projectionMap B A = d at hall ⊢
  obtain ⟨m, ⟨α⟩⟩ := exists_iso_colourAt (B ⊗ Γ.obj A)
  obtain ⟨n, ⟨β⟩⟩ := exists_iso_colourAt (Γ.obj (_ ⊗ A))
  obtain ⟨d', hd'⟩ := (underlyingToColours Y).map_surjective (α.hom ≫ d ≫ β.inv)
  suffices IsIso ((underlyingToColours Y).map d') by
    have : IsIso (α.hom ≫ d ≫ β.inv) := hd' ▸ this
    have : IsIso (d ≫ β.inv) := IsIso.of_isIso_comp_left α.hom _
    exact IsIso.of_isIso_comp_right d β.inv
  suffices IsIso d' from Functor.map_isIso _ _
  refine hcons d' fun i => ?_
  have := hall i
  have : IsIso ((colourFunctor (isOperatorCategory_homotopyIndex Y)
      (isOperatorCategory_homotopyIndex (C' i)) (ofSymMon (hp i))).map
        ((underlyingToColours Y).map d')) := by
    rw [hd', Functor.map_comp, Functor.map_comp]
    infer_instance
  have : IsIso ((underlyingToColours (C' i)).map
      ((HoCat.functor (underlyingFunctor (hp i))).map d')) :=
    (NatIso.isIso_map_iff (underlyingToColoursIso (hp i)) d').1 this
  have := isEquivalence_underlyingToColours (C' i)
  exact isIso_of_reflects_iso _ (underlyingToColours (C' i))

end Operators

end InfinityCat
