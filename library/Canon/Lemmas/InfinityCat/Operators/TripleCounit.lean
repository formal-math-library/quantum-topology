import Canon.Lemmas.CategoryTheory.Monoidal.UniversalCounit
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.MonoidalModuleAction

/-!
# Universal counits and tensor triples

Let `h` be a symmetric monoidal functor with a right adjoint on homotopy categories and let two
tensor triples, one of the source and one of the target, be compared by a map of the first one's
image to the second that is a universal counit in the first factor and the identity in the second.
By the projection formula the map of the products is a universal counit.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.IsTensorTriple.of_edge_eq`
* `InfinityCat.Operators.isIso_homEquiv_of_tensorTriples`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- Being a tensor triple depends on the simplices of the three edges alone. -/
theorem SymmetricMonoidalInfinityCategory.IsTensorTriple.of_edge_eq
    {C : SymmetricMonoidalInfinityCategory.{u}} {x a b w x' a' b' w' : C.total _⦋0⦌}
    {r₀ : Edge x a} {r₁ : Edge x b} {t : Edge x w} {r₀' : Edge x' a'} {r₁' : Edge x' b'}
    {t' : Edge x' w'} (h : C.IsTensorTriple r₀ r₁ t) (h₀ : r₀'.edge = r₀.edge)
    (h₁ : r₁'.edge = r₁.edge) (ht : t'.edge = t.edge) : C.IsTensorTriple r₀' r₁' t' := by
  unfold IsTensorTriple
  rw [h₀, h₁, ht]
  exact h

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {h : C.total ⟶ D.total}
  (hh : IsSymmetricMonoidalFunctor C D h)
  {x : C.total _⦋0⦌} {x' : D.total _⦋0⦌} {a b w : (underlying C.proj : SSet.{u}) _⦋0⦌}
  {a' w' : (underlying D.proj : SSet.{u}) _⦋0⦌} {r₀ : Edge x a.1} {r₁ : Edge x b.1}
  {t : Edge x w.1} {r₀' : Edge x' a'.1} {r₁' : Edge x' ((underlyingMap h hh.1).app _ b).1}
  {t' : Edge x' w'.1}

/-- **Tensor products of universal counits.**  If the first factor of a map from the image of a
tensor triple to a tensor triple is a universal counit and the second is the identity, the
projection formula makes the map of the products a universal counit. -/
theorem isIso_homEquiv_of_tensorTriples
    {Γ : Colours (isOperatorCategory_homotopyIndex D) ⥤
      Colours (isOperatorCategory_homotopyIndex C)}
    (adj : colourMap hh ⊣ Γ) (hτ : C.IsTensorTriple r₀ r₁ t) (hτ' : D.IsTensorTriple r₀' r₁' t')
    (u : HomotopyCategory.mk (V := (truncation 2).obj D.total) (h.app _ x) ⟶
      HomotopyCategory.mk x')
    {α : (colourMap hh).obj (colourAt C a) ⟶ colourAt D a'}
    {γ : (colourMap hh).obj (colourAt C w) ⟶ colourAt D w'}
    (h₀ : u ≫ opClass D r₀' = opClass D (a := (underlyingMap h hh.1).app _ a) (r₀.map h) ≫ α.1)
    (h₁ : u ≫ opClass D r₁' = opClass D (a := (underlyingMap h hh.1).app _ b) (r₁.map h))
    (ht : u ≫ opClass D t' = opClass D (a := (underlyingMap h hh.1).app _ w) (t.map h) ≫ γ.1)
    (hα : IsIso (adj.homEquiv _ _ α))
    (hpf : IsIso (adj.projectionMapRight (colourAt D a') (colourAt C b))) :
    IsIso (adj.homEquiv _ _ γ) := by
  have hn := tripleIso_natural (a := (underlyingMap h hh.1).app _ a)
    (b := (underlyingMap h hh.1).app _ b) (w := (underlyingMap h hh.1).app _ w)
    (isTensorTriple_map hh hτ) hτ' u (α := α) (β := 𝟙 _) (γ := γ) h₀
    (h₁.trans (Category.comp_id _).symm) ht
  have hm := (Iso.eq_comp_inv _).2 (tripleIso_map hh hτ)
  have hγ : γ = ((colourMap hh).map (tripleIso hτ).hom ≫
      Functor.OplaxMonoidal.δ (colourMap hh) (colourAt C a) (colourAt C b) ≫
        α ▷ (colourMap hh).obj (colourAt C b)) ≫ (tripleIso hτ').inv := by
    refine (Iso.eq_comp_inv _).2 ?_
    refine hn.trans ((congrArg (· ≫ _) hm).trans ((Category.assoc _ _ _).trans ?_))
    exact congrArg (fun φ => (colourMap hh).map (tripleIso hτ).hom ≫
      Functor.OplaxMonoidal.δ (colourMap hh) (colourAt C a) (colourAt C b) ≫ φ)
        (tensorHom_id α _)
  have := hα
  have := hpf
  have := adj.isIso_homEquiv_whiskerRight α (colourAt C b)
  have : IsIso (adj.homEquiv _ _ ((colourMap hh).map (tripleIso hτ).hom ≫
      Functor.OplaxMonoidal.δ (colourMap hh) (colourAt C a) (colourAt C b) ≫
        α ▷ (colourMap hh).obj (colourAt C b))) :=
    (congrArg (fun φ => IsIso φ) (adj.homEquiv_naturality_left _ _)).mpr inferInstance
  rw [hγ]
  exact (congrArg (fun φ => IsIso φ) (adj.homEquiv_naturality_right _ _)).mpr
    (@IsIso.comp_isIso _ _ _ _ _ _ _ this (Γ.map_isIso (tripleIso hτ').inv))

end Operators

end InfinityCat
