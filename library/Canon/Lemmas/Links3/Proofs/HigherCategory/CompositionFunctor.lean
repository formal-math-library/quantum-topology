/-
Composition functors on homotopy categories of mapping objects.
-/
import Canon.CobordismLurie.HomotopyBicategory.Diagram
import Canon.Lemmas.CobordismLurie.FirstHoCat.HoCat
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.SimplexFaces
import Canon.PrTensor.Presentation.Proofs.BrFus.Reading.CompositionFunctor

/-!
# Composition functors of complete Segal spaces

In a complete `(n + 2)`-fold Segal space the proofs compose arrows, and arrows between arrows, by a
functor of homotopy categories of mapping objects, `BraidedDualizability.Reading.compFunctor`.  It
is the horizontal composition of the official diagram `CobordismLurie.simplexDiagram`.

## Main definition and statement

* `Published3.Links.CompositionFunctor.homEquivalence`: the category of the diagram over two objects
  is the homotopy category of their mapping object.
* `Published3.Links.CompositionFunctor.nonempty_comp_iso`: under these equivalences the two
  composition functors are isomorphic.
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
  CobordismLurie.LabelledSimplex BraidedDualizability

noncomputable section

namespace Published3.Links.CompositionFunctor

variable {n : ℕ}

/-- For a complete space the functor from classes of arrows to the homotopy category is an
equivalence. -/
theorem isEquivalence_toHoCat {Y : NUpleSimplicialSpace.{v} (n + 1)} (hY : IsCompleteNFoldSegal Y)
    {h : IsSegalSpace Y.zeroSlice} : (FirstHoCat.toHoCat (Y := Y) (h := h)).IsEquivalence where
  faithful := ⟨fun {p q} u w e => by
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective w
    exact HigherCat.π₀_mk_eq_of_homMk_eq hY e⟩
  full := FirstHoCat.full_toHoCat
  essSurj := ⟨fun p => by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    exact ⟨⟨x⟩, ⟨Iso.refl _⟩⟩⟩

/-- The functor to the homotopy category commutes with the functors of maps. -/
theorem map_comp_toHoCat {Y Y' : NUpleSimplicialSpace.{v} (n + 1)} {h : IsSegalSpace Y.zeroSlice}
    {h' : IsSegalSpace Y'.zeroSlice} (φ : Y ⟶ Y') :
    FirstHoCat.map (h := h) (h' := h') φ ⋙ FirstHoCat.toHoCat =
      FirstHoCat.toHoCat ⋙ hoCat.map φ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun p q u => heq_of_eq ?_
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective u
  exact (congrArg (FirstHoCat.classMap (Y := Y') (h := h')) (SSet.mapπ₀_mk _ _)).trans
    (hoCat.map_map_homMk φ (x := p.obj) (y := q.obj) c).symm

variable {X : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsCompleteNFoldSegal X) (a b c : X.Obj)

/-- The category of the diagram over two objects is the homotopy category of their mapping
object. -/
def homEquivalence :
    level (simplexDiagram hX.1).toFunctor (pair a b) ≌ hoCat (X.homSpace a b) :=
  have := isEquivalence_toHoCat (Y := simplexSpace X ![a, b])
    (isCompleteNFoldSegal_homSpace hX a b) (h := isSegalSpace_simplexSpace hX.1 ![a, b])
  ((FirstHoCat.toHoCat (Y := simplexSpace X ![a, b])
    (h := isSegalSpace_simplexSpace hX.1 ![a, b])).asEquivalence :)

/-- **Composition.**  The horizontal composition of the diagram is the composition functor on the
homotopy categories of mapping objects. -/
theorem nonempty_comp_iso :
    Nonempty ((simplexDiagram hX.1).comp a b c ⋙ (homEquivalence hX a c).functor ≅
      (homEquivalence hX a b).functor.prod (homEquivalence hX b c).functor ⋙
        Reading.compFunctor hX a b c) := by
  let T : ∀ {N : ℕ} (v : Fin (N + 1) → X.Obj),
      FirstHoCat (simplexSpace X v) (isSegalSpace_simplexSpace hX.1 v) ⥤
        hoCat (simplexSpace X v) := fun _ => FirstHoCat.toHoCat
  let P := (simplexDiagram hX.1).toFunctor
  have hP : IsSegalDiagram P := isSegalDiagram_simplexDiagram hX.1
  have := hP.isEquivalence_pairFunctor a b c
  have h₀₁ : pr P (edge₀₁ a b c) ⋙ T ![a, b] = T ![a, b, c] ⋙ hoCat.map (X.compFirst a b c) := by
    rw [← simplexMap_edge₀₁]
    exact map_comp_toHoCat _
  have h₁₂ : pr P (edge₁₂ a b c) ⋙ T ![b, c] = T ![a, b, c] ⋙ hoCat.map (X.compSecond a b c) := by
    rw [← simplexMap_edge₁₂]
    exact map_comp_toHoCat _
  have h₀₂ : pr P (edge₀₂ a b c) ⋙ T ![a, c] =
      T ![a, b, c] ⋙ hoCat.map (X.compComposite a b c) := by
    rw [← simplexMap_edge₀₂]
    exact map_comp_toHoCat _
  -- both functors on the sides of a witness are its long side
  have e₁ : IsSegalDiagram.pairFunctor P a b c ⋙ (simplexDiagram hX.1).comp a b c ⋙ T ![a, c] ≅
      T ![a, b, c] ⋙ hoCat.map (X.compComposite a b c) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (hP.pairIso a b c) _ ≪≫ eqToIso h₀₂
  have e₂ : IsSegalDiagram.pairFunctor P a b c ⋙ (T ![a, b]).prod (T ![b, c]) ⋙
      Reading.compFunctor hX a b c ≅ T ![a, b, c] ⋙ hoCat.map (X.compComposite a b c) := by
    refine (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (?_ : _ ≅ T ![a, b, c] ⋙
      Functor.prod' (hoCat.map (X.compFirst a b c)) (hoCat.map (X.compSecond a b c))) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Reading.compFunctorIso hX a b c)
    exact eqToIso (congrArg₂ Functor.prod' h₀₁ h₁₂)
  exact ⟨((Functor.whiskeringLeft _ _ _).obj (IsSegalDiagram.pairFunctor P a b c)).preimageIso
    (e₁ ≪≫ e₂.symm)⟩

end Published3.Links.CompositionFunctor
