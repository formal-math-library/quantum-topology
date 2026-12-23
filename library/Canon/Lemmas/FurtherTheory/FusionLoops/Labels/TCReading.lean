import Canon.Lemmas.FurtherTheory.FusionLoops.Labels.ArrowClasses
import Canon.Lemmas.FurtherTheory.FusionLoops.Labels.HomBridge

/-!
# The reading of a presentation

* `exists_compIso`: Composition given naturally by arrows gives, naturally, composites of
  1-morphisms.
* `isEquivalence_homFunctor_of_isWeakEquivalence`: along a levelwise weak equivalence the edges
  between two marks form equivalent categories.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

namespace FusionFieldTheory.Dualizable

open CategoryTheory Bicategory _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace
  _root_.TensorCat TensorCat

open CobordismLow.DimensionTwo.DualPart

universe u w

section Generic

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {x y z : X.Obj}

/-- The composite of two cells along an object is their two whiskerings in turn. -/
theorem horHom_eq {f f' : pt hX x ⟶ pt hX y} {g g' : pt hX y ⟶ pt hX z} (φ : f ⟶ f')
    (ψ : g ⟶ g') : horHom hX φ ψ = φ ▷ g ≫ f' ◁ ψ :=
  ((horCell_comp _ _ _ _).trans
    (congrArg₂ horCell (Category.comp_id _) (Category.id_comp _))).symm

/-- Composition given naturally by arrows gives, naturally, composites of 1-morphisms. -/
theorem exists_compIso {T : Type*} {S : T → T → Type*} {F : T → (X.homSpace x y).Obj}
    {G : T → (X.homSpace y z).Obj} {K : T → (X.homSpace x z).Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → ((X.homSpace x y).homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → ((X.homSpace y z).homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → ((X.homSpace x z).homSpace (K τ) (K τ')).Obj}
    (h : TCPresentation.IsNaturalComposite (X.compFirst x y z) (X.compSecond x y z)
      (X.compComposite x y z) F G K Fm Gm Km) :
    ∃ e : ∀ τ, compArr ((arrFunctor hX x y).obj (hoCat.mk (F τ)))
        ((arrFunctor hX y z).obj (hoCat.mk (G τ))) ≅ (arrFunctor hX x z).obj (hoCat.mk (K τ)),
      ∀ {τ τ' : T} (s : S τ τ'),
        horHom hX ((arrFunctor hX x y).map (hoCat.homMk (Fm s)))
            ((arrFunctor hX y z).map (hoCat.homMk (Gm s))) ≫ (e τ').hom =
          (e τ).hom ≫ (arrFunctor hX x z).map (hoCat.homMk (Km s)) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨e, he⟩ := exists_compIso_of_isNaturalCompositeAt ht
    (B := MarkedBicat (isMarked_cells hX)) (a := pt hX x) (b := pt hX y) (c := pt hX z)
    (arrFunctor hX x y) (arrFunctor hX y z) (arrFunctor hX x z) (fun w => compIso hX w.as)
    (fun u => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (horHom_eq hX _ _).symm).trans (compIso_natural hX u)))
  exact ⟨e, fun s => (congrArg (· ≫ _) (horHom_eq hX _ _)).trans
    ((Category.assoc _ _ _).trans (he s))⟩

end Generic

end FusionFieldTheory.Dualizable

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.Bridge

open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace FusionFieldTheory

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} {ψ : Y' ⟶ Y}
  (hr' : ∀ a, IsSegalSpace (Y'.obj a))
  (hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b))
  (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- Along a levelwise weak equivalence the edges between two marks form equivalent categories. -/
theorem isEquivalence_homFunctor_of_isWeakEquivalence
    (hψ : ∀ a b, IsWeakEquivalence ((ψ.app a).app b))
    (a b : MarkedBicat (isMarked_pinned hr' hc')) :
    ((pinnedMarkMap ψ hr' hc' hr hc).homFunctor a b).IsEquivalence := by
  let hW := isPinned_pinned hr' hc'
  let hW' := isPinned_pinned hr hc
  have hm : ∀ f g : MarkedArr (isMarked_pinned hr' hc') a b, marksOf f.edge = marksOf g.edge :=
    fun f g => (marksOf_edge hr' hc' f).trans (marksOf_edge hr' hc' g).symm
  refine
    { full := ⟨fun {f g} k =>
        exists_pinnedCell_lift hr hr' hψ hW hW' rfl rfl (hm f g) k⟩
      faithful := ⟨fun {f g} _ _ e => pinnedCell_ext hr hr' hψ hW hW' rfl rfl e⟩
      essSurj := ⟨fun e => ?_⟩ }
  · obtain ⟨ω, hω, hπ⟩ := exists_pinnedPoint_lift hr hr' hψ e.edge ![a.mark, b.mark] fun v => by
      rw [marksOf_edge hr hc e]
      fin_cases v <;> rfl
    let f : a ⟶ b := ⟨ω, (marksOf_levelMap _ ω _).trans (congrFun hω 0),
      (marksOf_levelMap _ ω _).trans (congrFun hω 1)⟩
    obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hW'.segal 1)
      (p := ⟨mapPoint (pinnedMap ψ) ω⟩) (q := e.point) hπ
    exact ⟨f, ⟨isoOfCell i⟩⟩

end FusionFieldTheory

end FurtherTheory.FusionLoops
