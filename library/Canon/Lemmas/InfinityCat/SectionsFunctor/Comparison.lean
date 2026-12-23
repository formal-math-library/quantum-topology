import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Lemmas.InfinityCat.CoherentTransformation
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SectionsFunctor.MappingKan
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Natural transformations by equivalences of infinity-categories

A natural transformation between simplicial functors to infinity-categories all of whose
components are equivalences gives naturally equivalent maps to the infinity-category of
infinity-categories.

## Main results

* `InfinityCat.CatObj.isInvertibleEdge_ofNerve`: an equivalence is an invertible edge.
* `InfinityCat.areNaturallyEquivalent_mapOfEnriched`: the comparison.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SimplicialCategory (sHom homEquiv')

noncomputable section

namespace InfinityCat

/-- An invertible edge lies in the core. -/
theorem mem_core_of_isInvertibleEdge {X : SSet.{w}} {x y : X _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge e) : e.edge ∈ (core X).obj (op ⦋1⦌) := fun θ => by
  by_cases hθ : Function.Injective θ.toOrderHom
  · have : Mono θ := SimplexCategory.mono_iff_injective.2 hθ
    obtain rfl := SimplexCategory.eq_id_of_mono θ
    exact isInvertibleEdge_of_edge_eq
      (ConcreteCategory.congr_hom (X.map_id (op ⦋1⦌)) e.edge).symm he
  · obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hθ
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    refine isInvertibleEdge_of_edge_eq (f := Edge.id (X.map θ'.op e.edge)) ?_
      (isInvertibleEdge_id _)
    change _ = X.map ((SimplexCategory.σ 0 ≫ θ').op) e.edge
    rw [op_comp, Functor.map_comp_apply]
    rfl

namespace CatObj

/-- Naturally equivalent maps are joined by an edge of the mapping space. -/
theorem exists_edge_mappingSpace {A B : CatObj.{w}} {f g : A ⟶ B}
    (h : AreNaturallyEquivalent (X := A.carrier) (Y := B.carrier) f g) :
    ∃ s : (sHom A B) _⦋1⦌,
      (sHom A B).δ 1 s = homEquiv' A B f ∧ (sHom A B).δ 0 s = homEquiv' A B g := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have hv : ∀ k : A.carrier ⟶ B.carrier,
      homEquiv' A.carrier B.carrier k = MapEdge.mapVertex k := fun k => by
    apply Functor.functorHom_ext
    intro d p
    rfl
  have := MapEdge.isIso_cls H h₀ h₁ hH
  have he : IsInvertibleEdge (MapEdge.mapEdge H h₀ h₁) :=
    (isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 this)
  exact ⟨⟨_, mem_core_of_isInvertibleEdge _ he⟩,
    Subtype.ext ((MapEdge.mapEdge H h₀ h₁).src_eq.trans (hv f).symm),
    Subtype.ext ((MapEdge.mapEdge H h₀ h₁).tgt_eq.trans (hv g).symm)⟩

/-- The edge of an equivalence in the infinity-category of infinity-categories is invertible. -/
theorem isInvertibleEdge_ofNerve {A B : CatObj.{w}} (f : A ⟶ B)
    (hf : IsEquivalence (X := A.carrier) (Y := B.carrier) f) :
    IsInvertibleEdge (Edge.mk'
      ((CoherentNerve.ofNerve CatObj.{w}).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  obtain ⟨_, _, g, h₁, h₂⟩ := hf
  have : ∀ A B : CatObj.{w}, KanComplex (sHom A B) := Straightening.kanComplex_mappingSpace
  obtain ⟨s, hs₁, hs₀⟩ := exists_edge_mappingSpace (A := A) (B := A) (f := 𝟙 A) (g := f ≫ g) h₁
  obtain ⟨t, ht₁, ht₀⟩ := exists_edge_mappingSpace (A := B) (B := B) (f := 𝟙 B) (g := g ≫ f)
    (AreNaturallyEquivalent.symm h₂)
  obtain ⟨e, he, hinv⟩ :=
    CoherentNerve.exists_invStruct_of_homotopies f g s hs₁ hs₀ t ht₁ ht₀
  exact isInvertibleEdge_of_edge_eq he ((isInvertibleEdge_iff_edge e).2 ⟨hinv.some.ofEq rfl⟩)

end CatObj

/-- A natural transformation by equivalences gives naturally equivalent maps of coherent
nerves. -/
theorem areNaturallyEquivalent_mapOfEnriched {C : Type (w + 1)} [Category.{w} C]
    [SimplicialCategory C] (F₀ F₁ : EnrichedFunctor SSet.{w} C CatObj.{w})
    (η : ∀ X : C, F₀.obj X ⟶ F₁.obj X) (hη : CoherentNerve.IsNatural η)
    (h : ∀ X, IsEquivalence (X := (F₀.obj X).carrier) (Y := (F₁.obj X).carrier) (η X)) :
    AreNaturallyEquivalent (CoherentNerve.mapOfEnriched F₀) (CoherentNerve.mapOfEnriched F₁) := by
  refine ⟨CoherentNerve.transformation η hη, CoherentNerve.ι₀_comp_transformation η hη,
    CoherentNerve.ι₁_comp_transformation η hη, fun S => ?_⟩
  refine isInvertibleEdge_of_edge_eq ?_
    (CatObj.isInvertibleEdge_ofNerve (η (S.obj ⟨⟨0⟩⟩)) (h _))
  refine (CoherentNerve.transformation_app_edge η hη S).symm.trans ?_
  rw [Edge.mk'_edge, SSet.yonedaEquiv_comp, yonedaEquiv_lift_const_id]

end InfinityCat
