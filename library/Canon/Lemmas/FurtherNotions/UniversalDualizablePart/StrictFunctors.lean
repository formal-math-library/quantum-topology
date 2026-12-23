import Canon.Lemmas.InfinityCat.HomotopicEdges
import Canon.Lemmas.FurtherNotions.UniversalDualizablePart.DiscreteTarget

/-!
# Functors to a symmetric monoidal set

A strict map of `Γ`-objects of (∞,n)-categories has an image in a model of (∞,n)-categories, a
functor between the images of the two objects.  When the target is a `Γ`-set, every functor to its
image is homotopic to the image of exactly one strict map.  So factorisations through the image of a
map to a `Γ`-set may be found among the strict maps.

## Main results

* `FurtherNotions.existsUnique_imageFunctor`: functors to the image of a `Γ`-set are strict.
* `FurtherNotions.exists_compStruct_imageFunctor`, `FurtherNotions.compStruct_id_of_imageFunctor`:
  factorisations through the image of a map to a `Γ`-set.
* `FurtherNotions.exists_injective_of_compStruct_id`: a `Γ`-set is no retract of a smaller one.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat HigherCat HigherCat.InftyNCat
  CobordismGeneral.Localisation

namespace FurtherNotions

variable {n : ℕ} {C : SSet.{u + 1}} (L : nerve (InftyNCat.{u} n) ⟶ C)
  {A B E : SegalGamma ⥤ InftyNCat.{u} n}

/-- The image of a strict map of `Γ`-objects, a functor between their images. -/
noncomputable def imageFunctor (φ : A ⟶ B) :
    Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
      (diagramVertex (imageDiagram L A)) (diagramVertex (imageDiagram L B)) :=
  ((nerve.edgeMk φ).map (diagramMap SegalGamma L)).ofEq (diagramObj_eq SegalGamma L A)
    (diagramObj_eq SegalGamma L B)

/-- The image of a composite is a composite of the images. -/
noncomputable def imageFunctorComp (φ : A ⟶ B) (ψ : B ⟶ E) :
    Edge.CompStruct (imageFunctor L φ) (imageFunctor L ψ) (imageFunctor L (φ ≫ ψ)) :=
  (((nerve.nonempty_compStruct_iff φ ψ (φ ≫ ψ)).2 rfl).some.map (diagramMap SegalGamma L)).ofEq
    rfl rfl rfl

/-- The image of an identity is an identity. -/
theorem imageFunctor_id (B : SegalGamma ⥤ InftyNCat.{u} n) :
    imageFunctor L (𝟙 B) = Edge.id _ := by
  refine Edge.ext ?_
  change (diagramMap SegalGamma L).app _ (nerve.edgeMk (𝟙 B)).edge = _
  rw [nerve.edgeMk_id]
  exact (congrArg Edge.edge (Edge.map_id _ (diagramMap SegalGamma L))).trans
    (congrArg (fun v => (Edge.id v).edge) (diagramObj_eq SegalGamma L B))

variable {L} (hL : IsModel L) {S T : SegalGamma ⥤ Type u}
include hL

/-- A model of (∞,n)-categories is a quasicategory. -/
theorem quasicategory_of_isModel : Quasicategory C := by
  obtain ⟨CSS, e, he, rfl⟩ := hL
  exact he.2.1

/-- Every functor to the image of a `Γ`-set is homotopic to the image of exactly one strict map. -/
theorem existsUnique_imageFunctor (F : Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
    (diagramVertex (imageDiagram L A)) (diagramVertex (imageDiagram L (S ⋙ discreteObject n)))) :
    ∃! φ, Nonempty (Edge.CompStruct (imageFunctor L φ) (Edge.id _) F) := by
  have := quasicategory_of_isModel hL
  have hb := bijective_diagramFunctor_map_discreteObject hL A S
  let F' : Edge (diagramObj SegalGamma L A) (diagramObj SegalGamma L (S ⋙ discreteObject n)) :=
    F.ofEq (diagramObj_eq SegalGamma L A).symm (diagramObj_eq SegalGamma L _).symm
  have key (φ : A ⟶ S ⋙ discreteObject n) :
      Nonempty (Edge.CompStruct (imageFunctor L φ) (Edge.id _) F) ↔
        (diagramFunctor SegalGamma L).map φ = Truncated.HomotopyCategory.homMk F'.toTruncated := by
    refine Iff.trans ?_ (nonempty_compStruct_id_iff _ _)
    have hid := congrArg (fun v => (Edge.id v).edge) (diagramObj_eq SegalGamma L
      (S ⋙ discreteObject n))
    exact ⟨fun ⟨s⟩ => ⟨s.ofEq rfl hid.symm rfl⟩, fun ⟨s⟩ => ⟨s.ofEq rfl hid rfl⟩⟩
  obtain ⟨φ, hφ⟩ := hb.2 (Truncated.HomotopyCategory.homMk F'.toTruncated)
  exact ⟨φ, (key φ).2 hφ, fun ψ hψ => hb.1 (((key ψ).1 hψ).trans hφ.symm)⟩

/-- If every strict map to a `Γ`-set factors through `i`, so does every functor to its image. -/
theorem exists_compStruct_imageFunctor {i : B ⟶ S ⋙ discreteObject n}
    (h : ∀ φ : A ⟶ S ⋙ discreteObject n, ∃ f, f ≫ i = φ)
    (F : Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
      (diagramVertex (imageDiagram L A)) (diagramVertex (imageDiagram L (S ⋙ discreteObject n)))) :
    ∃ f, Nonempty (Edge.CompStruct f (imageFunctor L i) F) := by
  have := quasicategory_of_isModel hL
  obtain ⟨φ, hφ, -⟩ := existsUnique_imageFunctor hL F
  obtain ⟨f, rfl⟩ := h φ
  exact ⟨imageFunctor L f, (TwoCells.nonempty_compStruct_iff _ _ _).2
    (((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨imageFunctorComp L f i⟩).trans
      ((nonempty_compStruct_id_iff _ _).1 hφ))⟩

/-- If strict maps to a `Γ`-set are determined by their composites with `i`, so are functors to its
image. -/
theorem compStruct_id_of_imageFunctor {i : S ⋙ discreteObject n ⟶ T ⋙ discreteObject n}
    (h : ∀ f g : A ⟶ S ⋙ discreteObject n, f ≫ i = g ≫ i → f = g)
    {F : Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
      (diagramVertex (imageDiagram L A)) (diagramVertex (imageDiagram L (T ⋙ discreteObject n)))}
    {f g : Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C) (diagramVertex (imageDiagram L A))
      (diagramVertex (imageDiagram L (S ⋙ discreteObject n)))}
    (hf : Nonempty (Edge.CompStruct f (imageFunctor L i) F))
    (hg : Nonempty (Edge.CompStruct g (imageFunctor L i) F)) :
    Nonempty (Edge.CompStruct f (Edge.id _) g) := by
  have := quasicategory_of_isModel hL
  obtain ⟨f', hf', -⟩ := existsUnique_imageFunctor hL f
  obtain ⟨g', hg', -⟩ := existsUnique_imageFunctor hL g
  rw [nonempty_compStruct_id_iff] at hf' hg' ⊢
  rw [TwoCells.nonempty_compStruct_iff] at hf hg
  have key (k : A ⟶ S ⋙ discreteObject n) :=
    (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨imageFunctorComp L k i⟩
  rw [← hf', ← hg', h f' g']
  refine (existsUnique_imageFunctor hL F).unique ((nonempty_compStruct_id_iff _ _).2 ?_)
    ((nonempty_compStruct_id_iff _ _).2 ?_)
  · rw [← key, hf', hf]
  · rw [← key, hg', hg]

/-- If functors between the images of two `Γ`-sets compose to the identity, the values of the first
embed in those of the second. -/
theorem exists_injective_of_compStruct_id {f : Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
      (diagramVertex (imageDiagram L (S ⋙ discreteObject n)))
      (diagramVertex (imageDiagram L (T ⋙ discreteObject n)))}
    {g : Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
      (diagramVertex (imageDiagram L (T ⋙ discreteObject n)))
      (diagramVertex (imageDiagram L (S ⋙ discreteObject n)))}
    (h : Nonempty (Edge.CompStruct f g (Edge.id _))) (m : SegalGamma) :
    ∃ a : S.obj m → T.obj m, Function.Injective a := by
  have := quasicategory_of_isModel hL
  obtain ⟨φ, hφ, -⟩ := existsUnique_imageFunctor hL f
  obtain ⟨ψ, hψ, -⟩ := existsUnique_imageFunctor hL g
  have key : φ ≫ ψ = 𝟙 _ := by
    refine (existsUnique_imageFunctor hL (Edge.id _)).unique ?_ ?_
    · rw [nonempty_compStruct_id_iff] at hφ hψ ⊢
      rw [TwoCells.nonempty_compStruct_iff, ← hφ, ← hψ] at h
      exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨imageFunctorComp L φ ψ⟩).symm.trans h
    · rw [imageFunctor_id]
      exact ⟨Edge.CompStruct.compId _⟩
  let ev {S T : SegalGamma ⥤ Type u} (θ : S ⋙ discreteObject n ⟶ T ⋙ discreteObject n) :
      S.obj m → T.obj m := ((θ.app m).hom.app (op (zeroIndex n))).app (op ⦋0⦌)
  have hl : Function.LeftInverse (ev ψ) (ev φ) := congrFun (congrArg ev key)
  exact ⟨ev φ, hl.injective⟩

end FurtherNotions
