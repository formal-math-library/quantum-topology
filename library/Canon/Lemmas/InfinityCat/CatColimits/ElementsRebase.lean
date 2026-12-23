import Canon.Lemmas.InfinityCat.CatColimits.ElementsRestriction

/-!
# Elements of restricted diagrams over a base

An element of a restricted diagram is a simplex of the new shape and an element of the diagram
over its image.  So a map of shapes over the shape of a diagram gives a map of the elements of
the restricted diagrams.

## Main definitions and results

* `InfinityCat.liftElement`: the element of a restricted diagram, with
  `InfinityCat.elementsPull_ext`.
* `InfinityCat.elementsRebase`: the map of elements of a map of shapes over the base.
-/

universe v u

open CategoryTheory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (F : EnrichedFunctor SSet.{v} C SSet.{v}) {K K' K'' : SSet.{v}}
  (p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C) (r : K' ⟶ K)

/-- An element of a restricted diagram is determined by its simplex and its image. -/
theorem elementsPull_ext {d : SimplexCategoryᵒᵖ}
    {a b : (elements F (SSet.uliftFunctor.{u, v}.map r ≫ p)).obj d} (h₁ : a.1 = b.1)
    (h₂ : (elementsPull F r p).app d a = (elementsPull F r p).app d b) : a = b :=
  elements.Simplex.ext F _ h₁ (Sigma.mk.inj_iff.1 h₂).2

/-- The element of a restricted diagram given by a simplex and an element over its image. -/
noncomputable def liftElement {d : SimplexCategoryᵒᵖ} (s : K'.obj d) (c : (elements F p).obj d)
    (h : r.app d s = c.1) : (elements F (SSet.uliftFunctor.{u, v}.map r ≫ p)).obj d :=
  ⟨s, cast (congrArg (fun z => ElementCone F
    (show EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C
      from p.app d ⟨z⟩)) h.symm) c.2⟩

theorem elementsPull_liftElement {d : SimplexCategoryᵒᵖ} (s : K'.obj d)
    (c : (elements F p).obj d) (h : r.app d s = c.1) :
    (elementsPull F r p).app d (liftElement F p r s c h) = c :=
  elements.Simplex.ext F p h (cast_heq _ _)

variable {r} {r' : K'' ⟶ K}

/-- The map of elements of restricted diagrams of a map of shapes over the base. -/
noncomputable def elementsRebase (g : K'' ⟶ K') (h : g ≫ r = r') :
    elements F (SSet.uliftFunctor.{u, v}.map r' ≫ p) ⟶
      elements F (SSet.uliftFunctor.{u, v}.map r ≫ p) where
  app d := ↾fun c => liftElement F p r (g.app d c.1) ((elementsPull F r' p).app d c)
    (congrArg (fun φ : K'' ⟶ K => φ.app d c.1) h)
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun c => elementsPull_ext F p r ?_ ?_
    · exact NatTrans.naturality_apply g θ c.1
    · exact (elementsPull_liftElement F p r _ _
        (congrArg (fun φ : K'' ⟶ K => φ.app d'
          ((elements F (SSet.uliftFunctor.{u, v}.map r' ≫ p)).map θ c).1) h)).trans
        ((NatTrans.naturality_apply (elementsPull F r' p) θ c).trans
          ((congrArg ((elements F p).map θ) (elementsPull_liftElement F p r _ _
            (congrArg (fun φ : K'' ⟶ K => φ.app d c.1) h)).symm).trans
            (NatTrans.naturality_apply (elementsPull F r p) θ _).symm))

theorem elementsPull_elementsRebase (g : K'' ⟶ K') (h : g ≫ r = r') {d : SimplexCategoryᵒᵖ}
    (c : (elements F (SSet.uliftFunctor.{u, v}.map r' ≫ p)).obj d) :
    (elementsPull F r p).app d ((elementsRebase F p g h).app d c) = (elementsPull F r' p).app d c :=
  elementsPull_liftElement F p r _ _ (congrArg (fun φ : K'' ⟶ K => φ.app d c.1) h)

/-- The map of elements keeps and reflects transport edges. -/
theorem isTransportEdge_elementsRebase (g : K'' ⟶ K') (h : g ≫ r = r')
    (c : (elements F (SSet.uliftFunctor.{u, v}.map r' ≫ p)) _⦋1⦌) :
    IsTransportEdge F (SSet.uliftFunctor.{u, v}.map r ≫ p) ((elementsRebase F p g h).app _ c) ↔
      IsTransportEdge F (SSet.uliftFunctor.{u, v}.map r' ≫ p) c := by
  rw [← isTransportEdge_elementsPull, ← isTransportEdge_elementsPull, elementsPull_elementsRebase]

theorem elementsRebase_id : elementsRebase F p (𝟙 K') (Category.id_comp r) = 𝟙 _ := by
  ext d c
  exact elementsPull_ext F p r rfl (elementsPull_elementsRebase F p _ _ c)

@[reassoc]
theorem elementsRebase_comp {K₃ : SSet.{v}} {r'' : K₃ ⟶ K} (g' : K₃ ⟶ K'') (h' : g' ≫ r' = r'')
    (g : K'' ⟶ K') (h : g ≫ r = r') :
    elementsRebase F p (g' ≫ g) (by rw [Category.assoc, h, h']) =
      elementsRebase F p g' h' ≫ elementsRebase F p g h := by
  ext d c
  refine elementsPull_ext F p r rfl ?_
  refine (elementsPull_elementsRebase F p _ _ c).trans (Eq.trans ?_
    (elementsPull_elementsRebase F p g h _).symm)
  exact (elementsPull_elementsRebase F p g' h' c).symm

end InfinityCat
