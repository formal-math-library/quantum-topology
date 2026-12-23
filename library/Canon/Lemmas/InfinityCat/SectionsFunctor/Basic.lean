import Canon.InfinityCat.CatInfty
import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoherentNerveOp
import Canon.Lemmas.InfinityCat.KanEdges

/-!
# CoCartesian sections as a simplicial functor of the index

Let `P` be a simplicial functor from a simplicial category `E` with Kan mapping objects to
simplicial sets and `a e : P e ⊗ T ⟶ B` maps that every simplex of a mapping object commutes
with.  Then precomposition makes the coCartesian sections over the `a e` of a map `q : X ⟶ B`, at
a vertex `v` of `T`, a simplicial functor from the opposite of `E` to infinity-categories.

## Main definitions

* `InfinityCat.SectionsFunctor.IsInvariant`: the compatibility of `a` with `P`.
* `InfinityCat.SectionsFunctor.sectionsFunctor`: the functor.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SimplicialCategory (sHom sHomComp)

noncomputable section

namespace InfinityCat.SectionsFunctor

variable {E : Type u} [Category.{w} E] [SimplicialCategory E]
  (P : EnrichedFunctor SSet.{w} E SSet.{w}) {X B T : SSet.{w}} (q : X ⟶ B)
  (a : ∀ e : E, P.obj e ⊗ T ⟶ B) (v : T _⦋0⦌)

/-- Every simplex of a mapping object carries `a` to `a`. -/
def IsInvariant : Prop :=
  ∀ (e e' : E) (d : SimplexCategoryᵒᵖ) (σ : (sHom e e').obj d) (m : SimplexCategoryᵒᵖ)
    (f : d ⟶ m) (z : (P.obj e).obj m) (t : T.obj m),
    (a e').app m (((P.map e e').app d σ).app m f z, t) = (a e).app m (z, t)

/-- The sections over one index at the vertex `v`. -/
abbrev sectionsAt (e : E) : (coCartesianSections q (a e) : SSet.{w}).Subcomplex :=
  fibre (coCartesianSectionsProj q (a e)) v

/-- The action of the simplices of a mapping object on sections, before restriction. -/
def action (e e' : E) :
    (sectionsAt P q a v e' : SSet.{w}) ⊗ sHom e e' ⟶ (ihom (P.obj e)).obj X ⊗ T :=
  lift ((((sectionsAt P q a v e').ι ≫ (coCartesianSections q (a e')).ι ≫ fst _ _) ⊗ₘ
      P.map e e') ≫
      (β_ _ _).hom ≫ sHomComp _ _ X)
    (fst _ _ ≫ (sectionsAt P q a v e').ι ≫ coCartesianSectionsProj q (a e'))

variable {P a}

/-- Precomposition keeps coCartesian sections. -/
theorem range_action_le (ha : IsInvariant P a) (e e' : E) :
    Subcomplex.range (action P q a v e e') ≤ coCartesianSections q (a e) := by
  rintro d _ ⟨⟨⟨s, hs⟩, h⟩, rfl⟩
  refine ⟨?_, fun w g => ?_⟩
  · apply Functor.HomObj.ext
    funext m f
    ext x
    have h₁ := congrArg (fun b => Functor.HomObj.app b m f) s.2.1
    exact (ConcreteCategory.congr_hom h₁ (((P.map e e').app d h).app m f x)).trans
      (ha e e' d h m f x _)
  · have h₂ := s.2.2 w (((P.map e e').app _ ((sHom e e').map w.op h)).app _
      (op (SimplexCategory.const _ ⦋0⦌ 0)) g)
    rw [NatTrans.naturality_apply (P.map e e') w.op h] at h₂
    exact h₂

/-- Precomposition on sections. -/
def sectionsPrecomp (ha : IsInvariant P a) (e e' : E) :
    (sectionsAt P q a v e' : SSet.{w}) ⊗ sHom e e' ⟶ (sectionsAt P q a v e : SSet.{w}) :=
  Subcomplex.lift (Subcomplex.lift (action P q a v e e') (range_action_le q v ha e e')) (by
    rintro d _ ⟨⟨⟨s, hs⟩, h⟩, rfl⟩
    exact hs)

variable [∀ e e' : E, KanComplex (sHom e e')] (ha : IsInvariant P a)
  (hQ : ∀ e : E, Quasicategory (sectionsAt P q a v e : SSet.{w}))

/-- The infinity-category of sections over one index. -/
abbrev sectionsObj (e : E) : CatObj.{w} :=
  (⟨(sectionsAt P q a v e : SSet.{w}), hQ e⟩ : SSet.QCat.{w})

/-- Precomposition as a map to the space of functors. -/
def sectionsMap (e e' : E) :
    sHom e e' ⟶ (CatObj.mappingSpace (sectionsObj q v hQ e') (sectionsObj q v hQ e) : SSet.{w}) :=
  Subcomplex.lift (show sHom e e' ⟶ sHom (sectionsAt P q a v e' : SSet.{w})
      (sectionsAt P q a v e : SSet.{w}) from MonoidalClosed.curry (sectionsPrecomp q v ha e e'))
    (range_le_core_of_kanComplex _)

/-- CoCartesian sections as a simplicial functor of the index. -/
def sectionsFunctor : EnrichedFunctor SSet.{w} Eᵒᵖ CatObj.{w} where
  obj e := sectionsObj q v hQ e.unop
  map e e' := sectionsMap q v ha hQ e'.unop e.unop
  map_id e := by
    apply (SSet.unitHomEquiv _).injective
    apply Subtype.ext
    have h := congrArg (SSet.unitHomEquiv _) (P.map_id e.unop)
    apply Functor.functorHom_ext
    intro m f
    ext s
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
    apply Functor.functorHom_ext
    intro m' f'
    ext z
    change (Functor.HomObj.app s.1.1.1 m' f') ((Functor.HomObj.app
      ((P.map e.unop e.unop).app m ((sHom e.unop e.unop).map f
        ((SSet.unitHomEquiv _) (eId SSet e.unop)))) m' f') z) = _
    rw [NatTrans.naturality_apply (P.map e.unop e.unop) f]
    refine (congrArg (fun b : (sHom (P.obj e.unop) (P.obj e.unop)).obj _ =>
      (Functor.HomObj.app s.1.1.1 m' f') ((Functor.HomObj.app b m' (f ≫ f')) z)) h).trans ?_
    rfl
  map_comp e e' e'' := by
    ext d ⟨x, y⟩
    apply Subtype.ext
    apply Functor.functorHom_ext
    intro m f
    ext s
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
    apply Functor.functorHom_ext
    intro m' f'
    ext z
    have h := ConcreteCategory.congr_hom
      (congr_app (P.map_comp e''.unop e'.unop e.unop) d)
      (show (sHom e''.unop e'.unop ⊗ sHom e'.unop e.unop : SSet.{w}).obj d from (y, x))
    change (Functor.HomObj.app s.1.1.1 m' f') ((Functor.HomObj.app
      ((P.map e''.unop e.unop).app m ((sHom e''.unop e.unop).map f
        ((eComp SSet e''.unop e'.unop e.unop).app d
          (show (sHom e''.unop e'.unop ⊗ sHom e'.unop e.unop : SSet.{w}).obj d from (y, x)))))
      m' f')
        z) = _
    rw [NatTrans.naturality_apply (P.map e''.unop e.unop) f]
    refine (congrArg (fun b : (sHom (P.obj e''.unop) (P.obj e.unop)).obj _ =>
      (Functor.HomObj.app s.1.1.1 m' f') ((Functor.HomObj.app b m' (f ≫ f')) z)) h).trans ?_
    change _ = (Functor.HomObj.app s.1.1.1 m' f') ((Functor.HomObj.app
      ((P.map e'.unop e.unop).app m ((sHom e'.unop e.unop).map f x)) m' f')
      ((Functor.HomObj.app ((P.map e''.unop e'.unop).app m ((sHom e''.unop e'.unop).map f y)) m' f')
        z))
    rw [NatTrans.naturality_apply (P.map e'.unop e.unop) f,
      NatTrans.naturality_apply (P.map e''.unop e'.unop) f]
    rfl

end InfinityCat.SectionsFunctor
