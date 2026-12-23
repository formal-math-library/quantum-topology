import Mathlib.CategoryTheory.Elements
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Chains of elements of a composite functor

A chain of morphisms of a category with a chain of elements over its image under a functor `Φ`
gives a chain of elements of the composite, naturally.  The index category and the target of
`Φ` may be large.

## Main results

* `InfinityCat.exists_hom_nerve_elements_comp`: maps into the nerve of the elements of a
  composite.
-/

universe u w v

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

variable {B : Type (max w u)} [Category.{v} B] {B' : Type (max w u)} [Category.{v} B']
  (Φ : B ⥤ B') (G : B' ⥤ Type u)

/-- An element moved along an equality of objects is the element. -/
theorem elements_eqToHom_map_eq {x : G.Elements} {d : B'} (h : x.1 = d) :
    (⟨d, G.map (eqToHom h) x.2⟩ : G.Elements) = x := by
  subst h
  simp only [eqToHom_refl, G.map_id]
  rfl

/-- The value of an identification morphism of elements. -/
theorem elements_eqToHom_coe {x y : G.Elements} (h : x = y) :
    (eqToHom h).val = eqToHom (congrArg Sigma.fst h) := by
  subst h
  rfl

/-- **Chains of elements of a composite.**  Chains of the base with chains of elements over
their images give chains of elements of the composite. -/
theorem exists_hom_nerve_elements_comp {T : SSet.{max w u v}} (a : T ⟶ nerve G.Elements)
    (b : T ⟶ nerve B) (h : a ≫ nerveMap (CategoryOfElements.π G) = b ≫ nerveMap Φ) :
    ∃ c : T ⟶ nerve (Φ ⋙ G).Elements,
      c ≫ nerveMap (Functor.Elements.precomp Φ G) = a ∧
        c ≫ nerveMap (CategoryOfElements.π (Φ ⋙ G)) = b := by
  let sa (d : SimplexCategoryᵒᵖ) (t : T.obj d) : ComposableArrows G.Elements d.unop.len :=
    a.app d t
  let sb (d : SimplexCategoryᵒᵖ) (t : T.obj d) : ComposableArrows B d.unop.len := b.app d t
  have hs : ∀ d t, sa d t ⋙ CategoryOfElements.π G = sb d t ⋙ Φ := fun d t =>
    ConcreteCategory.congr_hom (NatTrans.congr_app h d) t
  have hobj : ∀ d t i, ((sa d t).obj i).1 = Φ.obj ((sb d t).obj i) := fun d t i =>
    Functor.congr_obj (hs d t) i
  let el (d : SimplexCategoryᵒᵖ) (t : T.obj d) (i : Fin (d.unop.len + 1)) :
      (Φ ⋙ G).Elements :=
    ⟨(sb d t).obj i, G.map (eqToHom (hobj d t i)) ((sa d t).obj i).2⟩
  have key : ∀ {x y : G.Elements} {p q : B'} (φ : p ⟶ q) (g : x ⟶ y) (hx : x.1 = p) (hy : y.1 = q),
      g.val = eqToHom hx ≫ φ ≫ eqToHom hy.symm →
        G.map φ (G.map (eqToHom hx) x.2) = G.map (eqToHom hy) y.2 := by
    intro x y p q φ g hx hy hg
    subst hx hy
    rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id] at hg
    simp [← hg, g.2]
  let c₀ (d : SimplexCategoryᵒᵖ) (t : T.obj d) :
      ComposableArrows (Φ ⋙ G).Elements d.unop.len :=
    { obj := el d t
      map := fun {i j} f => ⟨(sb d t).map f,
        key _ ((sa d t).map f) (hobj d t i) (hobj d t j) (Functor.congr_hom (hs d t) f)⟩
      map_id := fun i => Subtype.ext ((sb d t).map_id i)
      map_comp := fun f g => Subtype.ext ((sb d t).map_comp f g) }
  let c : T ⟶ nerve (Φ ⋙ G).Elements :=
    { app := fun d => ↾(c₀ d)
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun t => ?_
        have ha : sa d' (T.map θ t) = (SimplexCategory.toCat.map θ.unop).toFunctor ⋙ sa d t :=
          ConcreteCategory.congr_hom (a.naturality θ) t
        have hb : sb d' (T.map θ t) = (SimplexCategory.toCat.map θ.unop).toFunctor ⋙ sb d t :=
          ConcreteCategory.congr_hom (b.naturality θ) t
        show c₀ d' (T.map θ t) = (SimplexCategory.toCat.map θ.unop).toFunctor ⋙ c₀ d t
        refine ComposableArrows.ext (fun i => ?_) (fun i hi => ?_)
        · refine Sigma.ext (Functor.congr_obj hb i) ?_
          have e₁ := elements_eqToHom_map_eq G (hobj d' (T.map θ t) i)
          have e₂ := elements_eqToHom_map_eq G
            (hobj d t ((SimplexCategory.toCat.map θ.unop).toFunctor.obj i))
          exact (Sigma.ext_iff.1 (e₁.trans ((Functor.congr_obj ha i).trans e₂.symm))).2
        · apply CategoryOfElements.ext
          refine Eq.trans ?_ (congrArg₂ (fun p q => p ≫ _ ≫ q) (elements_eqToHom_coe _ _).symm
            (elements_eqToHom_coe _ _).symm)
          exact Functor.congr_hom hb (homOfLE (Fin.mk_le_mk.2 (Nat.le_succ i)) :
            (⟨i, by omega⟩ : Fin (d'.unop.len + 1)) ⟶ ⟨i + 1, by omega⟩) }
  refine ⟨c, ?_, rfl⟩
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_
  show c₀ d t ⋙ Functor.Elements.precomp Φ G = sa d t
  refine ComposableArrows.ext (fun i => elements_eqToHom_map_eq G (hobj d t i)) (fun i hi => ?_)
  apply CategoryOfElements.ext
  refine Eq.trans ?_ (congrArg₂ (fun p q => p ≫ _ ≫ q) (elements_eqToHom_coe _ _).symm
    (elements_eqToHom_coe _ _).symm)
  exact Functor.congr_hom (hs d t).symm (homOfLE (Fin.mk_le_mk.2 (Nat.le_succ i)) :
      (⟨i, by omega⟩ : Fin (d.unop.len + 1)) ⟶ ⟨i + 1, by omega⟩)

end InfinityCat
