import Canon.Lemmas.HigherCat.PartContraction
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.FurtherNotions.StrictColimit

/-!
# Cocones of Kan complexes with initial lifts

Let `c` be a cocone of Kan complexes over a small category. The lifts of a simplex of its vertex to
the values of the diagram form a category. If the legs take values in a simplicial subset with an
inclusion that is a weak equivalence, and each simplex there has an initial lift, then the map out
of the formula of Bousfield and Kan is a weak equivalence, and `c` is a colimit cocone in the
infinity-category of spaces: the formula is the diagonal of the nerves of the categories of lifts.

## Main results

* `FurtherNotions.StrictColimit.isWeakEquivalence_of_initialLifts`
-/

open CategoryTheory Simplicial MonoidalCategory Opposite CoherentNerve InfinityCat HigherCat
  SatakeTheory.AnimatedEquivalence CobordismProgram.Bisimplicial
open Limits (Cocone)

noncomputable section

namespace FurtherNotions.StrictColimit

variable {A : Type} [SmallCategory A] (G : A ⥤ Kan.{0})

/-- The simplices of one dimension of the values of a diagram. -/
abbrev simplicesOf : SimplexCategoryᵒᵖ ⥤ A ⥤ Type :=
  (G ⋙ ObjectProperty.ι _).flip

/-- The chains of simplices of the values of a diagram, for each dimension. -/
def simplexChains : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj l := nerve ((simplicesOf G).obj l).Elements
  map η := nerveMap (CategoryOfElements.map ((simplicesOf G).map η))

variable {G} (c : Cocone G)

/-- The simplex of the vertex under a simplex of a value. -/
abbrev leg {l : SimplexCategoryᵒᵖ} (x : ((simplicesOf G).obj l).Elements) : c.pt.obj.obj l :=
  (c.ι.app x.1).hom.app l x.2

/-- Two simplices of the values that are joined by a map of the diagram have the same image in the
vertex. -/
theorem leg_eq_of_hom {l : SimplexCategoryᵒᵖ} {x y : ((simplicesOf G).obj l).Elements}
    (f : x ⟶ y) : leg c y = leg c x := by
  refine (congrArg ((c.ι.app y.1).hom.app l) f.2).symm.trans ?_
  exact congrArg (fun g => g.hom.app l x.2) (c.w f.1)

/-- The chains of simplices as elements of the formula of Bousfield and Kan. -/
def toValues : diag.obj (simplexChains G) ⟶ shapeValues G (labelledShape (coconeLabelling c)) where
  app d := ↾fun z => valueOver (labelledShape (coconeLabelling c))
    ((z : ComposableArrows ((simplicesOf G).obj d).Elements d.unop.len) ⋙ CategoryOfElements.π _)
    (z.obj 0).2
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    let t : ComposableArrows ((simplicesOf G).obj d).Elements d.unop.len := z
    refine Eq.trans ?_ (map_valueOver (labelledShape (coconeLabelling c)) θ _ _ rfl).symm
    refine congrArg (valueOver (labelledShape (coconeLabelling c)) _) ?_
    let f := t.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))
    refine (congrArg ((G.obj _).obj.map θ) f.2).symm.trans ?_
    refine (NatTrans.naturality_apply (G.map f.1).hom θ _).symm.trans ?_
    exact congrArg (fun k => (G.map k).hom.app d' _) (Category.comp_id f.1).symm

instance : IsIso (toValues c) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  refine ⟨fun z z' h => ?_, fun w => ?_⟩
  · have h := congrArg (fun w : (shapeValues G _).obj d =>
      liftElements ((simplicesOf G).obj d) w.1.2.1 w.1.2.2) h
    exact (eq_liftElements _ _).trans (h.trans (eq_liftElements _ _).symm)
  · obtain ⟨s, g, rfl⟩ := exists_eq_valueOver w
    refine ⟨liftElements ((simplicesOf G).obj d) s g, ?_⟩
    refine congrArg (valueOver (labelledShape (coconeLabelling c)) s) ?_
    exact (congrArg (fun f => (G.map f).hom.app d g) (s.map_id 0)).trans
      (congrArg (fun f => f.hom.app d g) (G.map_id _))

variable (S : c.pt.obj.Subcomplex) (hS : ∀ a, Subfunctor.range (c.ι.app a).hom ≤ S)

/-- The simplex under a chain of simplices. -/
def simplexUnder : simplexChains G ⟶ (S : SSet.{0}) ⋙ discrete where
  app _ :=
    { app := fun _ => ↾fun z => ⟨leg c (z.obj 0), hS _ _ ⟨(z.obj 0).2, rfl⟩⟩
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext <|
        leg_eq_of_hom c ((z : ComposableArrows _ _).map
          (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))) }
  naturality _ _ η := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (NatTrans.naturality_apply (c.ι.app (z.obj 0).1).hom η (z.obj 0).2)

include hS in
/-- **The map out of the formula of Bousfield and Kan is a weak equivalence** if the legs take
values in a simplicial subset with an inclusion that is a weak equivalence, in which each simplex
has an initial lift. -/
theorem isWeakEquivalence_of_initialLifts (hS' : IsWeakEquivalence S.ι)
    (h : ∀ l, ∀ y ∈ S.obj l, ∃ x : ((simplicesOf G).obj l).Elements, leg c x = y ∧
      ∀ x', leg c x' = y → ∃ f : x ⟶ x', ∀ g : x ⟶ x', g = f) :
    IsWeakEquivalence (labelledValues (coconeLabelling c)) := by
  refine (isWeakEquivalence_of_isIso (toValues c)).of_comp_left ?_
  have e : toValues c ≫ labelledValues (coconeLabelling c) =
      (diag.map (simplexUnder c S hS) ≫ diagConstIso.hom) ≫ S.ι := rfl
  rw [e]
  refine ((isWeakEquivalence_diag_map _ fun l => ?_).comp (isWeakEquivalence_of_isIso _)).comp hS'
  refine isWeakEquivalence_of_contractsToPoint_fibres _ fun y => ?_
  obtain ⟨x, hx, hu⟩ := h l y.1 y.2
  refine (contractsToPoint_nervePart (fun x => leg c x = y.1) hx hu).of_retract
    (Subfunctor.lift (Subfunctor.ι _) ?_) (Subfunctor.lift (Subfunctor.ι _) ?_) rfl
  · rintro d _ ⟨⟨t, ht⟩, rfl⟩ j
    exact (leg_eq_of_hom c ((t : ComposableArrows _ _).map (homOfLE (Fin.zero_le j)))).trans
      (congrArg Subtype.val ht)
  · rintro d _ ⟨⟨t, ht⟩, rfl⟩
    exact Subtype.ext (ht 0)

end FurtherNotions.StrictColimit
