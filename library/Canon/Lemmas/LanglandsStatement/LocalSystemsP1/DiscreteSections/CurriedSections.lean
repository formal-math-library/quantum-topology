/-
Diagrams of torsors as sections of the torsors.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.TorsorValues
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Families of sections from diagrams of torsors

A functor of two variables to the torsors that lies over a diagram in the first variable gives a
functor of the second variable to the sections along the diagram, whose adjunct is the functor.

## Main definitions

* `DerivedGeometry.TorsorValues.curried`

## Main results

* `DerivedGeometry.TorsorValues.whiskerLeft_curried_evaluation`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat DerivedGeometry.ClassicalPrestack

noncomputable section

namespace DerivedGeometry.TorsorValues

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {K C : Type (u + 1)} [Category.{u} K] [Category.{u} C] {D : K ⥤ CommAlgCat.{u} k}
  {G : K × C ⥤ LocallyTrivialTorsor k H}
  (hG : G ⋙ LocallyTrivialTorsor.forget k H = CategoryTheory.Prod.fst K C ⋙ D)

/-- The functor in the second variable. -/
abbrev slices (G : K × C ⥤ LocallyTrivialTorsor k H) : C ⥤ K ⥤ LocallyTrivialTorsor k H :=
  Functor.curry.obj (CategoryTheory.Prod.swap C K ⋙ G)

include hG in
/-- Its values lie over the diagram. -/
theorem slices_obj_forget (c : C) :
    (slices G).obj c ⋙ LocallyTrivialTorsor.forget k H = D :=
  CategoryTheory.Functor.ext (fun z ↦ Functor.congr_obj hG (z, c)) fun z w f ↦
    Functor.congr_hom hG ((f, 𝟙 c) : (z, c) ⟶ (w, c))

/-- **The family of sections of a functor of two variables.** -/
def curried : AsSmall.{u + 1} C ⥤ Sections H D where
  obj c := ⟨downSmall.{u} ⋙ (slices G).obj (downSmall.{u}.obj c) ⋙ upSmall.{u},
    congrArg (fun T : K ⥤ CommAlgCat.{u} k ↦ downSmall.{u} ⋙ T ⋙ upSmall.{u})
      (slices_obj_forget hG (downSmall.{u}.obj c))⟩
  map g :=
    ⟨Functor.whiskerLeft downSmall.{u}
        (Functor.whiskerRight ((slices G).map (downSmall.{u}.map g)) upSmall.{u}), fun z ↦ by
      refine (congrArg upSmall.{u}.map (Functor.congr_hom hG
        ((𝟙 (downSmall.{u}.obj z), downSmall.{u}.map g) :
          (downSmall.{u}.obj z, _) ⟶ (downSmall.{u}.obj z, _)))).trans ?_
      simp [eqToHom_map]
      rfl⟩
  map_id c := SectionCat.Hom.ext (NatTrans.ext (funext fun z ↦ by
    refine (congrArg upSmall.{u}.map (congr_app ((congrArg (slices G).map
      (downSmall.{u}.map_id c)).trans ((slices G).map_id _)) (downSmall.{u}.obj z))).trans ?_
    exact upSmall.{u}.map_id _))
  map_comp g g' := SectionCat.Hom.ext (NatTrans.ext (funext fun z ↦ by
    refine (congrArg upSmall.{u}.map (congr_app ((congrArg (slices G).map
      (downSmall.{u}.map_comp g g')).trans ((slices G).map_comp _ _)) (downSmall.{u}.obj z))).trans
        ?_
    exact upSmall.{u}.map_comp _ _))

/-- The adjunct of the family is the functor. -/
theorem whiskerLeft_curried_evaluation :
    (nerveProdIso K C).hom ≫ (nerve K ◁ (nerveToAsSmall C ≫ nerveMap (curried hG))) ≫
        evaluation H D = nerveMap G := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  refine CategoryTheory.Functor.ext (fun i ↦ rfl) fun i j f ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change G.map (((s.map f).1, 𝟙 (s.obj i).2) : s.obj i ⟶ ((s.obj j).1, (s.obj i).2)) ≫
      G.map ((𝟙 (s.obj j).1, (s.map f).2) : ((s.obj j).1, (s.obj i).2) ⟶ s.obj j) = G.map (s.map f)
  exact (G.map_comp _ _).symm.trans (congrArg G.map (Prod.ext (Category.comp_id _)
    (Category.id_comp _)))

/-- The map into the classifying stack that the family classifies is that of the functor. -/
theorem whiskerLeft_curried_toMapOver_ev {BG : Prestack k}
    (ψ : (torsors k H).animatedPoints ⟶ BG.obj) :
    (nerveProdIso K C).hom ≫
        (nerve K ◁ (nerveToAsSmall C ≫ nerveMap (curried hG) ≫ toMapOver D ψ)) ≫
          mapOver.ev (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom =
      nerveMap G ≫ ψ.left := by
  rw [← Category.assoc (nerveToAsSmall C), MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_toMapOver_ev]
  exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
    (congrArg (· ≫ ψ.left) (whiskerLeft_curried_evaluation hG))

omit [Category.{u} C] in
/-- **The sections form a groupoid.** -/
theorem isIso_sections_hom {s t : Sections H D} (g : s ⟶ t) : IsIso g := by
  have : ∀ z, IsIso (g.app.app z) := fun z ↦ by
    let m := downSmall.{u}.map (g.app.app z)
    have : IsIso ((LocallyTrivialTorsor.forget k H).map m) := by
      have h := congrArg downSmall.{u}.map (g.w z)
      rw [eqToHom_map] at h
      have h' : (LocallyTrivialTorsor.forget k H).map m = _ := h
      rw [h']
      exact (eqToIso (congrArg downSmall.{u}.obj (SectionCat.obj_eq s t z))).isIso_hom
    have : (LocallyTrivialTorsor.forget k H).IsStronglyCocartesian
        ((LocallyTrivialTorsor.forget k H).map m) m :=
      (torsors k H).isStronglyCocartesian m
    have : IsIso m := Functor.IsStronglyCocartesian.isIso_of_base_isIso
      (LocallyTrivialTorsor.forget k H) ((LocallyTrivialTorsor.forget k H).map m) m
    exact Functor.map_isIso upSmall.{u} m
  have := NatIso.isIso_of_isIso_app g.app
  refine ⟨⟨inv g.app, fun z ↦ ?_⟩, SectionCat.Hom.ext (IsIso.hom_inv_id g.app),
    SectionCat.Hom.ext (IsIso.inv_hom_id g.app)⟩
  have e : (torsors k H).smallProjection.map (g.app.app z) ≫
      (torsors k H).smallProjection.map ((inv g.app).app z) = 𝟙 _ := by
    rw [← Functor.map_comp, ← NatTrans.comp_app, IsIso.hom_inv_id, NatTrans.id_app,
      CategoryTheory.Functor.map_id]
  rw [g.w z] at e
  exact ((eqToHom_comp_iff _ _ _).1 e).trans (Category.comp_id _)

end DerivedGeometry.TorsorValues

end
