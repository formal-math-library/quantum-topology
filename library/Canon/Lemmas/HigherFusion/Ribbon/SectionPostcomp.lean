import Canon.Lemmas.HigherFusion.Ribbon.SectionRestriction

/-!
# Pseudosections along maps of the diagrams of values

A strictly natural map of diagrams of categories carries pseudosections to pseudosections,
functorially.

## Main definitions

* `HigherFusion.PseudoSection.postcomp η`: the sections pushed along `η`.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace HigherFusion.PseudoSection

variable {D : Type} [SmallCategory D] {P Q : D ⥤ Type w} {K K' : D ⥤ Cat.{v, u}}

/-- An object pushed along a map of diagrams, after an arrow. -/
theorem map_obj_app_obj (η : K ⟶ K') {d d' : D} (f : d ⟶ d') (z : K.obj d) :
    (K'.map f).toFunctor.obj ((η.app d).toFunctor.obj z) =
      (η.app d').toFunctor.obj ((K.map f).toFunctor.obj z) :=
  (congrArg (fun G => G.toFunctor.obj z) (η.naturality f)).symm

/-- A morphism pushed along a map of diagrams, after an arrow. -/
theorem map_map_app_map (η : K ⟶ K') {d d' : D} (f : d ⟶ d') {y z : K.obj d} (g : y ⟶ z) :
    (K'.map f).toFunctor.map ((η.app d).toFunctor.map g) =
      eqToHom (map_obj_app_obj η f y) ≫ (η.app d').toFunctor.map ((K.map f).toFunctor.map g) ≫
        eqToHom (map_obj_app_obj η f z).symm :=
  Functor.congr_hom (congrArg (fun G => G.toFunctor) (η.naturality f)).symm g

/-- A square pushed along a map of diagrams. -/
theorem map_square (η : K ⟶ K') {d d' : D} (f : d ⟶ d') {y z : K.obj d} {y' z' : K.obj d'}
    (i : (K.map f).toFunctor.obj y ⟶ y') (j : (K.map f).toFunctor.obj z ⟶ z') (g : y ⟶ z)
    (g' : y' ⟶ z') (h : i ≫ g' = (K.map f).toFunctor.map g ≫ j) :
    (eqToHom (map_obj_app_obj η f y) ≫ (η.app d').toFunctor.map i) ≫ (η.app d').toFunctor.map g' =
      (K'.map f).toFunctor.map ((η.app d).toFunctor.map g) ≫
        eqToHom (map_obj_app_obj η f z) ≫ (η.app d').toFunctor.map j := by
  rw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp, map_map_app_map]
  simp

/-- The section pushed along a map of diagrams of categories. -/
@[simps]
def pushObj (η : K ⟶ K') (φ : PseudoSection P K) : PseudoSection P K' where
  obj {d} x := (η.app d).toFunctor.obj (φ.obj x)
  iso {_ d'} f x := eqToIso (map_obj_app_obj η f _) ≪≫ (η.app d').toFunctor.mapIso (φ.iso f x)
  iso_id x := by simp [φ.iso_id, eqToHom_map]
  iso_comp f g x := by simp [φ.iso_comp, map_map_app_map, eqToHom_map]

/-- Pseudosections along a map of diagrams of categories. -/
def postcomp (η : K ⟶ K') : PseudoSection P K ⥤ PseudoSection P K' where
  obj := pushObj η
  map a :=
    { app := fun {d} x => (η.app d).toFunctor.map (a.app x)
      naturality := fun f x => map_square η f _ _ (a.app x) _ (a.naturality f x) }
  map_id φ := hom_ext fun x => (η.app _).toFunctor.map_id (φ.obj x)
  map_comp a b := hom_ext fun x => (η.app _).toFunctor.map_comp (a.app x) (b.app x)

end HigherFusion.PseudoSection

end
