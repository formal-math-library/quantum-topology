import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Comparison
import Canon.HigherCat.SegalHomotopyCategory
import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom

/-!
# Objects of a multi-simplicial space and the homotopy category of a Segal space

The objects `Canon.MultiSimplicialSpace.Object` of an `n`-uple simplicial space are its objects
`HigherCat.NUpleSimplicialSpace.Obj`.

For a Segal space `X` the homotopy category `Canon.SimplicialSpace.HomotopyCategory`, whose
morphisms are components of homotopy fibres, is isomorphic to
`HigherCat.segalHomotopyCategory`, which is given by generators and relations, and the functors
induced by maps of Segal spaces agree. The isomorphism is the identity on objects.

## Main definitions and results

* `Published3.Links.SegalHomotopy.object_agreement`
* `Published3.Links.SegalHomotopy.homClassEquiv`: the two sets of morphisms, with
  `homClassEquiv_id`, `homClassEquiv_comp` and `homClassEquiv_ofSimplex` for identities,
  composites and edges.
* `Published3.Links.SegalHomotopy.homotopyCategoryIso`: the two categories.
* `Published3.Links.SegalHomotopy.homClassEquiv_mapHom` and
  `Published3.Links.SegalHomotopy.map_agreement`: the induced functors.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace Published3.Links.SegalHomotopy

/-- The objects of an `n`-uple simplicial space are the same in the two parts of the library. -/
theorem object_agreement {n : ℕ} (X : Canon.MultiSimplicialSpace.{u} n) :
    X.Object = NUpleSimplicialSpace.Obj X :=
  rfl

variable {X Y : Canon.SimplicialSpace.{0}} (hX : X.IsSegalSpace) (hY : Y.IsSegalSpace)

/-- The functor from the official homotopy category, the identity on objects. -/
noncomputable def comparison :
    segalHomotopyCategory (ofSimplicial.obj X) ⥤ X.HomotopyCategory hX :=
  (Bridge.toSegalHomotopy (X := ofSimplicial.obj X) (Bridge.isSegalSpace_of_canon hX)).copyObj
    (fun p => { pt := p.as }) fun p => eqToIso
      (congrArg Canon.SimplicialSpace.HomotopyCategory.mk (ofSimplicial_objZero X p.as))

/-- The functor `comparison` is the equivalence `HigherCat.Bridge.toSegalHomotopy`. -/
theorem comparison_eq :
    comparison hX = Bridge.toSegalHomotopy (X := ofSimplicial.obj X)
      (Bridge.isSegalSpace_of_canon hX) :=
  CategoryTheory.Functor.ext (fun p => congrArg Canon.SimplicialSpace.HomotopyCategory.mk
    (ofSimplicial_objZero X p.as).symm) fun _ _ _ => rfl

/-- The functor `comparison` is bijective on morphisms. -/
theorem comparison_map_bijective (p q : hoCat (ofSimplicial.obj X)) :
    Function.Bijective ((comparison hX).map : (p ⟶ q) → _) := by
  have : (comparison hX).IsEquivalence := by
    rw [comparison_eq]
    exact Bridge.toSegalHomotopy_isEquivalence _
  exact ⟨(comparison hX).map_injective, (comparison hX).map_surjective⟩

/-- The components of the homotopy fibre over `(x, y)` are the morphisms from `x` to `y` of the
official homotopy category. -/
noncomputable def homClassEquiv (x y : (X _⦋0⦌) _⦋0⦌) :
    X.HomClass x y ≃ Quiver.Hom (V := segalHomotopyCategory (ofSimplicial.obj X))
      (hoCat.mk x) (hoCat.mk y) :=
  (Equiv.ofBijective _ (comparison_map_bijective hX (hoCat.mk x) (hoCat.mk y))).symm

/-- The functor `comparison` undoes `homClassEquiv`. -/
theorem comparison_map_homClassEquiv {x y : (X _⦋0⦌) _⦋0⦌} (f : X.HomClass x y) :
    (comparison hX).map (homClassEquiv hX x y f) = f :=
  (Equiv.ofBijective _ (comparison_map_bijective hX (hoCat.mk x) (hoCat.mk y))).apply_symm_apply f

/-- The class of the degenerate edge at `x` is the identity of `x`. -/
theorem homClassEquiv_id (x : (X _⦋0⦌) _⦋0⦌) :
    homClassEquiv hX x x (Canon.SimplicialSpace.HomClass.id x) =
      𝟙 (hoCat.mk x : hoCat (ofSimplicial.obj X)) :=
  (comparison_map_bijective hX _ _).1
    ((comparison_map_homClassEquiv hX _).trans ((comparison hX).map_id (hoCat.mk x)).symm)

/-- Composites of classes are composites of morphisms. -/
theorem homClassEquiv_comp {x y z : (X _⦋0⦌) _⦋0⦌} (f : X.HomClass x y) (g : X.HomClass y z) :
    homClassEquiv hX x z (Canon.SimplicialSpace.HomClass.comp hX f g) =
      homClassEquiv hX x y f ≫ homClassEquiv hX y z g := by
  refine (comparison_map_bijective hX _ _).1 ((comparison_map_homClassEquiv hX _).trans ?_)
  refine Eq.trans ?_ ((comparison hX).map_comp _ _).symm
  exact (congrArg₂ (Canon.SimplicialSpace.HomClass.comp hX) (comparison_map_homClassEquiv hX f)
    (comparison_map_homClassEquiv hX g)).symm

/-- The class of an edge `e` from `x` to `y` is the morphism of that edge. -/
theorem homClassEquiv_ofSimplex {x y : (X _⦋0⦌) _⦋0⦌} (e : (X _⦋1⦌) _⦋0⦌)
    (hx : edgeSource X e = x) (hy : edgeTarget X e = y)
    (h : ∀ i, ![x, y] i = (X.vertexMap ⦋1⦌ i).app _ e) :
    homClassEquiv hX x y (SSet.π₀.mk (Canon.SimplicialSpace.vertexFibre.ofSimplex (b := ⦋1⦌) e h)) =
      hoCat.homOfEdge (X := ofSimplicial.obj X) e (hx.trans (ofSimplicial_objZero X x).symm)
        (hy.trans (ofSimplicial_objZero X y).symm) := by
  have := hX.isKan
  refine (comparison_map_bijective hX _ _).1 ((comparison_map_homClassEquiv hX _).trans ?_)
  have key : ∀ (a b : (X _⦋0⦌) _⦋0⦌) (ha : a = x) (hb : b = y)
      (k : ∀ i, ![a, b] i = (X.vertexMap ⦋1⦌ i).app _ e),
      (SSet.π₀.mk (Canon.SimplicialSpace.vertexFibre.ofSimplex (b := ⦋1⦌) e h) :
          ({ pt := x } : X.HomotopyCategory hX) ⟶ { pt := y }) =
        eqToHom (congrArg Canon.SimplicialSpace.HomotopyCategory.mk ha.symm) ≫
          (SSet.π₀.mk (Canon.SimplicialSpace.vertexFibre.ofSimplex (b := ⦋1⦌) e k) :
            ({ pt := a } : X.HomotopyCategory hX) ⟶ { pt := b }) ≫
            eqToHom (congrArg Canon.SimplicialSpace.HomotopyCategory.mk hb) := by
    rintro a b rfl rfl k
    exact ((Category.id_comp (obj := X.HomotopyCategory hX) _).trans (Category.comp_id _)).symm
  have k : ∀ i, ![(ofSimplicial.obj X).objZero x, (ofSimplicial.obj X).objZero y] i =
      (X.vertexMap ⦋1⦌ i).app _ e :=
    Fin.forall_fin_two.2 ⟨(ofSimplicial_objZero X x).trans hx.symm,
      (ofSimplicial_objZero X y).trans hy.symm⟩
  have hT : (Bridge.toSegalHomotopy (X := ofSimplicial.obj X)
      (Bridge.isSegalSpace_of_canon hX)).map (hoCat.homOfEdge (X := ofSimplicial.obj X) e
        (hx.trans (ofSimplicial_objZero X x).symm) (hy.trans (ofSimplicial_objZero X y).symm)) =
      SSet.π₀.mk (Canon.SimplicialSpace.vertexFibre.ofSimplex (b := ⦋1⦌) e k) :=
    (hoCat.lift_map_homMk _ _ _ _ _).trans (Bridge.reversalEquiv_mk_point e _ _ k)
  refine (key _ _ (ofSimplicial_objZero X x) (ofSimplicial_objZero X y) k).trans ?_
  exact (congrArg (fun f => eqToHom _ ≫ f ≫ eqToHom _) hT).symm

/-- The two homotopy categories of a Segal space are isomorphic, by the identity on objects and
by `homClassEquiv` on morphisms. -/
noncomputable def homotopyCategoryIso :
    Cat.of (X.HomotopyCategory hX) ≅ segalHomotopyCategory (ofSimplicial.obj X) where
  hom := Functor.toCatHom
    { obj := fun a => hoCat.mk (X := ofSimplicial.obj X) a.pt
      map := fun {a b} f => homClassEquiv hX a.pt b.pt f
      map_id := fun a => homClassEquiv_id hX a.pt
      map_comp := fun f g => homClassEquiv_comp hX f g }
  inv := Functor.toCatHom (comparison hX)
  hom_inv_id := by
    refine Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_)
    exact (comparison_map_homClassEquiv hX f).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  inv_hom_id := by
    refine Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun p q f => ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (Equiv.ofBijective _ (comparison_map_bijective hX p q)).symm_apply_apply f

/-- The functors induced by a map of Segal spaces agree. -/
theorem map_comp_comparison (F : X ⟶ Y) :
    hoCat.map (ofSimplicial.map F) ⋙ comparison hY =
      comparison hX ⋙ Canon.SimplicialSpace.HomotopyCategory.map F := by
  rw [comparison_eq, comparison_eq]
  exact Bridge.hoCat_map_comp_toSegalHomotopy (X := ofSimplicial.obj X) (Y := ofSimplicial.obj Y)
    (Bridge.isSegalSpace_of_canon hX) (Bridge.isSegalSpace_of_canon hY) (ofSimplicial.map F)

/-- The maps of classes of arrows induced by a map of Segal spaces agree. -/
theorem homClassEquiv_mapHom (F : X ⟶ Y) {x y : (X _⦋0⦌) _⦋0⦌} (f : X.HomClass x y) :
    homClassEquiv hY _ _ (Canon.SimplicialSpace.HomotopyCategory.mapHom F x y f) =
      (hoCat.map (ofSimplicial.map F)).map (homClassEquiv hX x y f) := by
  refine (comparison_map_bijective hY _ _).1 ((comparison_map_homClassEquiv hY _).trans ?_)
  refine Eq.trans ?_ ((CategoryTheory.Functor.congr_hom (map_comp_comparison hX hY F)
    (homClassEquiv hX x y f)).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm
  exact congrArg (Canon.SimplicialSpace.HomotopyCategory.mapHom F x y)
    (comparison_map_homClassEquiv hX f).symm

/-- The isomorphisms of homotopy categories carry the functor induced by a map of Segal spaces to
the official one. -/
theorem map_agreement (F : X ⟶ Y) :
    (Canon.SimplicialSpace.HomotopyCategory.map (hX := hX) (hY := hY) F).toCatHom ≫
        (homotopyCategoryIso hY).hom =
      (homotopyCategoryIso hX).hom ≫ (hoCat.map (ofSimplicial.map F)).toCatHom := by
  refine Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_)
  exact (homClassEquiv_mapHom hX hY F f).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

end Published3.Links.SegalHomotopy
