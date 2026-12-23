import Canon.FusionFieldTheory.Proofs.Core.Composition
import Canon.HigherCat.SegalComposite
import Canon.Lemmas.HigherCat.WitnessEdges

/-!
# Composition on homotopy categories of spaces of arrows

A simplicial space has the same homotopy category as its simplicial space of spaces, so for a
2-fold Segal space the categories of arrows are the homotopy categories of the spaces of arrows.
Under this identification the composition functor on homotopy categories of a complete 2-fold
Segal space is horizontal composition.

## Main statements

* `Published2.Links.SegalSpace.isEquivalence_fromComponents`: the category of objects and path
  components of arrows of a 1-uple simplicial space is its homotopy category.
* `Published2.Links.SegalSpace.nonempty_horizontalComp_iso`: horizontal composition is the
  composition functor.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace Published2.Links.SegalSpace

/-- An index of a 1-uple simplicial space is given by its only entry. -/
def indexIso (K : Fin 1 → SimplexCategory) : (consFunctor 0).obj (K 0, zeroIndex 0) ≅ K where
  hom i := Fin.cases (𝟙 (K 0)) (fun j => j.elim0) i
  inv i := Fin.cases (𝟙 (K 0)) (fun j => j.elim0) i
  hom_inv_id := by
    funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact Category.comp_id (𝟙 (K 0))
  inv_hom_id := by
    funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact Category.comp_id (𝟙 (K 0))

/-- A 1-uple simplicial space is the one of its simplicial space. -/
noncomputable def zeroSliceIso (W : NUpleSimplicialSpace.{u} 1) :
    W ≅ ofSimplicial.obj W.zeroSlice :=
  NatIso.ofComponents (fun K => W.mapIso (indexIso K.unop).op)
    (fun {K L} f => by
      refine (W.map_comp _ _).symm.trans (Eq.trans ?_ (W.map_comp _ _))
      refine congrArg W.map (Quiver.Hom.unop_inj (funext fun i => ?_))
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact (Category.id_comp (f.unop 0)).trans (Category.comp_id (f.unop 0)).symm)

variable {W V : NUpleSimplicialSpace.{u} 1}

/-- The identification is natural. -/
theorem zeroSliceIso_naturality (φ : W ⟶ V) :
    (zeroSliceIso W).hom ≫ ofSimplicial.map (zeroSliceHom φ) = φ ≫ (zeroSliceIso V).hom :=
  NatTrans.ext (funext fun K => φ.naturality (indexIso K.unop).hom.op)

/-- The identification does not change objects. -/
theorem objMap_zeroSliceIso_hom (x : W.Obj) : objMap (zeroSliceIso W).hom x = W.objZero x :=
  congrArg (fun q => (W.map (Quiver.Hom.op q)).app (op ⦋0⦌) x) (hom_zeroIndex_ext _ _)

variable (W) in
/-- The category of objects and path components of arrows, in the homotopy category of the
simplicial space. -/
noncomputable def componentInclusion : ComponentCat W ⥤ hoCat (ofSimplicial.obj W.zeroSlice) :=
  inducedFunctor fun f : W.Obj => hoCat.mk (X := ofSimplicial.obj W.zeroSlice) (W.objZero f)

/-- The inclusion is natural. -/
noncomputable def componentInclusionIso (φ : W ⟶ V) :
    componentMap φ ⋙ componentInclusion V ≅
      componentInclusion W ⋙ hoCat.map (ofSimplicial.map (zeroSliceHom φ)) :=
  NatIso.ofComponents (fun x => eqToIso (hoCat_map_zeroSliceHom_obj φ x).symm) fun {x y} a => by
    have hx := hoCat_map_zeroSliceHom_obj φ x
    have hy := hoCat_map_zeroSliceHom_obj φ y
    change (eqToHom hx.symm ≫ (hoCat.map (ofSimplicial.map (zeroSliceHom φ))).map a.hom ≫
      eqToHom hy) ≫ eqToHom hy.symm =
        eqToHom hx.symm ≫ (hoCat.map (ofSimplicial.map (zeroSliceHom φ))).map a.hom
    simp

/-- An isomorphism of n-uple simplicial spaces induces an equivalence of homotopy categories. -/
theorem isEquivalence_map_hom {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} (e : X ≅ Y) :
    (hoCat.map e.hom).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (hoCat.map e.hom) (hoCat.map e.inv)
    (eqToIso (by rw [← hoCat.map_comp, e.hom_inv_id, hoCat.map_id]))
    (eqToIso (by rw [← hoCat.map_comp, e.inv_hom_id, hoCat.map_id]))).isEquivalence_functor

variable (W) in
/-- From the category of objects and path components of arrows to the homotopy category. -/
noncomputable def fromComponents : ComponentCat W ⥤ hoCat W :=
  componentInclusion W ⋙ hoCat.map (zeroSliceIso W).inv

/-- The functor to the homotopy category does not change objects. -/
theorem fromComponents_obj (x : W.Obj) : (fromComponents W).obj x = hoCat.mk x := by
  have h : objMap (zeroSliceIso W).inv (objMap (zeroSliceIso W).hom x) = x :=
    congrArg (fun φ : W ⟶ W => objMap φ x) (zeroSliceIso W).hom_inv_id
  rw [objMap_zeroSliceIso_hom] at h
  exact congrArg hoCat.mk h

variable (W) in
/-- The category of objects and path components of arrows of a 1-uple simplicial space is its
homotopy category. -/
theorem isEquivalence_fromComponents : (fromComponents W).IsEquivalence := by
  have : (hoCat.map (zeroSliceIso W).inv).IsEquivalence :=
    isEquivalence_map_hom (zeroSliceIso W).symm
  have : (componentInclusion W).IsEquivalence :=
    { faithful := inferInstanceAs (inducedFunctor _).Faithful
      full := inferInstanceAs (inducedFunctor _).Full
      essSurj := ⟨fun p => by
        obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 p
        have h : W.objZero (objMap (zeroSliceIso W).inv y) = y := by
          rw [← objMap_zeroSliceIso_hom]
          exact congrArg (fun φ : _ ⟶ ofSimplicial.obj W.zeroSlice => objMap φ y)
            (zeroSliceIso W).inv_hom_id
        exact ⟨objMap (zeroSliceIso W).inv y, ⟨eqToIso
          (congrArg (hoCat.mk (X := ofSimplicial.obj W.zeroSlice)) h)⟩⟩⟩ }
  exact Functor.isEquivalence_trans _ _

/-- The functor to the homotopy category is natural. -/
noncomputable def fromComponentsIso (φ : W ⟶ V) :
    componentMap φ ⋙ fromComponents V ≅ fromComponents W ⋙ hoCat.map φ :=
  have h : hoCat.map (ofSimplicial.map (zeroSliceHom φ)) ⋙ hoCat.map (zeroSliceIso V).inv =
      hoCat.map (zeroSliceIso W).inv ⋙ hoCat.map φ := by
    rw [← hoCat.map_comp, ← hoCat.map_comp]
    refine congrArg hoCat.map ?_
    rw [Iso.comp_inv_eq, Category.assoc, ← zeroSliceIso_naturality, Iso.inv_hom_id_assoc]
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (componentInclusionIso φ) (hoCat.map (zeroSliceIso V).inv) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (componentInclusion W) (eqToIso h) ≪≫
        (Functor.associator _ _ _).symm

section Composition

open FusionFieldTheory.Core

variable {X : NUpleSimplicialSpace.{u} 2} (f g h : X.Obj)

/-- The first side of a triangle, in the homotopy category of the space of arrows. -/
noncomputable def firstEdgeIso :
    X.firstEdge f g h ⋙ fromComponents (X.homSpace f g) ≅
      fromComponents (X.compSpace f g h) ⋙ hoCat.map (X.compFirst f g h) :=
  eqToIso (congrArg (· ⋙ fromComponents (X.homSpace f g)) (X.firstEdge_eq_compFirst f g h)) ≪≫
    fromComponentsIso (X.compFirst f g h)

/-- The second side of a triangle, in the homotopy category of the space of arrows. -/
noncomputable def secondEdgeIso :
    X.secondEdge f g h ⋙ fromComponents (X.homSpace g h) ≅
      fromComponents (X.compSpace f g h) ⋙ hoCat.map (X.compSecond f g h) :=
  eqToIso (congrArg (· ⋙ fromComponents (X.homSpace g h)) (X.secondEdge_eq_compSecond f g h)) ≪≫
    fromComponentsIso (X.compSecond f g h)

/-- The long side of a triangle, in the homotopy category of the space of arrows. -/
noncomputable def longEdgeIso :
    X.longEdge f g h ⋙ fromComponents (X.homSpace f h) ≅
      fromComponents (X.compSpace f g h) ⋙ hoCat.map (X.compComposite f g h) :=
  eqToIso (congrArg (· ⋙ fromComponents (X.homSpace f h)) (X.longEdge_eq_compComposite f g h)) ≪≫
    fromComponentsIso (X.compComposite f g h)

/-- The two short sides of a triangle, in the homotopy categories of the spaces of arrows. -/
noncomputable def twoEdgesIso :
    X.twoEdges f g h ⋙ (fromComponents (X.homSpace f g)).prod (fromComponents (X.homSpace g h)) ≅
      fromComponents (X.compSpace f g h) ⋙ witnessPair f g h :=
  NatIso.ofComponents
    (fun t => Iso.prod ((firstEdgeIso f g h).app t) ((secondEdgeIso f g h).app t)) fun a =>
      Prod.ext ((firstEdgeIso f g h).hom.naturality a) ((secondEdgeIso f g h).hom.naturality a)

/-- In a complete 2-fold Segal space horizontal composition is the composition functor on the
homotopy categories of the spaces of arrows. -/
theorem nonempty_horizontalComp_iso (hX : IsCompleteNFoldSegal X) :
    Nonempty (horizontalComp hX.1 f g h ⋙ fromComponents (X.homSpace f h) ≅
      (fromComponents (X.homSpace f g)).prod (fromComponents (X.homSpace g h)) ⋙
        compositionFunctor f g h hX) := by
  have := isEquivalence_twoEdges hX.1 f g h
  let P := (fromComponents (X.homSpace f g)).prod (fromComponents (X.homSpace g h))
  let e : X.longEdge f g h ⋙ fromComponents (X.homSpace f h) ≅
      X.twoEdges f g h ⋙ P ⋙ compositionFunctor f g h hX :=
    longEdgeIso f g h ≪≫
      Functor.isoWhiskerLeft _ (compositionFunctorIso f g h hX).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (twoEdgesIso f g h).symm _ ≪≫ Functor.associator _ _ _
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (X.twoEdges f g h).asEquivalence.counitIso _ ≪≫
        Functor.leftUnitor _⟩

end Composition

end Published2.Links.SegalSpace
