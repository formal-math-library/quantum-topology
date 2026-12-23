import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationRestrict
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UniversalBaseChange
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Pushforward

/-!
# Mapping objects preserve fibre products by paths

A path in the mapping object of `N` and `V` over a constant path of the base is a map out of the
triples times the interval, so the mapping object into a fibre product by paths is the fibre
product by paths of the mapping objects.  In particular the loops of a mapping object are the
mapping object into the loops.

## Main definitions

* `InfinityCat.mappingFibration.pathsIso`: the isomorphism, compatible with both projections.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

variable {S : SSet.{u}} {X U V : Over S}

namespace mappingFibration

variable {N W W' T : Over S} {A : SSet.{u}}

/-- Maps out of cylinders of triples are natural in the target. -/
theorem cylinderAdjunct_postcomp (g : W ⟶ W')
    (h : cylinderOver T A ⟶ mappingFibration N W) (h' : cylinderOver T A ⟶ mappingFibration N W')
    (hh : h'.left = h.left ≫ (postcomp N g).left) :
    cylinderAdjunct h' = cylinderAdjunct h ≫ g.left := by
  obtain rfl : h' = h ≫ postcomp N g := Over.OverMorphism.ext hh
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (cylinderTriple T.hom N.hom A ≫ ·)
    (congrArg CommaMorphism.left (adjunct_postcomp h g))

/-- The map out of a cylinder given by a map out of the cylinder of triples. -/
def cylinderOfAdjunct (G : arrowTriples T.hom N.hom ⊗ A ⟶ W.left)
    (hG : G ≫ W.hom = fst _ _ ≫ arrowTriples.hom T.hom N.hom) :
    cylinderOver T A ⟶ mappingFibration N W :=
  ofAdjunct (Over.homMk (inv (cylinderTriple T.hom N.hom A) ≫ G) (by
    rw [Category.assoc, hG, IsIso.inv_comp_eq]
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ N.hom)
      (cylinderTriple_end T.hom N.hom A)).trans (Category.assoc _ _ _))).symm))

/-- It gives back the map out of the cylinder of triples. -/
theorem cylinderAdjunct_cylinderOfAdjunct (G : arrowTriples T.hom N.hom ⊗ A ⟶ W.left)
    (hG : G ≫ W.hom = fst _ _ ≫ arrowTriples.hom T.hom N.hom) :
    cylinderAdjunct (cylinderOfAdjunct G hG) = G := by
  rw [cylinderAdjunct, cylinderOfAdjunct, adjunctMap_ofAdjunct]
  exact IsIso.hom_inv_id_assoc _ _

/-- Maps out of cylinders are determined by their maps out of cylinders of triples. -/
theorem cylinderAdjunct_injective {c c' : cylinderOver T A ⟶ mappingFibration N W}
    (h : cylinderAdjunct c = cylinderAdjunct c') : c = c' :=
  hom_ext_adjunctMap ((cancel_epi (cylinderTriple T.hom N.hom A)).1 h)

/-- Triples at a point of the parameter of a cylinder. -/
theorem section_cylinderTriple (v : A _⦋0⦌) (T : Over S) :
    lift (𝟙 _) (SSet.const v) ≫ cylinderTriple T.hom N.hom A =
      arrowTriplesMap (lift (𝟙 T.left) (SSet.const v))
        ((lift_fst_assoc _ _ _).trans (Category.id_comp _)) N.hom := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, cylinderTriple_point, arrowTriplesMap, triplesLift_point]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · rw [Category.assoc, cylinderTriple_arrow, arrowTriplesMap, triplesLift_arrow, lift_fst_assoc,
      Category.id_comp]
  · rw [Category.assoc, cylinderTriple_end, arrowTriplesMap, triplesLift_end, lift_fst_assoc,
      Category.id_comp]

/-- The end of a map out of a cylinder, read on triples. -/
theorem adjunctMap_section (v : A _⦋0⦌) (c : cylinderOver T A ⟶ mappingFibration N W)
    (a : T ⟶ mappingFibration N W) (ha : a.left = lift (𝟙 _) (SSet.const v) ≫ c.left) :
    adjunctMap a = lift (𝟙 _) (SSet.const v) ≫ cylinderAdjunct c := by
  let i : T ⟶ cylinderOver T A := Over.homMk (lift (𝟙 T.left) (SSet.const v))
    ((lift_fst_assoc _ _ _).trans (Category.id_comp _))
  obtain rfl : a = i ≫ c := Over.OverMorphism.ext ha
  rw [adjunctMap_comp, cylinderAdjunct, ← Category.assoc, section_cylinderTriple]
  rfl

variable (N) (f : X ⟶ V) (g : U ⟶ V)

/-- The tautological path of maps out of triples. -/
abbrev universalPath : arrowTriples (mappingFibration N (pathFibreProduct f g)).hom N.hom ⊗ Δ[1] ⟶
    V.left :=
  (adjunctMap (𝟙 (mappingFibration N (pathFibreProduct f g))) ▷ Δ[1]) ≫
    pathFibreProduct.homotopy f g

/-- The tautological path lies over constant paths. -/
theorem universalPath_hom : universalPath N f g ≫ V.hom =
    fst _ _ ≫ arrowTriples.hom (mappingFibration N (pathFibreProduct f g)).hom N.hom := by
  rw [Category.assoc, pathFibreProduct.homotopy_hom, whiskerRight_fst_assoc, adjunctMap_hom]

/-- The end of the tautological path of mapping objects is the composite with a projection. -/
theorem section_cylinderOfAdjunct {X' : Over S} (v : (Δ[1] : SSet.{u}) _⦋0⦌)
    (p : pathFibreProduct f g ⟶ X') (q : X' ⟶ V)
    (h : lift (𝟙 _) (SSet.const v) ≫ pathFibreProduct.homotopy f g = p.left ≫ q.left) :
    lift (𝟙 _) (SSet.const v) ≫ (cylinderOfAdjunct (universalPath N f g)
        (universalPath_hom N f g)).left =
      (postcomp N p).left ≫ (postcomp N q).left := by
  let a : mappingFibration N (pathFibreProduct f g) ⟶ mappingFibration N V :=
    Over.homMk (lift (𝟙 _) (SSet.const v) ≫
      (cylinderOfAdjunct (universalPath N f g) (universalPath_hom N f g)).left) (by
        rw [Category.assoc, Over.w (cylinderOfAdjunct _ _)]
        exact (lift_fst_assoc _ _ _).trans (Category.id_comp _))
  refine congrArg CommaMorphism.left (hom_ext_adjunctMap (f := a)
    (g := postcomp N p ≫ postcomp N q) ?_)
  rw [adjunctMap_section v _ a rfl, cylinderAdjunct_cylinderOfAdjunct, ← Category.assoc,
    show lift (𝟙 _) (SSet.const v) ≫
        adjunctMap (𝟙 (mappingFibration N (pathFibreProduct f g))) ▷ Δ[1] =
      adjunctMap (𝟙 (mappingFibration N (pathFibreProduct f g))) ≫ lift (𝟙 _) (SSet.const v) from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), Category.assoc, h,
    ← Category.id_comp (postcomp N p), Category.assoc]
  refine Eq.trans ?_ (congrArg CommaMorphism.left ((adjunct_postcomp _ q).trans
    (congrArg (· ≫ q) (adjunct_postcomp _ p)))).symm
  exact (Category.assoc _ _ _).symm

/-- From maps into the fibre product by paths to paths of maps. -/
def toPaths : mappingFibration N (pathFibreProduct f g) ⟶
    pathFibreProduct (postcomp N f) (postcomp N g) :=
  pathFibreProduct.ofPath (postcomp N (pathFibreProduct.fst f g))
    (postcomp N (pathFibreProduct.snd f g))
    (cylinderOfAdjunct (universalPath N f g) (universalPath_hom N f g)).left
    (Over.w (cylinderOfAdjunct (universalPath N f g) (universalPath_hom N f g)))
    (by
      exact section_cylinderOfAdjunct N f g _ _ f
        (pathFibreProduct.ι₀_homotopy f g))
    (by
      exact section_cylinderOfAdjunct N f g _ _ g
        (pathFibreProduct.ι₁_homotopy f g))

/-- The path of maps, as a map out of a cylinder. -/
abbrev pathCylinder :
    cylinderOver (pathFibreProduct (postcomp N f) (postcomp N g)) Δ[1] ⟶ mappingFibration N V :=
  Over.homMk (pathFibreProduct.homotopy (postcomp N f) (postcomp N g))
    (pathFibreProduct.homotopy_hom _ _)

/-- The end of a path of maps, read on triples. -/
theorem section_pathCylinder {X' : Over S} (v : (Δ[1] : SSet.{u}) _⦋0⦌) (q : X' ⟶ V)
    (p : pathFibreProduct (postcomp N f) (postcomp N g) ⟶ mappingFibration N X')
    (h : lift (𝟙 _) (SSet.const v) ≫ pathFibreProduct.homotopy (postcomp N f) (postcomp N g) =
      p.left ≫ (postcomp N q).left) :
    lift (𝟙 _) (SSet.const v) ≫ cylinderAdjunct (pathCylinder N f g) =
      adjunctMap p ≫ q.left := by
  rw [← adjunctMap_section v (pathCylinder N f g) (p ≫ postcomp N q) h.symm]
  exact congrArg CommaMorphism.left (adjunct_postcomp p q)

/-- The map out of the triples of paths of maps. -/
def ofPathsAdjunct :
    (arrowsOut N).obj (pathFibreProduct (postcomp N f) (postcomp N g)) ⟶ pathFibreProduct f g :=
  pathFibreProduct.ofPath (adjunct (pathFibreProduct.fst (postcomp N f) (postcomp N g)))
    (adjunct (pathFibreProduct.snd (postcomp N f) (postcomp N g)))
    (cylinderAdjunct (pathCylinder N f g))
    (cylinderTriple_comp _ _ _ _ (adjunctMap_hom (pathCylinder N f g)))
    (by
      exact section_pathCylinder N f g _ f _
        (pathFibreProduct.ι₀_homotopy _ _))
    (by
      exact section_pathCylinder N f g _ g _
        (pathFibreProduct.ι₁_homotopy _ _))

/-- From paths of maps to maps into the fibre product by paths. -/
def ofPaths : pathFibreProduct (postcomp N f) (postcomp N g) ⟶
    mappingFibration N (pathFibreProduct f g) :=
  ofAdjunct (ofPathsAdjunct N f g)

/-- The inverse commutes with the first projections. -/
theorem ofPaths_fst : ofPaths N f g ≫ postcomp N (pathFibreProduct.fst f g) =
    pathFibreProduct.fst (postcomp N f) (postcomp N g) :=
  (ofAdjunct_postcomp _ _).trans ((congrArg ofAdjunct
    (pathFibreProduct.ofPath_fst _ _ _ _ _ _ :
      ofPathsAdjunct N f g ≫ pathFibreProduct.fst f g = _)).trans (ofAdjunct_adjunct _))

/-- The inverse commutes with the second projections. -/
theorem ofPaths_snd : ofPaths N f g ≫ postcomp N (pathFibreProduct.snd f g) =
    pathFibreProduct.snd (postcomp N f) (postcomp N g) :=
  (ofAdjunct_postcomp _ _).trans ((congrArg ofAdjunct
    (pathFibreProduct.ofPath_snd _ _ _ _ _ _ :
      ofPathsAdjunct N f g ≫ pathFibreProduct.snd f g = _)).trans (ofAdjunct_adjunct _))

/-- The map to paths commutes with the first projections. -/
theorem toPaths_fst : toPaths N f g ≫ pathFibreProduct.fst (postcomp N f) (postcomp N g) =
    postcomp N (pathFibreProduct.fst f g) :=
  pathFibreProduct.ofPath_fst _ _ _ _ _ _

/-- The map to paths commutes with the second projections. -/
theorem toPaths_snd : toPaths N f g ≫ pathFibreProduct.snd (postcomp N f) (postcomp N g) =
    postcomp N (pathFibreProduct.snd f g) :=
  pathFibreProduct.ofPath_snd _ _ _ _ _ _

/-- **Mapping objects preserve fibre products by paths.** -/
def pathsIso : mappingFibration N (pathFibreProduct f g) ≅
    pathFibreProduct (postcomp N f) (postcomp N g) where
  hom := toPaths N f g
  inv := ofPaths N f g
  hom_inv_id := by
    refine hom_ext_adjunctMap ?_
    rw [adjunctMap_comp, ofPaths, adjunctMap_ofAdjunct]
    refine pathFibreProduct.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, ofPathsAdjunct]
      refine (congrArg (_ ≫ ·)
        (congrArg CommaMorphism.left (pathFibreProduct.ofPath_fst _ _ _ _ _ _))).trans ?_
      refine (adjunctMap_comp _ _).symm.trans ?_
      rw [toPaths_fst, ← Category.id_comp (postcomp N _)]
      exact congrArg CommaMorphism.left (adjunct_postcomp _ _)
    · rw [Category.assoc, ofPathsAdjunct]
      refine (congrArg (_ ≫ ·)
        (congrArg CommaMorphism.left (pathFibreProduct.ofPath_snd _ _ _ _ _ _))).trans ?_
      refine (adjunctMap_comp _ _).symm.trans ?_
      rw [toPaths_snd, ← Category.id_comp (postcomp N _)]
      exact congrArg CommaMorphism.left (adjunct_postcomp _ _)
    · rw [comp_whiskerRight_assoc, ofPathsAdjunct]
      refine (congrArg (_ ≫ ·) (pathFibreProduct.ofPath_homotopy _ _ _ _ _ _)).trans ?_
      rw [← cylinderAdjunct_natural (toPaths N f g) (pathCylinder N f g)
          (cylinderOfAdjunct (universalPath N f g) (universalPath_hom N f g))
          (pathFibreProduct.ofPath_homotopy _ _ _ _ _ _).symm,
        cylinderAdjunct_cylinderOfAdjunct]
  inv_hom_id := by
    refine Over.OverMorphism.ext (pathFibreProduct.hom_ext ?_ ?_ ?_)
    · rw [Over.comp_left, Category.assoc, Over.id_left]
      refine Eq.trans ?_ (Category.id_comp _).symm
      exact (congrArg (_ ≫ ·) (congrArg CommaMorphism.left (toPaths_fst N f g))).trans
        (congrArg CommaMorphism.left (ofPaths_fst N f g))
    · rw [Over.comp_left, Category.assoc, Over.id_left]
      refine Eq.trans ?_ (Category.id_comp _).symm
      exact (congrArg (_ ≫ ·) (congrArg CommaMorphism.left (toPaths_snd N f g))).trans
        (congrArg CommaMorphism.left (ofPaths_snd N f g))
    · rw [Over.comp_left, Over.id_left]
      rw [comp_whiskerRight_assoc, toPaths, id_whiskerRight, Category.id_comp]
      refine (congrArg (_ ≫ ·) (pathFibreProduct.ofPath_homotopy _ _ _ _ _ _)).trans ?_
      let c : cylinderOver (pathFibreProduct (postcomp N f) (postcomp N g)) Δ[1] ⟶
          mappingFibration N V :=
        Over.homMk ((ofPaths N f g).left ▷ Δ[1] ≫
            (cylinderOfAdjunct (universalPath N f g) (universalPath_hom N f g)).left) (by
          rw [Category.assoc, Over.w (cylinderOfAdjunct _ _)]
          exact (whiskerRight_fst_assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w (ofPaths N f g))))
      refine congrArg CommaMorphism.left (cylinderAdjunct_injective (c := c)
        (c' := pathCylinder N f g) ?_)
      rw [cylinderAdjunct_natural (ofPaths N f g) _ c rfl, cylinderAdjunct_cylinderOfAdjunct,
        universalPath, ← comp_whiskerRight_assoc, ← adjunctMap_comp, Category.comp_id, ofPaths,
        adjunctMap_ofAdjunct, ofPathsAdjunct]
      exact pathFibreProduct.ofPath_homotopy _ _ _ _ _ _

end mappingFibration

end InfinityCat

end
