/-
The boundary of a square of a diagram as an official matching map.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareBoundary
import Canon.Lemmas.Links2.Reedy.MatchingIso

/-!
# The boundary of a square and the matching map

For a diagram `Z` on `Γ × (Δᵒᵖ)²` the proofs restrict a square of `Z`, a simplex of its value at
the index `(⟨1⟩, (1, 1))`, to the boundary of the unit cell.  The values of `Z` over `⟨1⟩` form a
two-uple simplicial space, and the official matching map of this space at `(1, 1)` restricts a
square to its four sides.  The boundary of the unit cell consists of the four sides and of faces
without a label.  So the official matching map is the restriction of the proofs, followed by the
restriction of the boundary to the sides, which is a weak equivalence when `Z` is injectively
fibrant and satisfies the conditions of a symmetric monoidal complete two-fold Segal space.

## Main results

* `Published2.Links.CobordismLow.isIso_sidesToMatching`: the maps out of the sides of a cell form
  the official matching object, for cells of every dimension and shape.
* `Published2.Links.CobordismLow.isWeakEquivalence_boundaryToMatching`: the restriction of the
  boundary of a square to its sides.
* `Published2.Links.CobordismLow.squareBoundary_boundaryToMatching`: the matching map of a square.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace Published2.Links.CobordismLow

variable {N : ℕ} (k : Fin N → SimplexCategory) (Z : Local.Diagram N)

/-- The faces of the cell `(⟨1⟩, k)` that miss a vertex in some direction. -/
def sideFaces : LowerSet (Local.Face 1 k) where
  carrier := {G | ∃ i, G.1 i ≠ Finset.univ}
  lower' := fun _ _ hle ⟨i, hi⟩ => ⟨i, fun e => hi (Finset.univ_subset_iff.1 (e ▸ hle.1 i))⟩

/-- The values over `⟨1⟩` of a diagram on `Γ × (Δᵒᵖ)ᴺ`, as an `N`-uple simplicial space. -/
abbrev overOne : NUpleSimplicialSpace.{0} N :=
  (Functor.curry.obj Z).obj ((1 : ℕ) : SegalGamma)

variable {k} in
/-- A map out of the index `(⟨1⟩, k)` lies in the sides exactly when its multi-simplex lies in the
boundary of the representable of `k`. -/
theorem face_mem_sideFaces_iff {d : Local.Index N} (z : Local.Index.mk 1 k ⟶ d) :
    Local.face (d := d) z ∈ sideFaces k ↔
      ULift.up z.2.unop ∈ (representableBoundaryPresheaf.{0} k).obj d.2 := by
  rw [mem_representableBoundaryPresheaf_iff]
  refine exists_congr fun i => not_congr ⟨fun h x => ?_, fun h => ?_⟩
  · obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (h.ge (Finset.mem_univ x))
    exact ⟨q, hq⟩
  · exact Finset.eq_univ_of_forall fun x => by
      obtain ⟨q, hq⟩ := h x
      exact Finset.mem_image.2 ⟨q, Finset.mem_univ q, hq⟩

/-- A multi-simplex of the boundary of the representable of `k`, as a simplex of the sides. -/
def sidesPoint {m : (Fin N → SimplexCategory)ᵒᵖ} (l : SimplexCategoryᵒᵖ)
    (f : (representableBoundaryPresheaf.{0} k).toFunctor.obj m) :
    ((Local.part (sideFaces k)).toDiagram.obj (Local.Index.mk 1 m.unop)).obj l :=
  ⟨(𝟙 _, f.1.down.op), (face_mem_sideFaces_iff (d := Local.Index.mk 1 m.unop) _).2 f.2⟩

/-- The values of a map out of the sides at the multi-simplices of the boundary. -/
def sidesToBoundary : mapSpace (Local.part (sideFaces k)).toDiagram Z ⟶
    Reedy.boundaryMaps (overOne Z) k where
  app l := TypeCat.ofHom fun α =>
    { app := fun m => TypeCat.ofHom fun f =>
        (α.app (Local.Index.mk 1 m.unop)).app l (sidesPoint k l f, mapSpace.idSimplex l)
      naturality := fun m m' g => by
        ext f
        refine Eq.trans (congrArg (fun z => (α.app (Local.Index.mk 1 m'.unop)).app l
          (z, mapSpace.idSimplex l)) (Subtype.ext (Prod.ext (Category.id_comp _).symm rfl))) ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app
          (α.naturality (Local.vertexIndex 1 g.unop)) l)
            ((sidesPoint k l f, mapSpace.idSimplex l) :
              ((Local.part (sideFaces k)).toDiagram.obj (Local.Index.mk 1 m.unop)).obj l × _) }
  naturality := fun l l' g => by
    ext α
    refine NatTrans.ext (funext fun m => ?_)
    ext f
    refine Eq.trans ?_ (NatTrans.naturality_apply (α.app (Local.Index.mk 1 m.unop)) g
      ((sidesPoint k l f, mapSpace.idSimplex l) :
        ((Local.part (sideFaces k)).toDiagram.obj (Local.Index.mk 1 m.unop)).obj l × _))
    refine congrArg (fun t => (α.app (Local.Index.mk 1 m.unop)).app l' (sidesPoint k l' f, t))
      (SSet.stdSimplex.objEquiv.injective ?_)
    exact (Category.id_comp g.unop).trans (Category.comp_id g.unop).symm

/-- The multi-simplex of the boundary belonging to a simplex of the sides. -/
def boundaryPoint {d : Local.Index N} {l : SimplexCategoryᵒᵖ}
    (z : ((Local.part (sideFaces k)).toDiagram.obj d).obj l) :
    (representableBoundaryPresheaf.{0} k).toFunctor.obj d.2 :=
  ⟨⟨z.1.2.unop⟩, (face_mem_sideFaces_iff (d := d) z.1).1 z.2⟩

/-- The map of labels belonging to a simplex of the sides. -/
def labelStep {d : Local.Index N} {l : SimplexCategoryᵒᵖ}
    (z : ((Local.part (sideFaces k)).toDiagram.obj d).obj l) :
    Local.Index.mk 1 d.2.unop ⟶ d :=
  (z.1.1, 𝟙 d.2)

/-- The map out of the sides with given values at the multi-simplices of the boundary. -/
def boundaryToSides (l : SimplexCategoryᵒᵖ) (φ : (Reedy.boundaryMaps (overOne Z) k).obj l) :
    (mapSpace (Local.part (sideFaces k)).toDiagram Z).obj l where
  app d :=
    { app := fun n => TypeCat.ofHom fun x =>
        (Z.map (labelStep k x.1)).app n ((Z.obj (Local.Index.mk 1 d.2.unop)).map
          (SSet.stdSimplex.objEquiv x.2).op (φ.app d.2 (boundaryPoint k x.1)))
      naturality := fun n n' b => by
        ext x
        refine Eq.trans ?_ (NatTrans.naturality_apply (Z.map (labelStep k x.1)) b _)
        exact congrArg ((Z.map (labelStep k x.1)).app n') ((Z.obj _).map_comp_apply
          (SSet.stdSimplex.objEquiv x.2).op b (φ.app d.2 (boundaryPoint k x.1))) }
  naturality := fun d d' a => by
    ext n x
    have h₁ : φ.app d'.2
        (boundaryPoint k (((Local.part (sideFaces k)).toDiagram.map a).app n x.1)) =
          (Z.map (Local.vertexIndex 1 a.2.unop)).app l (φ.app d.2 (boundaryPoint k x.1)) :=
      NatTrans.naturality_apply φ a.2 (boundaryPoint k x.1)
    have h₂ : Local.vertexIndex 1 a.2.unop ≫
        labelStep k (((Local.part (sideFaces k)).toDiagram.map a).app n x.1) =
          labelStep k x.1 ≫ a :=
      Prod.ext (Category.id_comp _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    have h₃ := congrArg (fun f => (Z.map f).app n ((Z.obj (Local.Index.mk 1 d.2.unop)).map
      (SSet.stdSimplex.objEquiv x.2).op (φ.app d.2 (boundaryPoint k x.1)))) h₂
    simp only [Functor.map_comp, NatTrans.comp_app_apply] at h₃
    refine Eq.trans (congrArg ((Z.map _).app n) ?_) h₃
    exact (congrArg _ h₁).trans
      (NatTrans.naturality_apply (Z.map (Local.vertexIndex 1 a.2.unop)) _ _).symm

/-- A map out of the sides is built from its values. -/
theorem boundaryToSides_sidesToBoundary (l : SimplexCategoryᵒᵖ)
    (α : (mapSpace (Local.part (sideFaces k)).toDiagram Z).obj l) :
    boundaryToSides k Z l ((sidesToBoundary k Z).app l α) = α := by
  refine NatTrans.ext (funext fun d => ?_)
  ext n x
  have h₁ := NatTrans.naturality_apply (α.app (Local.Index.mk 1 d.2.unop))
    (SSet.stdSimplex.objEquiv x.2).op
      ((sidesPoint k l (boundaryPoint k x.1), mapSpace.idSimplex l) :
        ((Local.part (sideFaces k)).toDiagram.obj (Local.Index.mk 1 d.2.unop)).obj l × _)
  refine (congrArg ((Z.map (labelStep k x.1)).app n) h₁.symm).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (α.naturality (labelStep k x.1)) n) _).symm.trans ?_
  refine congrArg ((α.app d).app n) (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
  · exact Category.id_comp _
  · exact Category.comp_id _
  · exact SSet.stdSimplex.objEquiv.injective
      (Category.comp_id (SSet.stdSimplex.objEquiv x.2))

/-- The map with given values has these values. -/
theorem sidesToBoundary_boundaryToSides (l : SimplexCategoryᵒᵖ)
    (φ : (Reedy.boundaryMaps (overOne Z) k).obj l) :
    (sidesToBoundary k Z).app l (boundaryToSides k Z l φ) = φ := by
  refine NatTrans.ext (funext fun m => ?_)
  ext f
  change (Z.map (𝟙 (Local.Index.mk 1 m.unop))).app l
    ((Z.obj (Local.Index.mk 1 m.unop)).map (𝟙 l.unop).op (φ.app m f)) = φ.app m f
  simp

/-- The maps out of the sides are the maps from the boundary of the representable. -/
theorem isIso_sidesToBoundary : IsIso (sidesToBoundary k Z) :=
  have : ∀ l, IsIso ((sidesToBoundary k Z).app l) := fun l => (isIso_iff_bijective _).2
    ⟨Function.LeftInverse.injective (boundaryToSides_sidesToBoundary k Z l),
      Function.RightInverse.surjective (sidesToBoundary_boundaryToSides k Z l)⟩
  NatIso.isIso_of_isIso_app _

/-- The restriction of the maps out of the sides to the faces of the cell, with values in the
official matching object. -/
def sidesToMatching : mapSpace (Local.part (sideFaces k)).toDiagram Z ⟶
    Reedy.matchingObject (Reedy.multiSimplices N).op (overOne Z) (op k) :=
  sidesToBoundary k Z ≫ (Reedy.matchingIso (overOne Z) k).inv

/-- **Maps out of the sides form the matching object**: for every diagram `Z` on `Γ × (Δᵒᵖ)ᴺ` and
every multi-index `k`, the space of maps to `Z` from the sides of the cell `(⟨1⟩, k)` is isomorphic
to the official matching object at `k` of the values of `Z` over `⟨1⟩`. -/
theorem isIso_sidesToMatching : IsIso (sidesToMatching k Z) :=
  have := isIso_sidesToBoundary k Z
  IsIso.comp_isIso

/-- The restriction of the maps out of the boundary of the unit square to its sides, with values in
the official matching object at `(1, 1)`. -/
def boundaryToMatching (Z : Local.Diagram 2) :
    mapSpace (Local.part (Local.boundary 1 Local.unitIndex)).toDiagram Z ⟶
      Reedy.matchingObject (Reedy.multiSimplices 2).op (overOne Z) (op Local.unitIndex) :=
  mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
    (show sideFaces Local.unitIndex ≤ Local.boundary 1 Local.unitIndex from rim_le))) Z ≫
      sidesToMatching Local.unitIndex Z

/-- **The boundary of a square and its sides**: restriction from the boundary of the unit square to
its sides is a weak equivalence, for an injectively fibrant diagram `Z` that is a symmetric monoidal
complete two-fold Segal space. -/
theorem isWeakEquivalence_boundaryToMatching {Z : Local.Diagram 2}
    (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) :
    IsWeakEquivalence (boundaryToMatching Z) := by
  have := isIso_sidesToMatching Local.unitIndex Z
  have h := isWeakEquivalence_of_isIso (sidesToMatching Local.unitIndex Z)
  exact ((Bridge.isWeakEquivalence_iff _).1 (isLocal_rim.isWeakEquivalence_precomp_of_fibrant hF
    (Local.isTarget_of_isSymmetricMonoidalComplete hZ))).comp h

/-- **The boundary of a square is its image in the matching object**: for every diagram `Z` on
`Γ × (Δᵒᵖ)²`, the official matching map at `(1, 1)` of the values of `Z` over `⟨1⟩` sends a square
to the restriction of its boundary in `CobordismLow.DimensionTwo.DualPart.squareBoundary` to the
four sides. -/
theorem squareBoundary_boundaryToMatching (Z : Local.Diagram 2) :
    squareBoundary Z ≫ boundaryToMatching Z =
      Z.map (squareProj (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)) ≫
        Reedy.matchingMap (Reedy.multiSimplices 2).op (overOne Z) (op Local.unitIndex) := by
  have h : squareBoundary Z ≫ mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
      (show sideFaces Local.unitIndex ≤ Local.boundary 1 Local.unitIndex from rim_le))) Z ≫
        sidesToBoundary Local.unitIndex Z =
      Z.map (squareProj (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)) ≫
        Reedy.restrictToBoundary (overOne Z) Local.unitIndex := by
    ext l y
    refine NatTrans.ext (funext fun m => ?_)
    ext f
    refine Eq.trans (congrArg ((Z.map (squareProj (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) ≫
      Local.vertexIndex 1 f.1.down)).app l)
        ((Z.obj (Local.Index.mk 1 (cellIndex 1 1))).map_id_apply l y)) ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (Z.map_comp (squareProj (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)) (Local.vertexIndex 1 f.1.down)) l) y
  rw [← Reedy.matchingMap_matchingIso, ← Category.assoc (Z.map _)] at h
  rw [← (Iso.comp_inv_eq _).2 h]
  simp only [boundaryToMatching, sidesToMatching, Category.assoc]

end Published2.Links.CobordismLow
