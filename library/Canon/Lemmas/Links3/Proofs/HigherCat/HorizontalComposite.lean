import Canon.HigherCat.SegalHorizontalComposition
import Canon.Lemmas.Links3.Proofs.HigherCat.HomCategory
import Canon.Lemmas.Links3.Proofs.HigherCat.HomotopyAdjunction

/-!
# Horizontal composites of components of 2-morphisms

In an injectively fibrant n-fold Segal space a proof of the library composes the components of two
strict 2-morphisms along two strict triangles, `Canon.MultiSimplicialSpace.hcompClass`. These
components are the morphisms of the official categories of arrows, a strict triangle identifies its
long edge with the official composite of its short edges, and the composite is then the value of the
official functor `HigherCat.NUpleSimplicialSpace.horizontalComp`.

## Main definitions and results

* `Published3.Links.HorizontalComposite.cellEquiv`: components of 2-morphisms as official morphisms.
* `Published3.Links.HorizontalComposite.triangleIso`: the identification given by a strict triangle.
* `Published3.Links.HorizontalComposite.cellEquiv_hcompClass`: the horizontal composites agree.
-/

noncomputable section

open CategoryTheory CategoryTheory.Prod Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace CobordismLurie CobordismLurie.LabelledSimplex
open Canon.MultiSimplicialSpace (Hom IsComposite IsHComp IsNFoldSegalSpace Simplices chainSpace
  chainι exists_isHComp firstEdge hcompClass hcompClass_eq homCategory homι longEdge mapHom
  secondEdge sliceMap triangleObject triangleObject_firstEdge triangleObject_longEdge
  triangleObject_secondEdge vertexMap_hom)
open Published3.Links.HomCategory

namespace Published3.Links.HorizontalComposite

variable {n : ℕ}

section Edges

variable {W V : NUpleSimplicialSpace.{0} (n + 1)}

/-- The functor of a map sends the morphism of an edge to that of its image. -/
theorem map_homOfEdge (φ : W ⟶ V) {x y : W.Obj} {x' y' : V.Obj} (hx : x' = objMap φ x)
    (hy : objMap φ y = y') {e : (W.zeroSlice _⦋1⦌) _⦋0⦌} {e' : (V.zeroSlice _⦋1⦌) _⦋0⦌}
    (he : ((zeroSliceHom φ).app (op ⦋1⦌)).app (op ⦋0⦌) e = e')
    (hs : edgeSource W.zeroSlice e = W.objZero x) (ht : edgeTarget W.zeroSlice e = W.objZero y)
    (hs' : edgeSource V.zeroSlice e' = V.objZero x')
    (ht' : edgeTarget V.zeroSlice e' = V.objZero y') :
    eqToHom (congrArg hoCat.mk hx) ≫ (hoCat.map φ).map (hoCat.homOfEdge e hs ht) ≫
      eqToHom (congrArg hoCat.mk hy) = hoCat.homOfEdge e' hs' ht' := by
  subst he hx hy
  refine ((Category.id_comp _).trans (Category.comp_id _)).trans
    ((hoCat.map_map_homMk φ _).trans (congrArg hoCat.homMk ?_))
  dsimp only [objMap, homSpaceMap, hoPullbackFunctor.map]
  exact congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _)))

/-- A strict morphism as an edge of the line of the first direction. -/
def edge {s s' : W.Obj} (u : (Hom (X := W) s s').Object) : (W.zeroSlice _⦋1⦌) _⦋0⦌ :=
  ((lineIso W).hom.app (op ⦋1⦌)).app (op ⦋0⦌) u.1

/-- The source of the edge of a strict morphism. -/
theorem edgeSource_edge {s s' : W.Obj} (u : (Hom (X := W) s s').Object) :
    edgeSource (ofSimplicial.obj W.zeroSlice).zeroSlice (edge (W := W) u) =
      (ofSimplicial.obj W.zeroSlice).objZero (W.objZero s) :=
  (edgeSource_map (lineIso W).hom u.1).trans ((congrArg _ (vertexMap_hom u 0).symm).trans
    ((lineIso_lineObject s).trans (ofSimplicial_objZero W.zeroSlice (W.objZero s)).symm))

/-- The target of the edge of a strict morphism. -/
theorem edgeTarget_edge {s s' : W.Obj} (u : (Hom (X := W) s s').Object) :
    edgeTarget (ofSimplicial.obj W.zeroSlice).zeroSlice (edge (W := W) u) =
      (ofSimplicial.obj W.zeroSlice).objZero (W.objZero s') :=
  (edgeTarget_map (lineIso W).hom u.1).trans ((congrArg _ (vertexMap_hom u 1).symm).trans
    ((lineIso_lineObject s').trans (ofSimplicial_objZero W.zeroSlice (W.objZero s')).symm))

/-- The morphism of the category of components given by a strict morphism. -/
def arrowClass {s s' : W.Obj} (u : (Hom (X := W) s s').Object) :
    Quiver.Hom (V := ComponentCat W) s s' :=
  InducedCategory.homMk (hoCat.homOfEdge (X := ofSimplicial.obj W.zeroSlice) (edge (W := W) u)
    (edgeSource_edge u) (edgeTarget_edge u))

/-- The functor of a map on strict morphisms. -/
theorem componentMap_map_arrowClass (φ : W ⟶ V) {s s' : W.Obj} (u : (Hom (X := W) s s').Object) :
    (componentMap φ).map (arrowClass u) = arrowClass (W := V) (objMap (mapHom φ s s') u) :=
  InducedCategory.hom_ext (map_homOfEdge (ofSimplicial.map (zeroSliceHom φ))
    (zeroSliceHom_objZero φ s).symm (zeroSliceHom_objZero φ s') (congrArg (fun α =>
      (α.app (op (zeroIndex n))).app (op ⦋0⦌) u.1) (sliceMap_comp_sliceIso φ (op ⦋1⦌)).symm)
        _ _ _ _)

/-- The component of a strict morphism goes to its morphism. -/
theorem toComponentCat_map_mk (hW : Canon.IsInjectivelyFibrant W)
    (hS : ∀ l, (Canon.MultiSimplicialSpace.direction W 0 l).IsSegalSpace) {s s' : W.Obj}
    (u : (Hom (X := W) s s').Object) :
    letI := Canon.MultiSimplicialSpace.componentCategory hW hS
    (toComponentCat hW hS).map (X := s) (Y := s') (SSet.π₀.mk u) = arrowClass (W := W) u :=
  InducedCategory.hom_ext ((congrArg (fun c => eqToHom _ ≫
    (hoCat.map (ofSimplicial.mapIso (lineIso W)).hom).map c ≫ eqToHom _)
      (ComponentCategory.homEquiv_mk hW hS u)).trans
        (map_homOfEdge _ (lineIso_lineObject s).symm (lineIso_lineObject s') rfl _ _ _ _))

end Edges

section Composites

variable {X : NUpleSimplicialSpace.{0} (n + 2)} (hS : IsNFoldSegal X) {x y z : X.Obj}

/-- A strict morphism as an object of the official category of arrows. -/
abbrev arrow (p : (Hom (X := X) x y).Object) : ArrowCat X x y :=
  objMap (homTo X x y) p

/-- A strict 2-morphism as a morphism of the official category of arrows. -/
abbrev cell {p p' : (Hom (X := X) x y).Object} (f : (Hom p p').Object) : arrow p ⟶ arrow p' :=
  (componentMap (homTo X x y)).map (arrowClass f)

/-- An edge of a chain in the two categories. -/
theorem chainTo_comp_edge {a b : X.Obj} (e : pair a b ⟶ triple x y z)
    {R : chainSpace (X := X) (a := ⦋2⦌) ![x, y, z] ⟶ Hom (X := X) a b}
    (hR : R ≫ homι a b =
      chainι (X := X) (a := ⦋2⦌) ![x, y, z] ≫ (Canon.MultiSimplicialSpace.slice X).map e.1.op) :
    componentMap (ChainSimplex.chainTo (triple x y z).vert) ⋙ componentMap (simplexMap X e) =
      componentMap R ⋙ componentMap (homTo X a b) :=
  (componentMap_comp _ _).symm.trans ((congrArg componentMap
    (ChainSimplex.chainTo_comp_edge (t := triple x y z) e R hR)).trans (componentMap_comp _ _))

/-- The strict triangles as official triangles. -/
abbrev triangles (x y z : X.Obj) :
    ComponentCat (chainSpace (X := X) (a := ⦋2⦌) ![x, y, z]) ⥤ FibreCat X ![x, y, z] :=
  componentMap (ChainSimplex.chainTo ![x, y, z])

/-- The first edges of strict triangles. -/
theorem triangles_firstEdge (x y z : X.Obj) : triangles x y z ⋙ X.firstEdge x y z =
    componentMap (firstEdge x y z) ⋙ componentMap (homTo X x y) :=
  chainTo_comp_edge (edge₀₁ x y z) (HomotopyAdjunction.firstEdge_ι x y z)

/-- The second edges of strict triangles. -/
theorem triangles_secondEdge (x y z : X.Obj) : triangles x y z ⋙ X.secondEdge x y z =
    componentMap (secondEdge x y z) ⋙ componentMap (homTo X y z) :=
  chainTo_comp_edge (edge₁₂ x y z) (HomotopyAdjunction.secondEdge_ι x y z)

/-- The long edges of strict triangles. -/
theorem triangles_longEdge (x y z : X.Obj) : triangles x y z ⋙ X.longEdge x y z =
    componentMap (longEdge x y z) ⋙ componentMap (homTo X x z) :=
  chainTo_comp_edge (edge₀₂ x y z) (HomotopyAdjunction.longEdge_ι x y z)

variable {p p' : (Hom (X := X) x y).Object} {q q' : (Hom (X := X) y z).Object}
  {r r' : (Hom (X := X) x z).Object} {σ σ' : Simplices X 2}

/-- The long edge of a strict triangle is the official composite of its short edges. -/
def edgeIso (T : (chainSpace (X := X) (a := ⦋2⦌) ![x, y, z]).Object)
    (h₁ : T.map (firstEdge x y z) = p) (h₂ : T.map (secondEdge x y z) = q)
    (h₃ : T.map (longEdge x y z) = r) :
    arrow r ≅ (horizontalComp hS x y z).obj (arrow p, arrow q) :=
  compCell hS ((triangles x y z).obj T)
    ((Functor.congr_obj (triangles_firstEdge x y z) T).trans (congrArg arrow h₁))
    ((Functor.congr_obj (triangles_secondEdge x y z) T).trans (congrArg arrow h₂))
    ((Functor.congr_obj (triangles_longEdge x y z) T).trans (congrArg arrow h₃))

/-- The identification is natural for the cells over two strict triangles. -/
theorem cell_comp_edgeIso {T T' : (chainSpace (X := X) (a := ⦋2⦌) ![x, y, z]).Object}
    (A : (Hom (X := chainSpace (X := X) (a := ⦋2⦌) ![x, y, z]) T T').Object)
    {h₁ : T.map (firstEdge x y z) = p} {h₂ : T.map (secondEdge x y z) = q}
    {h₃ : T.map (longEdge x y z) = r} {h₁' : T'.map (firstEdge x y z) = p'}
    {h₂' : T'.map (secondEdge x y z) = q'} {h₃' : T'.map (longEdge x y z) = r'}
    {f : (Hom p p').Object} {g : (Hom q q').Object} {h : (Hom r r').Object}
    (hf : Canon.MultiSimplicialSpace.Object.map (sliceMap (firstEdge x y z) _) A.1 = f.1)
    (hg : Canon.MultiSimplicialSpace.Object.map (sliceMap (secondEdge x y z) _) A.1 = g.1)
    (hh : Canon.MultiSimplicialSpace.Object.map (sliceMap (longEdge x y z) _) A.1 = h.1) :
    cell h ≫ (edgeIso hS T' h₁' h₂' h₃').hom =
      (edgeIso hS T h₁ h₂ h₃).hom ≫ (horizontalComp hS x y z).map (cell f ×ₘ cell g) := by
  subst h₁ h₂ h₃ h₁' h₂' h₃'
  obtain rfl : objMap (mapHom _ T T') A = f := Subtype.ext hf
  obtain rfl : objMap (mapHom _ T T') A = g := Subtype.ext hg
  obtain rfl : objMap (mapHom _ T T') A = h := Subtype.ext hh
  let N := cellNatIso hS (triangles x y z) (triangles_firstEdge x y z)
    (triangles_secondEdge x y z) (triangles_longEdge x y z)
  have e (T : (chainSpace (X := X) (a := ⦋2⦌) ![x, y, z]).Object) :
      (edgeIso hS T rfl rfl rfl).hom = N.hom.app T :=
    (congrArg Iso.hom (cellNatIso_app hS (triangles x y z) (triangles_firstEdge x y z)
      (triangles_secondEdge x y z) (triangles_longEdge x y z) T)).symm
  have c {a b : X.Obj} (R : chainSpace (X := X) (a := ⦋2⦌) ![x, y, z] ⟶ Hom (X := X) a b) :
      cell (objMap (mapHom R T T') A) =
        (componentMap R ⋙ componentMap (homTo X a b)).map (arrowClass A) :=
    congrArg (componentMap (homTo X a b)).map (componentMap_map_arrowClass R A).symm
  rw [e, e, c, c, c]
  exact N.hom.naturality (arrowClass A)

/-- A strict triangle identifies its long edge with the official composite of its short edges. -/
def triangleIso (hσ : IsComposite p q r σ) :
    arrow r ≅ (horizontalComp hS x y z).obj (arrow p, arrow q) :=
  edgeIso hS (triangleObject hσ) (triangleObject_firstEdge hσ) (triangleObject_secondEdge hσ)
    (triangleObject_longEdge hσ)

/-- The identification is natural for horizontal composites of strict 2-morphisms. -/
theorem cell_comp_triangleIso {hσ : IsComposite p q r σ} {hσ' : IsComposite p' q' r' σ'}
    {f : (Hom p p').Object} {g : (Hom q q').Object} {h : (Hom r r').Object}
    (H : IsHComp hσ hσ' f g h) : cell h ≫ (triangleIso hS hσ').hom =
      (triangleIso hS hσ).hom ≫ (horizontalComp hS x y z).map (cell f ×ₘ cell g) := by
  obtain ⟨W, v₀, v₁, hf, hg, hh⟩ := H
  obtain ⟨A, rfl⟩ := Canon.MultiSimplicialSpace.exists_hom_of_vertices W v₀ v₁
  exact cell_comp_edgeIso hS A hf hg hh

variable (hX : Canon.IsInjectivelyFibrant X) (hN : IsNFoldSegalSpace X)

/-- The components of the strict 2-morphisms are the morphisms of the official category of
arrows. -/
def cellEquiv (p p' : (Hom (X := X) x y).Object) :
    SSet.π₀ ((Hom p p').obj (op (Canon.MultiSimplex.zero n))) ≃ (arrow p ⟶ arrow p') :=
  letI := homCategory hX hN x y
  have : (componentMap (homTo X x y)).IsEquivalence :=
    isEquivalence_componentMap (Bridge.isNFoldSegal_of_canon (hN.hom hX x y))
      ((Bridge.isNFoldSegal_of_canon hN).vertexFibre ![x, y]) _ (isWeakEquivalence_homTo hX x y)
  ((Cat.equivOfIso (componentCatIso (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom x y hX)
    fun l => (hN.hom hX x y).isSegal 0 l)).fullyFaithfulFunctor.comp
      (.ofFullyFaithful (componentMap (homTo X x y)))).homEquiv (X := p) (Y := p')

/-- The component of a strict 2-morphism goes to its morphism. -/
theorem cellEquiv_mk {p p' : (Hom (X := X) x y).Object} (f : (Hom p p').Object) :
    cellEquiv hX hN p p' (SSet.π₀.mk f) = cell f :=
  congrArg (componentMap (homTo X x y)).map (toComponentCat_map_mk _ _ f)

/-- **Horizontal composites.** Up to the identifications given by the two triangles, the horizontal
composite of components of 2-morphisms is their official horizontal composite. -/
theorem cellEquiv_hcompClass (hσ : IsComposite p q r σ) (hσ' : IsComposite p' q' r' σ')
    (φ : SSet.π₀ ((Hom p p').obj (op (Canon.MultiSimplex.zero n))))
    (ψ : SSet.π₀ ((Hom q q').obj (op (Canon.MultiSimplex.zero n)))) :
    cellEquiv hX hN r r' (hcompClass hX hN hσ hσ' φ ψ) =
      (triangleIso hS hσ).hom ≫
        (horizontalComp hS x y z).map (cellEquiv hX hN p p' φ ×ₘ cellEquiv hX hN q q' ψ) ≫
          (triangleIso hS hσ').inv := by
  obtain ⟨f, rfl⟩ : ∃ f : (Hom p p').Object, SSet.π₀.mk f = φ := φ.mk_surjective
  obtain ⟨g, rfl⟩ : ∃ g : (Hom q q').Object, SSet.π₀.mk g = ψ := ψ.mk_surjective
  obtain ⟨h, H⟩ := exists_isHComp hX hN.isSegalSpace_direction_zero hσ hσ' f g
  rw [hcompClass_eq hX hN H, cellEquiv_mk, cellEquiv_mk, cellEquiv_mk, ← Category.assoc,
    ← cell_comp_triangleIso hS H, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Composites

end Published3.Links.HorizontalComposite
