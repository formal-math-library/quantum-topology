import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.Links3.Proofs.HigherCat.ChainSimplex
import Canon.Lemmas.Links3.Proofs.HigherCat.SegalTriangle
import Canon.Lemmas.Links3.Proofs.HigherCat.TriangleComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.Translation

/-!
# Adjoint pairs and the homotopy 2-category

The strict morphisms, 2-morphisms and triangles of an injectively fibrant n-fold Segal space form a
calculus of triangles. It is compared with the homotopy 2-category of the space: a strict morphism
is a 1-morphism there, the components of strict 2-morphisms are the 2-morphisms, and a triangle
identifies the composite of its short edges with its long one. Two strict morphisms are therefore an
adjoint pair exactly when they are adjoint in the homotopy 2-category.

## Main definitions and results

* `Published3.Links.HomotopyAdjunction.arr`: a strict morphism as a 1-morphism.
* `Published3.Links.HomotopyAdjunction.comparison`: the comparison.
* `Published3.Links.HomotopyAdjunction.isAdjointPair_iff`: adjoint pairs are the adjunctions of the
  homotopy 2-category.
-/

noncomputable section

open CategoryTheory CategoryTheory.Prod Bicategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace CobordismLurie CobordismLurie.LabelledSimplex
open Canon.MultiSimplicialSpace (Hom IsAdjointPair IsHComp IsNFoldSegalSpace Simplices Triangle
  chainSpace chainι face firstEdge homι identity leftTriangle longEdge mapHom objectSimplex
  rightTriangle secondEdge simplexVertex_of_part subsimplex subsimplex_subsimplex triangleObject
  triangleObject_firstEdge triangleObject_longEdge triangleObject_secondEdge)
open Published3.Links.ChainSimplex Published3.Links.SegalTriangle

namespace Published3.Links.HomotopyAdjunction

variable {n : ℕ}

section TwoMorphisms

variable {X : NUpleSimplicialSpace.{0} (n + 2)} (hS : IsNFoldSegal X)

/-- A strict morphism as a 1-morphism of the homotopy 2-category. -/
def arr {x y : X.Obj} (p : (Hom (X := X) x y).Object) :
    (⟨x⟩ : HomotopyBicategory X hS) ⟶ ⟨y⟩ :=
  HomotopyBicategory.homMk (objMap (homTo X x y) p)

/-- A chain as an object at a labelled simplex. -/
def chainObj {t : LabelledSimplex X.Obj} (σ : (chainSpace (X := X) (a := ⦋t.len⦌) t.vert).Object) :
    level (simplexDiagram hS).toFunctor t :=
  (⟨objMap (chainTo t.vert) σ⟩ : FirstHoCat _ (isSegalSpace_simplexSpace hS t.vert))

/-- The edge of a chain. -/
theorem edge_chainObj {t : LabelledSimplex X.Obj} {a b : X.Obj} (e : pair a b ⟶ t)
    (R : chainSpace (X := X) (a := ⦋t.len⦌) t.vert ⟶ Hom (X := X) a b)
    (hR : R ≫ homι a b =
      chainι (X := X) (a := ⦋t.len⦌) t.vert ≫ (Canon.MultiSimplicialSpace.slice X).map e.1.op)
    (σ : (chainSpace (X := X) (a := ⦋t.len⦌) t.vert).Object) :
    (pr (simplexDiagram hS).toFunctor e).obj (chainObj hS σ) = arr hS (σ.map R) :=
  congrArg (fun φ => (⟨objMap φ σ⟩ : FirstHoCat _ (isSegalSpace_simplexSpace hS (pair a b).vert)))
    (chainTo_comp_edge e R hR)

variable {x y z : X.Obj} {p : (Hom (X := X) x y).Object} {q : (Hom (X := X) y z).Object}
  {r : (Hom (X := X) x z).Object} {σ : Simplices X 2}

/-- A strict triangle as an object at a 2-simplex. -/
abbrev triangleObj (hσ : Canon.MultiSimplicialSpace.IsComposite p q r σ) :
    level (simplexDiagram hS).toFunctor (triple x y z) :=
  chainObj hS (t := triple x y z) (triangleObject hσ)

/-- The first edge of a chain of two morphisms. -/
theorem firstEdge_ι (x y z : X.Obj) : firstEdge x y z ≫ homι x y =
    chainι (X := X) (a := ⦋2⦌) ![x, y, z] ≫
      (Canon.MultiSimplicialSpace.slice X).map (edge₀₁ x y z).1.op :=
  congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ => chainι (X := X) (a := ⦋2⦌) ![x, y, z] ≫
    (Canon.MultiSimplicialSpace.slice X).map θ.op)
      (show SimplexCategory.δ (2 : Fin 3) = SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide) by
        decide)

/-- The second edge of a chain of two morphisms. -/
theorem secondEdge_ι (x y z : X.Obj) : secondEdge x y z ≫ homι y z =
    chainι (X := X) (a := ⦋2⦌) ![x, y, z] ≫
      (Canon.MultiSimplicialSpace.slice X).map (edge₁₂ x y z).1.op :=
  congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ => chainι (X := X) (a := ⦋2⦌) ![x, y, z] ≫
    (Canon.MultiSimplicialSpace.slice X).map θ.op)
      (show SimplexCategory.δ (0 : Fin 3) = SimplexCategory.mkOfLe (1 : Fin 3) 2 (by decide) by
        decide)

/-- The long edge of a chain of two morphisms. -/
theorem longEdge_ι (x y z : X.Obj) : longEdge x y z ≫ homι x z =
    chainι (X := X) (a := ⦋2⦌) ![x, y, z] ≫
      (Canon.MultiSimplicialSpace.slice X).map (edge₀₂ x y z).1.op :=
  congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ => chainι (X := X) (a := ⦋2⦌) ![x, y, z] ≫
    (Canon.MultiSimplicialSpace.slice X).map θ.op)
      (show SimplexCategory.δ (1 : Fin 3) = SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide) by
        decide)

/-- An edge of a strict triangle. -/
theorem edge_triangleObj {a b : X.Obj} (e : pair a b ⟶ triple x y z)
    {R : chainSpace (X := X) (a := ⦋2⦌) ![x, y, z] ⟶ Hom (X := X) a b}
    (hR : R ≫ homι a b =
      chainι (X := X) (a := ⦋2⦌) ![x, y, z] ≫ (Canon.MultiSimplicialSpace.slice X).map e.1.op)
    (hσ : Canon.MultiSimplicialSpace.IsComposite p q r σ) {s : (Hom (X := X) a b).Object}
    (hs : (triangleObject hσ).map R = s) :
    (pr (simplexDiagram hS).toFunctor e).obj (triangleObj hS hσ) = arr hS s :=
  (edge_chainObj hS (t := triple x y z) e R hR (triangleObject hσ)).trans (congrArg (arr hS) hs)

/-- The composite of the short edges of a strict triangle is its long edge. -/
def triIso (hσ : Canon.MultiSimplicialSpace.IsComposite p q r σ) :
    arr hS p ≫ arr hS q ≅ arr hS r :=
  compIso (isSegalDiagram_simplexDiagram hS) (V := triangleObj hS hσ)
    (edge_triangleObj hS _ (firstEdge_ι x y z) hσ (triangleObject_firstEdge hσ)).symm
    (edge_triangleObj hS _ (secondEdge_ι x y z) hσ (triangleObject_secondEdge hσ)).symm
    (edge_triangleObj hS _ (longEdge_ι x y z) hσ (triangleObject_longEdge hσ))

/-- The components of the strict 2-morphisms are the 2-morphisms of the homotopy 2-category. -/
def cellEquiv (hX : Canon.IsInjectivelyFibrant X) {x y : X.Obj} (p q : (Hom (X := X) x y).Object) :
    SSet.π₀ ((Hom p q).obj (op (Canon.MultiSimplex.zero n))) ≃ (arr hS p ⟶ arr hS q) :=
  Equiv.ofBijective (SSet.mapπ₀ ((homToMap (homTo X x y) p q).app (op (zeroIndex n))))
    (isWeakEquivalence_homToMap _ (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom x y hX)
      (kanComplex_homSpace_obj (kanComplex_of_isInjectivelyFibrant hX) x y)
      (isWeakEquivalence_homTo hX x y) p q _).bijective_mapπ₀

variable {p' : (Hom (X := X) x y).Object} {q' : (Hom (X := X) y z).Object}
  {r' : (Hom (X := X) x z).Object} {σ' : Simplices X 2}

/-- An edge of a cell over the chains of two morphisms. -/
theorem map_cell_chainTo {a b : X.Obj} {t : LabelledSimplex X.Obj} (e : pair a b ⟶ t)
    (R : chainSpace (X := X) (a := ⦋t.len⦌) t.vert ⟶ Hom (X := X) a b)
    (hR : R ≫ homι a b =
      chainι (X := X) (a := ⦋t.len⦌) t.vert ≫ (Canon.MultiSimplicialSpace.slice X).map e.1.op)
    {T T' : (chainSpace (X := X) (a := ⦋t.len⦌) t.vert).Object}
    (A : (Hom (X := chainSpace (X := X) (a := ⦋t.len⦌) t.vert) T T').Object)
    {s s' : (Hom (X := X) a b).Object} (hs : T.map R = s) (hs' : T'.map R = s')
    {f : (Hom s s').Object}
    (hf : Canon.MultiSimplicialSpace.Object.map (Canon.MultiSimplicialSpace.sliceMap R _) A.1 =
      f.1) :
    (pr (simplexDiagram hS).toFunctor e).map
        (show chainObj hS T ⟶ chainObj hS T' from cell (chainTo t.vert) A) =
      eqToHom ((edge_chainObj hS e R hR T).trans (congrArg (arr hS) hs)) ≫
        (show arr hS s ⟶ arr hS s' from cell (homTo X a b) f) ≫
          eqToHom ((edge_chainObj hS e R hR T').trans (congrArg (arr hS) hs')).symm := by
  subst hs hs'
  obtain rfl : objMap (mapHom R T T') A = f := Subtype.ext hf
  refine (map_cell (chainTo t.vert) (simplexMap X e) A).trans
    ((cell_congr (chainTo_comp_edge e R hR) A).trans ?_)
  exact congrArg (fun c => eqToHom _ ≫ c ≫ eqToHom _) (cell_mapHom R (homTo X a b) A).symm

/-- A strict 2-morphism as a 2-morphism of the homotopy 2-category. -/
def twoCell {x y : X.Obj} {p p' : (Hom (X := X) x y).Object} (f : (Hom p p').Object) :
    arr hS p ⟶ arr hS p' :=
  cell (homTo X x y) f

/-- Horizontal composites. -/
theorem triIso_hom_comp {hσ : Canon.MultiSimplicialSpace.IsComposite p q r σ}
    {hσ' : Canon.MultiSimplicialSpace.IsComposite p' q' r' σ'} {f : (Hom p p').Object}
    {g : (Hom q q').Object} {h : (Hom r r').Object} (H : IsHComp hσ hσ' f g h) :
    (triIso hS hσ).hom ≫ twoCell hS h =
      twoCell hS f ▷ arr hS q ≫ arr hS p' ◁ twoCell hS g ≫ (triIso hS hσ').hom := by
  obtain ⟨W, v₀, v₁, hf, hg, hh⟩ := H
  obtain ⟨A, rfl⟩ := Canon.MultiSimplicialSpace.exists_hom_of_vertices W v₀ v₁
  have k : (triIso hS hσ).hom ≫ twoCell hS h =
      ((isSegalDiagram_simplexDiagram hS).compFunctor x y z).map (twoCell hS f ×ₘ twoCell hS g) ≫
        (triIso hS hσ').hom :=
    compIso_hom_comp (isSegalDiagram_simplexDiagram hS)
      (show triangleObj hS hσ ⟶ triangleObj hS hσ' from cell (chainTo ![x, y, z]) A)
      (map_cell_chainTo hS (t := triple x y z) _ _ (firstEdge_ι x y z) A
        (triangleObject_firstEdge hσ) (triangleObject_firstEdge hσ') hf)
      (map_cell_chainTo hS (t := triple x y z) _ _ (secondEdge_ι x y z) A
        (triangleObject_secondEdge hσ) (triangleObject_secondEdge hσ') hg)
      (map_cell_chainTo hS (t := triple x y z) _ _ (longEdge_ι x y z) A
        (triangleObject_longEdge hσ) (triangleObject_longEdge hσ') hh)
  have w : ((isSegalDiagram_simplexDiagram hS).compFunctor x y z).map
      (twoCell hS f ×ₘ twoCell hS g) = twoCell hS f ▷ arr hS q ≫ arr hS p' ◁ twoCell hS g := by
    refine Eq.trans ?_ (Functor.map_comp _ _ _)
    exact congrArg _ (CategoryTheory.Prod.hom_ext (Category.comp_id _).symm
      (Category.id_comp _).symm)
  rw [k, w, Category.assoc]

/-- The restriction of a chain. -/
theorem pr_chainObj {s t : LabelledSimplex X.Obj} (f : s ⟶ t)
    (σ : (chainSpace (X := X) (a := ⦋t.len⦌) t.vert).Object) :
    (pr (simplexDiagram hS).toFunctor f).obj (chainObj hS σ) = chainObj hS (σ.map (chainMap f)) :=
  congrArg (fun φ => (⟨objMap φ σ⟩ : FirstHoCat _ (isSegalSpace_simplexSpace hS s.vert)))
    (chainTo_comp_simplexMap f)

/-- The identity morphism gives the identity. -/
theorem arr_identity (x : X.Obj) :
    𝟙 (⟨x⟩ : HomotopyBicategory X hS) = arr hS (identity x) :=
  congrArg HomotopyBicategory.homMk
    ((HomotopyBicategory.arrow_id (hX := hS) ⟨x⟩).trans (objMap_homTo_identity x).symm)

/-- The base point as a vertex of an object with a degenerate edge. -/
theorem basePoint_eq_vertex {a : X.Obj} {t : LabelledSimplex X.Obj} (v : point a ⟶ pair a a)
    (e : pair a a ⟶ t) {w : point a ⟶ t} (h : v ≫ e = w)
    {V : level (simplexDiagram hS).toFunctor t} (hV : (pr (simplexDiagram hS).toFunctor e).obj V =
      arr hS (identity a)) :
    HomotopyBicategory.basePoint hS a = (pr (simplexDiagram hS).toFunctor w).obj V := by
  have k := Functor.congr_obj (IsSegalDiagram.pr_comp (P := (simplexDiagram hS).toFunctor) v
    (degen a) (c := 𝟙 _) (ext_pos fun _ => Subsingleton.elim (α := Fin 1) _ _))
    (HomotopyBicategory.basePoint hS a)
  have k' := Functor.congr_obj (congrArg Cat.Hom.toFunctor ((simplexDiagram hS).toFunctor.map_id
    (op (point a)))) (HomotopyBicategory.basePoint hS a)
  refine (k'.symm.trans k).trans (Eq.trans ?_
    (Functor.congr_obj (IsSegalDiagram.pr_comp _ _ h) V).symm)
  exact congrArg (pr (simplexDiagram hS).toFunctor v).obj ((arr_identity hS a).trans hV.symm)

/-- The degenerate triangle on the left of a morphism gives the left unitor. -/
theorem triIso_leftTriangle (q : (Hom (X := X) x y).Object) :
    (eqToIso (arr_identity hS x)).hom ▷ arr hS q ≫
      (triIso hS (leftTriangle q).2).hom = (λ_ (arr hS q)).hom := by
  have hσ := (leftTriangle q).2
  refine (map_eqToHom_comp_compIso (isSegalDiagram_simplexDiagram hS) (arr_identity hS x) rfl
    _ _ _).trans (compIso_hom_eq_leftIso (isSegalDiagram_simplexDiagram hS)
      (HomotopyBicategory.basePoint hS) ?_ ?_ _ _ _)
  · exact basePoint_eq_vertex hS ((pair x x).vertex 0) (edge₀₁ x x y) (ext_pos fun _ => rfl)
      (edge_triangleObj hS _ (firstEdge_ι x x y) hσ (triangleObject_firstEdge hσ))
  · refine (pr_chainObj hS _ _).trans (congrArg (chainObj hS) (Subtype.ext ?_))
    exact (subsimplex_subsimplex (SimplexCategory.σ (0 : Fin 2))
      (SimplexCategory.mkOfLeComp (0 : Fin 3) 0 2 (by decide) (by decide)) q.1).trans
        (congrArg (subsimplex · q.1) (by decide))

/-- The degenerate triangle on the right of a morphism gives the right unitor. -/
theorem triIso_rightTriangle (p : (Hom (X := X) x y).Object) :
    arr hS p ◁ (eqToIso (arr_identity hS y)).hom ≫
      (triIso hS (rightTriangle p).2).hom = (ρ_ (arr hS p)).hom := by
  have hσ := (rightTriangle p).2
  refine (map_eqToHom_comp_compIso (isSegalDiagram_simplexDiagram hS) rfl (arr_identity hS y)
    _ _ _).trans (compIso_hom_eq_rightIso (isSegalDiagram_simplexDiagram hS)
      (HomotopyBicategory.basePoint hS) ?_ ?_ _ _ _)
  · exact basePoint_eq_vertex hS ((pair y y).vertex 1) (edge₁₂ x y y) (ext_pos fun _ => rfl)
      (edge_triangleObj hS _ (secondEdge_ι x y y) hσ (triangleObject_secondEdge hσ))
  · refine (pr_chainObj hS _ _).trans (congrArg (chainObj hS) (Subtype.ext ?_))
    exact (subsimplex_subsimplex (SimplexCategory.σ (1 : Fin 2))
      (SimplexCategory.mkOfLeComp (0 : Fin 3) 2 2 (by decide) (by decide)) p.1).trans
        (congrArg (subsimplex · p.1) (by decide))

/-- The four faces of a 3-simplex. -/
theorem triIso_tetrahedron {x y z w : X.Obj} {p : (Hom (X := X) x y).Object}
    {q : (Hom (X := X) y z).Object} {s : (Hom (X := X) z w).Object}
    {pq : (Hom (X := X) x z).Object} {qs : (Hom (X := X) y w).Object}
    {r : (Hom (X := X) x w).Object} {t₀ : Triangle q s qs} {t₁ : Triangle pq s r}
    {t₂ : Triangle p qs r} {t₃ : Triangle p q pq} {T : Simplices X 3}
    (h₀ : face 0 T = t₀.1) (h₁ : face 1 T = t₁.1) (h₂ : face 2 T = t₂.1) (h₃ : face 3 T = t₃.1) :
    (triIso hS t₃.2).hom ▷ arr hS s ≫ (triIso hS t₁.2).hom =
      (α_ _ _ _).hom ≫ arr hS p ◁ (triIso hS t₀.2).hom ≫ (triIso hS t₂.2).hom := by
  have hT (i : Fin 4) : Canon.MultiSimplicialSpace.simplexVertex i T =
      objectSimplex (![x, y, z, w] i) (Canon.MultiSimplex.zero (n + 1)) := by
    fin_cases i
    · exact simplexVertex_of_part h₃ 0 (t₃.2.simplexVertex_eq 0)
    · exact simplexVertex_of_part h₃ 1 (t₃.2.simplexVertex_eq 1)
    · exact simplexVertex_of_part h₃ 2 (t₃.2.simplexVertex_eq 2)
    · exact simplexVertex_of_part h₀ 2 (t₀.2.simplexVertex_eq 2)
  let W : level (simplexDiagram hS).toFunctor (quadruple x y z w) :=
    chainObj hS (t := quadruple x y z w)
      ⟨T, Canon.MultiSimplicialSpace.mem_chainSubcomplex_of_simplexVertex hT⟩
  refine compIso_assoc (isSegalDiagram_simplexDiagram hS) (W := W) ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _
    _ _ _
  · exact (pr_chainObj hS _ _).trans (congrArg (chainObj hS) (Subtype.ext
      ((congrArg (subsimplex · T) (show SimplexCategory.mkOfLeComp
        (1 : Fin 4) 2 3 (by decide) (by decide) = SimplexCategory.δ 0 by decide)).trans h₀)))
  · exact (pr_chainObj hS _ _).trans (congrArg (chainObj hS) (Subtype.ext
      ((congrArg (subsimplex · T) (show SimplexCategory.mkOfLeComp
        (0 : Fin 4) 2 3 (by decide) (by decide) = SimplexCategory.δ 1 by decide)).trans h₁)))
  · exact (pr_chainObj hS _ _).trans (congrArg (chainObj hS) (Subtype.ext
      ((congrArg (subsimplex · T) (show SimplexCategory.mkOfLeComp
        (0 : Fin 4) 1 3 (by decide) (by decide) = SimplexCategory.δ 2 by decide)).trans h₂)))
  · exact (pr_chainObj hS _ _).trans (congrArg (chainObj hS) (Subtype.ext
      ((congrArg (subsimplex · T) (show SimplexCategory.mkOfLeComp
        (0 : Fin 4) 1 2 (by decide) (by decide) = SimplexCategory.δ 3 by decide)).trans h₃)))

/-- The 2-morphism of a component. -/
theorem cellEquiv_mk (hX : Canon.IsInjectivelyFibrant X) {x y : X.Obj}
    {p q : (Hom (X := X) x y).Object} (f : (Hom p q).Object) :
    cellEquiv hS hX p q (SSet.π₀.mk f) = twoCell hS f :=
  SSet.mapπ₀_mk _ _

end TwoMorphisms

section Comparison

variable {X : NUpleSimplicialSpace.{0} (n + 2)} (hS : IsNFoldSegal X)
  (hX : Canon.IsInjectivelyFibrant X) (hN : IsNFoldSegalSpace X)

/-- Composites of components. -/
theorem cellEquiv_comp {x y : X.Obj} {p q r : (Hom (X := X) x y).Object}
    (φ : SSet.π₀ ((Hom p q).obj (op (Canon.MultiSimplex.zero n))))
    (ψ : SSet.π₀ ((Hom q r).obj (op (Canon.MultiSimplex.zero n)))) :
    cellEquiv hS hX p r (Canon.MultiSimplicialSpace.componentComp
      (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom x y hX)
        (fun l => (hN.hom hX x y).isSegal 0 l) φ ψ) =
      cellEquiv hS hX p q φ ≫ cellEquiv hS hX q r ψ := by
  obtain ⟨f, rfl⟩ : ∃ f : (Hom p q).Object, SSet.π₀.mk f = φ := φ.mk_surjective
  obtain ⟨g, rfl⟩ : ∃ g : (Hom q r).Object, SSet.π₀.mk g = ψ := ψ.mk_surjective
  obtain ⟨h, σ, hσ⟩ := Canon.MultiSimplicialSpace.exists_isComposite_of_isSegalSpace
    (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom x y hX)
    (fun l => (hN.hom hX x y).isSegal 0 l) f g
  rw [Canon.MultiSimplicialSpace.componentComp_eq _ _ hσ, cellEquiv_mk, cellEquiv_mk, cellEquiv_mk]
  exact (cell_comp (homTo X x y) hσ).symm

/-- Horizontal composites of components. -/
theorem triIso_hom_comp_cellEquiv {x y z : X.Obj} {p p' : (Hom (X := X) x y).Object}
    {q q' : (Hom (X := X) y z).Object} {r r' : (Hom (X := X) x z).Object} {σ σ' : Simplices X 2}
    (hσ : Canon.MultiSimplicialSpace.IsComposite p q r σ)
    (hσ' : Canon.MultiSimplicialSpace.IsComposite p' q' r' σ')
    (φ : SSet.π₀ ((Hom p p').obj (op (Canon.MultiSimplex.zero n))))
    (ψ : SSet.π₀ ((Hom q q').obj (op (Canon.MultiSimplex.zero n)))) :
    (triIso hS hσ).hom ≫ cellEquiv hS hX r r'
        (Canon.MultiSimplicialSpace.hcompClass hX hN hσ hσ' φ ψ) =
      cellEquiv hS hX p p' φ ▷ arr hS q ≫ arr hS p' ◁ cellEquiv hS hX q q' ψ ≫
        (triIso hS hσ').hom := by
  obtain ⟨f, rfl⟩ : ∃ f : (Hom p p').Object, SSet.π₀.mk f = φ := φ.mk_surjective
  obtain ⟨g, rfl⟩ : ∃ g : (Hom q q').Object, SSet.π₀.mk g = ψ := ψ.mk_surjective
  obtain ⟨h, H⟩ := Canon.MultiSimplicialSpace.exists_isHComp hX hN.isSegalSpace_direction_zero
    hσ hσ' f g
  rw [Canon.MultiSimplicialSpace.hcompClass_eq hX hN H, cellEquiv_mk, cellEquiv_mk, cellEquiv_mk]
  exact triIso_hom_comp hS H

/-- The calculus of triangles of an injectively fibrant n-fold Segal space and its homotopy
2-category. -/
def comparison :
    TriangleComparison (Canon.MultiSimplicialSpace.triangleCalculus hX hN)
      (HomotopyBicategory X hS) where
  obj x := ⟨x⟩
  arr p := arr hS p
  hom {x y p q} := cellEquiv hS hX p q
  hom_id {x y} p := (cellEquiv_mk hS hX _).trans (cell_identity (homTo X x y) p)
  hom_comp φ ψ := cellEquiv_comp hS hX hN φ ψ
  tri t := triIso hS t.2
  tri_hcomp t t' φ ψ := triIso_hom_comp_cellEquiv hS hX hN t.2 t'.2 φ ψ
  unit x := eqToIso (arr_identity hS x)
  tri_left q := triIso_leftTriangle hS q
  tri_right p := triIso_rightTriangle hS p
  tri_tetra := by
    rintro x y z w p q s pq qs r t₀ t₁ t₂ t₃ ⟨T, h₀, h₁, h₂, h₃⟩
    exact triIso_tetrahedron hS h₀ h₁ h₂ h₃

include hX hN in
/-- **Adjoint pairs.** Two strict morphisms of an injectively fibrant n-fold Segal space are an
adjoint pair exactly when they are adjoint in the homotopy 2-category. -/
theorem isAdjointPair_iff {x y : X.Obj} (f : (Hom (X := X) x y).Object)
    (g : (Hom (X := X) y x).Object) :
    IsAdjointPair f g ↔ Nonempty
      (Bicategory.Adjunction (B := HomotopyBicategory X hS) (arr hS f) (arr hS g)) := by
  let F := comparison hS hX hN
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨b, a, β, α, u, v, h₁, h₂⟩ :=
      Canon.MultiSimplicialSpace.exists_isZigzag_of_isAdjointPair hX hN h
    exact (F.nonempty_adjunction_iff β α).2 ⟨u, v, h₁, h₂⟩
  · obtain ⟨b, β, hβ⟩ := Canon.MultiSimplicialSpace.exists_isComposite_of_isSegalSpace hX
      hN.isSegalSpace_direction_zero f g
    obtain ⟨a, α, hα⟩ := Canon.MultiSimplicialSpace.exists_isComposite_of_isSegalSpace hX
      hN.isSegalSpace_direction_zero g f
    obtain ⟨u, v, h₁, h₂⟩ := (F.nonempty_adjunction_iff ⟨β, hβ⟩ ⟨α, hα⟩).1 h
    exact Canon.MultiSimplicialSpace.isAdjointPair_of_isZigzag hX hN h₁ h₂

end Comparison

end Published3.Links.HomotopyAdjunction
