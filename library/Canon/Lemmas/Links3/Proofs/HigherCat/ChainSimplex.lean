import Canon.Bridge.Proofs.HigherCat.Cells.Triangle
import Canon.CobordismLurie.HomotopyBicategory.Diagram
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ChainSpace

/-!
# Chains of strict morphisms as simplices over given objects

The simplices of a multi-simplicial space whose vertices are given objects, its chains, map by
constant paths to the space of simplices over these objects, which is a homotopy fibre. The map
commutes with the restriction along maps of labelled simplices. A strict morphism and a map of
spaces give a morphism of the homotopy category of the target.

## Main definitions and results

* `Published3.Links.ChainSimplex.chainTo`: the chains as simplices over their vertices.
* `Published3.Links.ChainSimplex.chainTo_comp_simplexMap`, `chainTo_comp_edge`: restrictions.
* `Published3.Links.ChainSimplex.cell`: the morphism of a strict morphism.
-/

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLurie CobordismLurie.LabelledSimplex
open Canon.MultiSimplicialSpace (Hom chainSpace chainι homι mapHom)

namespace Published3.Links.ChainSimplex

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}

/-- The vertices of a chain are the given objects. -/
theorem chainι_vertex {a : ℕ} (v : Fin (a + 1) → X.Obj) (i : Fin (a + 1)) :
    (chainι (X := X) (a := ⦋a⦌) v ≫ (sliceIso X).hom.app (op ⦋a⦌)) ≫
      X.curry.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op = toTerminal _ ≫ X.objPoint (v i) := by
  refine NatTrans.ext (funext fun k => ?_)
  have h := congrArg (chainι (X := X) (a := ⦋a⦌) v ≫ ·)
    ((sliceIso X).hom.naturality (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op)
  refine (congrArg (fun φ => NatTrans.app φ k) ((Category.assoc _ _ _).trans h.symm)).trans ?_
  refine Eq.trans ?_ (congrArg ((toTerminal _).app k ≫ ·)
    (const_objectSimplex_comp_sliceIso (v i) k.unop))
  refine SSet.hom_ext fun m => ?_
  ext σ
  exact congrArg ((((sliceIso X).hom.app (op ⦋0⦌)).app k).app m)
    ((Canon.MultiSimplicialSpace.mem_chainSubcomplex_iff _ _ _).1 σ.2 i)

open MonoidalCategory CartesianMonoidalCategory in
/-- The components of a composite with a map to a power. -/
theorem comp_tupleLift_pr {C : Type*} [Category C] [CartesianMonoidalCategory C] {S T M : C}
    {a : ℕ} (g : S ⟶ T) (f : Fin (a + 1) → (T ⟶ M)) (i : Fin (a + 1)) :
    (g ≫ tupleLift f) ≫ tuplePr M i = g ≫ f i := by
  rw [Category.assoc, tupleLift_pr]

/-- The chains through given objects as simplices over these objects, with constant paths. -/
def chainTo {a : ℕ} (v : Fin (a + 1) → X.Obj) :
    chainSpace (X := X) (a := ⦋a⦌) v ⟶ simplexSpace X v :=
  hoPullbackFunctor.lift (a := chainι (X := X) (a := ⦋a⦌) v ≫ (sliceIso X).hom.app (op ⦋a⦌))
    (b := toTerminal _) (tuple_hom_ext fun i => (comp_tupleLift_pr _ _ i).trans
      ((chainι_vertex v i).trans
        (comp_tupleLift_pr (toTerminal _) (fun i => X.objPoint (v i)) i).symm))

/-- The restriction of chains along a map of labelled simplices. -/
def chainMap {s t : LabelledSimplex X.Obj} (f : s ⟶ t) :
    chainSpace (X := X) (a := ⦋t.len⦌) t.vert ⟶ chainSpace (X := X) (a := ⦋s.len⦌) s.vert where
  app k := SSet.Subcomplex.lift ((chainι (X := X) (a := ⦋t.len⦌) t.vert).app k ≫
    ((Canon.MultiSimplicialSpace.slice X).map f.1.op).app k) (by
      rintro l _ ⟨⟨σ, hσ⟩, rfl⟩ i
      rw [← f.2 i]
      have h := hσ (f.1.toOrderHom i)
      rwa [← SimplexCategory.const_comp, op_comp, Functor.map_comp] at h)
  naturality k k' g := by
    ext m σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (((Canon.MultiSimplicialSpace.slice X).map f.1.op).naturality g) m) σ.1

/-- The restriction of chains and of simplices agree. -/
theorem chainTo_comp_simplexMap {s t : LabelledSimplex X.Obj} (f : s ⟶ t) :
    chainTo t.vert ≫ simplexMap X f = chainMap f ≫ chainTo s.vert := by
  unfold chainTo simplexMap
  refine hoPullbackFunctor.lift_comp_map _ _ _ _ _ _ _ _ ?_ (hom_const_point_ext _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (chainι (X := X) (a := ⦋t.len⦌) t.vert ≫ ·)
    ((sliceIso X).hom.naturality f.1.op).symm).trans ?_)
  rfl

/-- The edge of a chain, as a morphism between two objects, and the edge of the simplex agree. -/
theorem chainTo_comp_edge {t : LabelledSimplex X.Obj} {a b : X.Obj} (e : pair a b ⟶ t)
    (R : chainSpace (X := X) (a := ⦋t.len⦌) t.vert ⟶ Hom (X := X) a b)
    (hR : R ≫ homι a b =
      chainι (X := X) (a := ⦋t.len⦌) t.vert ≫ (Canon.MultiSimplicialSpace.slice X).map e.1.op) :
    chainTo t.vert ≫ simplexMap X e = R ≫ homTo X a b := by
  unfold chainTo simplexMap homTo
  refine hoPullbackFunctor.lift_comp_map _ _ _ _ _ _ _ _ ?_ (hom_const_point_ext _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (chainι (X := X) (a := ⦋t.len⦌) t.vert ≫ ·)
    ((sliceIso X).hom.naturality e.1.op).symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (sliceIso X).hom.app (op ⦋1⦌)) hR.symm).trans (Category.assoc _ _ _))

section Cells

variable {W Y Z : NUpleSimplicialSpace.{0} (n + 1)}

/-- The morphism of the homotopy category given by a strict morphism and a map of spaces. -/
def cell {h : IsSegalSpace Y.zeroSlice} (φ : W ⟶ Y) {s s' : W.Obj}
    (u : (Hom (X := W) s s').Object) : (⟨objMap φ s⟩ : FirstHoCat Y h) ⟶ ⟨objMap φ s'⟩ :=
  SSet.π₀.mk (objMap (homToMap φ s s') u)

/-- Equal maps give the same morphisms. -/
theorem cell_congr {h : IsSegalSpace Y.zeroSlice} {φ ψ : W ⟶ Y} (e : φ = ψ) {s s' : W.Obj}
    (u : (Hom (X := W) s s').Object) : cell (h := h) φ u =
      eqToHom (by rw [e]) ≫ cell ψ u ≫ eqToHom (by rw [e]) := by
  subst e
  simp

/-- The functor of a map sends morphisms to morphisms of the composite. -/
theorem map_cell {h : IsSegalSpace Y.zeroSlice} {h' : IsSegalSpace Z.zeroSlice} (φ : W ⟶ Y)
    (ψ : Y ⟶ Z) {s s' : W.Obj} (u : (Hom (X := W) s s').Object) :
    (FirstHoCat.map (h := h) (h' := h') ψ).map (cell φ u) = cell (φ ≫ ψ) u := by
  refine (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)
  exact congrArg (fun t => objMap t (objMap (homTo W s s') u)) (homSpaceMap_comp φ ψ s s').symm

/-- A strict morphism that is the image of another one. -/
theorem cell_mapHom {h : IsSegalSpace Z.zeroSlice} (φ : W ⟶ Y) (ψ : Y ⟶ Z) {s s' : W.Obj}
    (u : (Hom (X := W) s s').Object) :
    cell (h := h) ψ (objMap (mapHom φ s s') u) = cell (φ ≫ ψ) u :=
  congrArg SSet.π₀.mk ((congrArg (fun t => objMap (homSpaceMap ψ _ _) (objMap t u))
    (mapHom_comp_homTo φ s s')).trans
      (congrArg (fun t => objMap t (objMap (homTo W s s') u)) (homSpaceMap_comp φ ψ s s').symm))

/-- The identity morphism gives the identity. -/
theorem cell_identity {h : IsSegalSpace Y.zeroSlice} (φ : W ⟶ Y) (s : W.Obj) :
    cell (h := h) φ (Canon.MultiSimplicialSpace.identity s) =
      𝟙 (⟨objMap φ s⟩ : FirstHoCat Y h) :=
  (congrArg SSet.π₀.mk (objMap_homToMap_identity φ s)).trans
    (FirstHoCat.id_eq (h := h) ⟨objMap φ s⟩).symm

/-- A strict composite gives the composite. -/
theorem cell_comp {h : IsSegalSpace Y.zeroSlice} (φ : W ⟶ Y) {a b c : W.Obj}
    {u : (Hom (X := W) a b).Object} {v : (Hom (X := W) b c).Object} {w : (Hom (X := W) a c).Object}
    {σ : Canon.MultiSimplicialSpace.Simplices W 2}
    (hσ : Canon.MultiSimplicialSpace.IsComposite u v w σ) :
    cell (h := h) φ u ≫ cell φ v = cell φ w := by
  let t : (Y.compSpace (objMap φ a) (objMap φ b) (objMap φ c)).Obj :=
    objMap (compSpaceMap φ a b c) (objMap (triTo a b c) (triObj σ hσ))
  have h₁ : objMap (Y.compFirst _ _ _) t = objMap (homToMap φ a b) u :=
    (congrArg (fun ψ => objMap ψ (objMap (triTo a b c) (triObj σ hσ)))
      (compSpaceMap_comp_compFirst φ a b c)).trans ((congrArg (fun ψ => objMap (homSpaceMap φ a b)
        (objMap ψ (triObj σ hσ))) (triTo_comp_compFirst a b c)).trans
          (congrArg (objMap (homToMap φ a b)) (objMap_triFace₂_triObj σ hσ)))
  have h₂ : objMap (Y.compSecond _ _ _) t = objMap (homToMap φ b c) v :=
    (congrArg (fun ψ => objMap ψ (objMap (triTo a b c) (triObj σ hσ)))
      (compSpaceMap_comp_compSecond φ a b c)).trans ((congrArg (fun ψ => objMap (homSpaceMap φ b c)
        (objMap ψ (triObj σ hσ))) (triTo_comp_compSecond a b c)).trans
          (congrArg (objMap (homToMap φ b c)) (objMap_triFace₀_triObj σ hσ)))
  have h₃ : objMap (Y.compComposite _ _ _) t = objMap (homToMap φ a c) w :=
    (congrArg (fun ψ => objMap ψ (objMap (triTo a b c) (triObj σ hσ)))
      (compSpaceMap_comp_compComposite φ a b c)).trans ((congrArg (fun ψ =>
        objMap (homSpaceMap φ a c) (objMap ψ (triObj σ hσ))) (triTo_comp_compComposite a b c)).trans
          (congrArg (objMap (homToMap φ a c)) (objMap_triFace₁_triObj σ hσ)))
  exact FirstHoCat.comp_eq (h := h) (a := ⟨objMap φ a⟩) (b := ⟨objMap φ b⟩) (c := ⟨objMap φ c⟩)
    ⟨t, congrArg SSet.π₀.mk h₁, congrArg SSet.π₀.mk h₂, congrArg SSet.π₀.mk h₃⟩

end Cells

end Published3.Links.ChainSimplex
