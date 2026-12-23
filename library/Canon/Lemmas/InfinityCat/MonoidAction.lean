import Canon.Lemmas.InfinityCat.LocalizationExistence
import Mathlib.CategoryTheory.Center.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# An action of the nerve of a monoid is central on the homotopy category

A map `C × B M ⟶ C` that is the identity on the base point of the nerve of a monoid `M` gives
every object of the quasicategory `C` endomorphisms indexed by `M`.  They are natural in the
homotopy category and multiply as in `M`.

## Main definitions

* `InfinityCat.MonoidAction.actEdge`: the endomorphism of an object given by an element;
* `InfinityCat.MonoidAction.toCatCenter`: the morphism from `M` to the centre of the homotopy
  category.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.MonoidAction

variable {C : SSet.{u}} {M : Type u} [Monoid M]

variable (M) in
/-- The vertex of the nerve of a monoid. -/
def basePoint : (nerve (SingleObj M)) _⦋0⦌ := nerveEquiv.symm (SingleObj.star M)

/-- The edge of the nerve given by an element of the monoid. -/
def elementEdge (m : M) :
    Edge (X := nerve (SingleObj M)) (basePoint M) (basePoint M) :=
  nerve.edgeMk (C := SingleObj M) (x := SingleObj.star M) (y := SingleObj.star M) m

/-- A map that is the identity on the base point, on simplices. -/
theorem app_basePoint {W : C ⊗ nerve (SingleObj M) ⟶ C}
    (hW : CartesianMonoidalCategory.lift (𝟙 C) (SSet.const (basePoint M)) ≫ W = 𝟙 C) {n : SimplexCategoryᵒᵖ} (z : C.obj n) :
    W.app n (z, (nerve (SingleObj M)).map (n.unop.const _ 0).op (basePoint M)) = z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app hW n) z

/-- A map that is the identity on the base point, on vertices. -/
theorem app_vertex_basePoint {W : C ⊗ nerve (SingleObj M) ⟶ C}
    (hW : CartesianMonoidalCategory.lift (𝟙 C) (SSet.const (basePoint M)) ≫ W = 𝟙 C)
    (z : C _⦋0⦌) : W.app (op ⦋0⦌) (z, basePoint M) = z := by
  conv_rhs => rw [← app_basePoint hW z]
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
    Functor.map_id_apply]

variable (W : C ⊗ nerve (SingleObj M) ⟶ C)
  (hW : CartesianMonoidalCategory.lift (𝟙 C) (SSet.const (basePoint M)) ≫ W = 𝟙 C)

/-- The image of a pair of edges. -/
def pushEdge {x y : C _⦋0⦌} (p : Edge x y)
    (q : Edge (X := nerve (SingleObj M)) (basePoint M) (basePoint M)) : Edge x y :=
  Edge.mk (W.app (op ⦋1⦌) (p.edge, q.edge))
    (((LocalizationExistence.pairEdge p q).map W).src_eq.trans (app_vertex_basePoint hW x))
    (((LocalizationExistence.pairEdge p q).map W).tgt_eq.trans (app_vertex_basePoint hW y))

theorem pushEdge_edge {x y : C _⦋0⦌} (p : Edge x y)
    (q : Edge (X := nerve (SingleObj M)) (basePoint M) (basePoint M)) :
    (pushEdge W hW p q).edge = W.app (op ⦋1⦌) (p.edge, q.edge) :=
  rfl

/-- An edge paired with the base point is itself. -/
theorem pushEdge_id {x y : C _⦋0⦌} (p : Edge x y) :
    pushEdge W hW p (Edge.id (basePoint M)) = p := by
  refine Edge.ext ?_
  change W.app (op ⦋1⦌) (p.edge, (nerve (SingleObj M)).σ 0 (basePoint M)) = p.edge
  conv_rhs => rw [← app_basePoint hW p.edge]
  exact congrArg (fun f => W.app (op ⦋1⦌) (p.edge, (nerve (SingleObj M)).map f (basePoint M)))
    (congrArg Quiver.Hom.op (Subsingleton.elim _ _))

/-- The image of a pair of triangles. -/
def pushTriangle {x y z : C _⦋0⦌} {p : Edge x y} {p' : Edge y z} {p'' : Edge x z}
    {q q' q'' : Edge (X := nerve (SingleObj M)) (basePoint M) (basePoint M)}
    (c : Edge.CompStruct p p' p'') (d : Edge.CompStruct q q' q'') :
    Edge.CompStruct (pushEdge W hW p q) (pushEdge W hW p' q') (pushEdge W hW p'' q'') :=
  Edge.CompStruct.mk (W.app (op ⦋2⦌) (c.simplex, d.simplex))
    ((LocalizationExistence.pairCompStruct c d).map W).d₂
    ((LocalizationExistence.pairCompStruct c d).map W).d₀
    ((LocalizationExistence.pairCompStruct c d).map W).d₁

/-- The endomorphism of an object given by an element of the monoid. -/
def actEdge (m : M) (x : C _⦋0⦌) : Edge x x :=
  pushEdge W hW (Edge.id x) (elementEdge m)

open Truncated.HomotopyCategory in
theorem homMk_actEdge_naturality (m : M) {x y : C _⦋0⦌} (p : Edge x y) :
    homMk p.toTruncated ≫ homMk (actEdge W hW m y).toTruncated =
      homMk (actEdge W hW m x).toTruncated ≫ homMk p.toTruncated := by
  have h₁ := homMk_comp_homMk (pushTriangle W hW (Edge.CompStruct.compId p)
    (Edge.CompStruct.idComp (elementEdge m))).toTruncated
  have h₂ := homMk_comp_homMk (pushTriangle W hW (Edge.CompStruct.idComp p)
    (Edge.CompStruct.compId (elementEdge m))).toTruncated
  rw [pushEdge_id] at h₁ h₂
  exact h₁.trans h₂.symm

/-- The endomorphism given by an element, on the homotopy category. -/
def actCenter (m : M) : CatCenter ((truncation 2).obj C).HomotopyCategory :=
  Truncated.HomotopyCategory.mkNatTrans
    (fun x => Truncated.HomotopyCategory.homMk (actEdge W hW m x).toTruncated)
    (fun x y e => by
      obtain ⟨p, rfl⟩ : ∃ p : Edge (X := C) x y, p.toTruncated = e :=
        ⟨Edge.mk e.edge e.src_eq e.tgt_eq, rfl⟩
      exact homMk_actEdge_naturality W hW m p)

theorem actCenter_app (m : M) (x : C _⦋0⦌) :
    (actCenter W hW m).app (Truncated.HomotopyCategory.mk x) =
      Truncated.HomotopyCategory.homMk (actEdge W hW m x).toTruncated :=
  rfl

/-- The action of the monoid on the homotopy category, through its centre. -/
def toCatCenter : M →* CatCenter ((truncation 2).obj C).HomotopyCategory where
  toFun := actCenter W hW
  map_one' := CatCenter.ext _ _ fun a => by
    obtain ⟨(x : C _⦋0⦌), rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    rw [actCenter_app]
    have h : actEdge W hW (1 : M) x = Edge.id x :=
      (congrArg (pushEdge W hW (Edge.id x)) (nerve.edgeMk_id _)).trans (pushEdge_id W hW _)
    rw [h]
    exact Truncated.HomotopyCategory.homMk_id _
  map_mul' m n := CatCenter.ext _ _ fun a => by
    obtain ⟨(x : C _⦋0⦌), rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    rw [CatCenter.mul_app', actCenter_app, actCenter_app, actCenter_app]
    obtain ⟨d⟩ : Nonempty (Edge.CompStruct (elementEdge n) (elementEdge m)
        (elementEdge (m * n))) :=
      (nerve.nonempty_compStruct_iff (C := SingleObj M) n m (m * n)).2 rfl
    exact (Truncated.HomotopyCategory.homMk_comp_homMk
      (pushTriangle W hW (Edge.CompStruct.idCompId x) d).toTruncated).symm

theorem toCatCenter_app (m : M) (x : C _⦋0⦌) :
    (toCatCenter W hW m).app (Truncated.HomotopyCategory.mk x) =
      Truncated.HomotopyCategory.homMk (actEdge W hW m x).toTruncated :=
  rfl

end InfinityCat.MonoidAction

end
