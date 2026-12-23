/-
Cartesian maps of simplicial spaces stay homotopy fibre products on the diagonals.
-/
import Canon.Lemmas.CobordismProgram.Bisimplicial.Vertices
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.SharpDiagonal

/-!
# Cartesian maps of simplicial spaces

A map `p : E ⟶ B` of simplicial spaces is cartesian if its naturality squares are homotopy fibre
products. Then the vertices of `E` are the homotopy fibre product of the vertices of `B` and the
diagonal of `E`: for sharp maps in each degree the diagonal of `p` is sharp, with the fibres of `p`.

## Main results

* `CobordismProgram.Bisimplicial.isHomotopyPullback_vertexToDiag`: the homotopy fibre product.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open Published2.SharpMap (IsSharp fibreProduct isPullback_fibreProduct)
open CobordismSingularities.Pullback AdditionalLemmas.PBordSegal FurtherProofs.SimplicialSpaces

namespace CobordismProgram.Bisimplicial

variable {E B : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

variable {p : E ⟶ B}

/-- The fibre products over the degeneracies. -/
def vertexPart (p : E ⟶ B) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj a := (fibreProduct (p.app a) (B.map (fromZero a)) : SSet.{u})
  map {a a'} θ := SSet.Subcomplex.lift ((fibreProduct _ _).ι ≫ E.map θ ▷ _) (by
    rintro l - ⟨⟨⟨e, t⟩, h⟩, rfl⟩
    have h' : fromZero a ≫ θ = fromZero a' :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality θ) l) e).trans ?_
    refine (congrArg ((B.map θ).app l)
      (show (p.app a).app l e = (B.map (fromZero a)).app l t from h)).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_comp _ θ) l) t).symm.trans
      (congrArg (fun g => (B.map g).app l t) h'))
  map_id a := by
    ext l ⟨⟨e, t⟩, h⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (E.map_id a) l) e
  map_comp θ θ' := by
    ext l ⟨⟨e, t⟩, h⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (E.map_comp θ θ') l) e

/-- Degree zero maps to the fibre products over the degeneracies. -/
def toVertexPart (p : E ⟶ B) : (Functor.const _).obj (E.obj (op ⦋0⦌)) ⟶ vertexPart p where
  app a := SSet.Subcomplex.lift (lift (E.map (fromZero a)) (p.app (op ⦋0⦌))) (by
    rintro l - ⟨e, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality (fromZero a)) l) e)
  naturality a a' θ := by
    ext l e
    refine Subtype.ext (Prod.ext ?_ rfl)
    have h' : fromZero a ≫ θ = fromZero a' :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact (congrArg (fun g => (E.map g).app l e) h').symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (E.map_comp _ θ) l) e)

/-- The diagonal of the fibre products over the degeneracies. -/
def diagVertexPart (p : E ⟶ B) : diag.obj (vertexPart p) ≅
    (fibreProduct (diag.map p) (vertexToDiag B) : SSet.{u}) where
  hom := { app := fun l => ↾fun z => ⟨z.1, z.2⟩ }
  inv := { app := fun l => ↾fun z => ⟨z.1, z.2⟩ }

/-- The vertices of a cartesian map that is sharp in each degree. -/
theorem isHomotopyPullback_vertexToDiag_of_isSharp (hs : ∀ a, IsSharp (p.app a))
    (hp : ∀ {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a'),
      IsHomotopyPullback (E.map θ) (p.app a) (p.app a') (B.map θ)) :
    IsHomotopyPullback (vertexToDiag E) (p.app (op ⦋0⦌)) (diag.map p) (vertexToDiag B) := by
  have hid (Z : SSet.{u}) := isWeakEquivalence_id Z
  have sq {X A Y : SSet.{u}} {q : X ⟶ Y} (hq : IsSharp q) (f : A ⟶ Y) :=
    (isHomotopyPullback_flip_iff _ _ _ _).1
      (isHomotopyPullback_of_isSharp hq (isPullback_fibreProduct q f).flip)
  have hf : IsWeakEquivalence (diag.map (toVertexPart p) ≫ (diagVertexPart p).hom) := by
    refine (isWeakEquivalence_diag_map _ fun a => ?_).comp (isWeakEquivalence_of_isIso _)
    exact (hp (fromZero a)).isWeakEquivalence_of_map (sq (hs a) (B.map (fromZero a)))
      (hid _) (hid _) (hid _) (Category.comp_id _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have sq' := sq (isSharp_diag_map hs hp) (vertexToDiag B)
  exact (isHomotopyPullback_iff_of_isWeakEquivalence hf (hid _) (hid _) (hid _)
    (Category.comp_id _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (vertexToDiag_naturality p) sq'.w).2 sq'

/-- **The vertices of a cartesian map of simplicial spaces are the homotopy fibre product of those
of the base and the diagonal.** -/
theorem isHomotopyPullback_vertexToDiag (p : E ⟶ B)
    (hp : ∀ {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a'),
      IsHomotopyPullback (E.map θ) (p.app a) (p.app a') (B.map θ)) :
    IsHomotopyPullback (vertexToDiag E) (p.app (op ⦋0⦌)) (diag.map p) (vertexToDiag B) := by
  let data := MorphismProperty.factorizationData
    (SSet.modelCategoryQuillen.J.{u}.rlp.llp.functorCategory SimplexCategoryᵒᵖ)
    (SSet.modelCategoryQuillen.J.{u}.rlp.functorCategory SimplexCategoryᵒᵖ) p
  have hi (a : SimplexCategoryᵒᵖ) : IsWeakEquivalence (data.i.app a) :=
    IsWeakEquivalence.of_anodyneExtensions (data.hi a)
  have hs (a : SimplexCategoryᵒᵖ) : IsSharp (data.p.app a) :=
    have : Fibration (data.p.app a) := (fibration_iff _).2 (data.hp a)
    isSharp_of_vertex fun _ _ _ _ _ _ _ _ _ =>
      Published2.SharpMap.isWeakEquivalence_vertex_of_fibration
  have hid (Z : SSet.{u}) := isWeakEquivalence_id Z
  have key := isHomotopyPullback_vertexToDiag_of_isSharp hs fun {a a'} θ =>
    (isHomotopyPullback_iff_of_isWeakEquivalence (hi a) (hi a') (hid _) (hid _)
      (data.i.naturality θ) (by rw [Category.comp_id, ← NatTrans.comp_app, data.fac])
      (by rw [Category.comp_id, ← NatTrans.comp_app, data.fac])
      ((Category.comp_id _).trans (Category.id_comp _).symm) (p.naturality θ)
      (data.p.naturality θ)).1 (hp θ)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (hi _)
    (isWeakEquivalence_diag_map data.i hi) (hid _) (hid _)
    (vertexToDiag_naturality data.i) (by rw [Category.comp_id, ← NatTrans.comp_app, data.fac])
    (by rw [Category.comp_id, ← diag.map_comp, data.fac])
    ((Category.comp_id _).trans (Category.id_comp _).symm) (vertexToDiag_naturality p)
    (vertexToDiag_naturality data.p)).2 key

end CobordismProgram.Bisimplicial
