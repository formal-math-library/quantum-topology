import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.AlgebraicTopology.Quasicategory.Operad.Pairing
import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.TwistedArrow.LeftFibration
import Canon.Lemmas.InfinityCat.TwistedArrow.Symmetry

/-!
# Families of arrows on intervals

A vertex of the twisted arrows of `X` is an edge from the image in `X` of its left end to the
image of its right end.  For `f : Y ⟶ X`, `g : A ⊗ Yᵒᵖ ⟶ X` and `V : Y ⟶ A` a family of arrows
from `f` to `g` along `V` is a map from the twisted arrows of `Y` to those of `X` that sends an
arrow `y ⟶ y'` to an arrow `f y ⟶ g (V y', y)`.

See more: Lurie, *Higher algebra*, Section 5.2.1.

## Main definitions and results

* `SSet.TwistedArrow.edge`: the edge of a vertex.
* `SSet.TwistedArrow.exists_transport`: transport of a family along a transformation of its ends.
* `InfinityCat.sliceAt`, `InfinityCat.IsArrowFamily`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SSet.edgewiseSubdivision (toOp toSelf)

namespace SSet.TwistedArrow

variable {X Y W : SSet.{u}}

/-- The twisted diagonal of a quasicategory is a left fibration. -/
theorem leftFibrations_twistedDiagonal (X : SSet.{u}) [Quasicategory X] :
    leftFibrations X.twistedDiagonal := by
  intro _ _ _ h
  obtain ⟨i, hi⟩ := h
  exact isLeftFibration_twistedDiagonal _ _ i hi

/-- The first component of the twisted diagonal. -/
theorem twistedDiagonal_fst (X : SSet.{u}) : X.twistedDiagonal ≫ fst _ _ = toOp X :=
  lift_fst _ _

/-- The second component of the twisted diagonal. -/
theorem twistedDiagonal_snd (X : SSet.{u}) : X.twistedDiagonal ≫ snd _ _ = toSelf X :=
  lift_snd _ _

/-- The edge of a vertex of the twisted arrows. -/
noncomputable def edge (w : (edgewiseSubdivision.obj X) _⦋0⦌) :
    Edge (opObjEquiv ((toOp X).app _ w)) ((toSelf X).app _ w) :=
  Edge.mk (show X _⦋1⦌ from w)
    (congrArg (fun t : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => X.map t.op w)
      (by ext i; fin_cases i; rfl))
    (congrArg (fun t : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => X.map t.op w)
      (by ext i; fin_cases i; rfl))

/-- The twisted arrow of an edge. -/
def ofEdge {a b : X _⦋0⦌} (e : Edge a b) : (edgewiseSubdivision.obj X) _⦋0⦌ := e.edge

/-- The left end of the twisted arrow of an edge is its source. -/
theorem toOp_ofEdge {a b : X _⦋0⦌} (e : Edge a b) :
    (toOp X).app _ (ofEdge e) = opObjEquiv.symm a :=
  opObjEquiv.injective ((edge (ofEdge e)).src_eq.symm.trans e.src_eq)

/-- The right end of the twisted arrow of an edge is its target. -/
theorem toSelf_ofEdge {a b : X _⦋0⦌} (e : Edge a b) : (toSelf X).app _ (ofEdge e) = b :=
  (edge (ofEdge e)).tgt_eq.symm.trans e.tgt_eq

/-- The canonical map to the opposite of the opposite. -/
def toOpOp (Y : SSet.{u}) : Y ⟶ Y.op.op :=
  opFunctorCompOpFunctorIso.inv.app Y

/-- The exchange of ends carries the right end to the left one. -/
theorem flipIso_inv_toSelf (Y : SSet.{u}) : (flipIso Y).inv ≫ toSelf Y.op = toOp Y := by
  ext d x
  change Y.map (SimplexCategory.rev.map (AugmentedSimplexCategory.inr' d.unop d.unop)).op _ = _
  rw [SimplexCategory.rev_map_inr']
  rfl

/-- The exchange of ends carries the left end to the right one. -/
theorem flipIso_inv_toOp (Y : SSet.{u}) :
    (flipIso Y).inv ≫ toOp Y.op = toSelf Y ≫ toOpOp Y := by
  ext d x
  refine congrArg (fun t => Y.map (Quiver.Hom.op t) x) (?_ : SimplexCategory.rev.map
    (AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj d.unop) d.unop) =
      AugmentedSimplexCategory.inr' d.unop d.unop)
  ext p : 3
  change (SimplexCategory.leftCopy (m := d.unop) _).rev = SimplexCategory.rightCopy p
  rw [← SimplexCategory.rev_rightCopy, Fin.rev_rev]


/-- **Transport of a family along a transformation of its ends.** -/
theorem exists_transport [Quasicategory X] (φ : W ⟶ edgewiseSubdivision.obj X)
    {s' : W ⟶ X.op} {t' : W ⟶ X} (a : W ⊗ Δ[1] ⟶ X.op) (b : W ⊗ Δ[1] ⟶ X)
    (a₀ : ι₀ ≫ a = φ ≫ toOp X) (a₁ : ι₁ ≫ a = s') (b₀ : ι₀ ≫ b = φ ≫ toSelf X)
    (b₁ : ι₁ ≫ b = t') :
    ∃ (φ' : W ⟶ edgewiseSubdivision.obj X) (l : W ⊗ Δ[1] ⟶ edgewiseSubdivision.obj X),
      ι₀ ≫ l = φ ∧ ι₁ ≫ l = φ' ∧ φ' ≫ toOp X = s' ∧ φ' ≫ toSelf X = t' ∧
      l ≫ toOp X = a ∧ l ≫ toSelf X = b := by
  obtain ⟨l, hl, hl₀⟩ := (leftFibrations_twistedDiagonal X).exists_homotopy_lift₀ (lift a b) φ
    (by rw [comp_lift, a₀, b₀, ← twistedDiagonal_fst, ← twistedDiagonal_snd, ← comp_lift,
      ← comp_lift, lift_fst_snd, Category.comp_id])
  have hla : l ≫ toOp X = a := by
    rw [← twistedDiagonal_fst, ← Category.assoc, hl, lift_fst]
  have hlb : l ≫ toSelf X = b := by
    rw [← twistedDiagonal_snd, ← Category.assoc, hl, lift_snd]
  exact ⟨ι₁ ≫ l, l, hl₀, rfl, by rw [Category.assoc, hla, a₁], by rw [Category.assoc, hlb, b₁],
    hla, hlb⟩

end SSet.TwistedArrow

namespace InfinityCat

variable {A X Y : SSet.{u}}

/-- The restriction of a map of two variables at a vertex of the second. -/
noncomputable def sliceAt (g : A ⊗ Y.op ⟶ X) (y : Y _⦋0⦌) : A ⟶ X :=
  lift (𝟙 A) (SSet.const (opObjEquiv.symm y)) ≫ g

/-- A family of arrows from `f` to `g` along `V`. -/
def IsArrowFamily (f : Y ⟶ X) (g : A ⊗ Y.op ⟶ X) (V : Y ⟶ A)
    (φ : edgewiseSubdivision.obj Y ⟶ edgewiseSubdivision.obj X) : Prop :=
  φ ≫ toOp X = toOp Y ≫ opFunctor.map f ∧ φ ≫ toSelf X = lift (toSelf Y ≫ V) (toOp Y) ≫ g

end InfinityCat
