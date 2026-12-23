/-
Transfer of merging cells along pointed 1-morphisms.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Basic
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Ways

/-!
# Transfer of merging cells

The associativity cells of a weak action lift each other along every 1-morphism.  So when a
pointed 1-morphism carries merging cells of its source to cells of its target, it carries both
ways of merging three to each other, and the cells of the target are coherent as soon as the
squares of the 1-morphism determine the 2-cells below them.

* `HigherFusion.Reduction.squareComm_of_moveFst`: moves as pasted squares.
* `HigherFusion.Reduction.MergeData.squareComm_α`: the associativity cells along a 1-morphism.
* `HigherFusion.Reduction.MergeData.squareComm_ways`: the two ways along a pointed 1-morphism.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

/-- A pair of moves of composites of three as a modification law of pasted squares. -/
theorem squareComm_of_moveFst {A : Type*} [Bicategory A] {B : Type*} [Bicategory B] (P : A ⥤ᵖ B)
    {o p o' p' : A} {x : o ⟶ p} {x' : o' ⟶ p'} {u : o ⟶ o'} {v : p ⟶ p'} (σ : u ≫ x' ≅ x ≫ v)
    {y y' z z' : B} {r : P.obj p ⟶ y} {r' : P.obj p' ⟶ y'} {t : y ⟶ y'}
    (nr : P.map v ≫ r' ≅ r ≫ t) {q : P.obj o ⟶ z} {q' : P.obj o' ⟶ z'} {w : z ⟶ z'}
    (nq : P.map u ≫ q' ≅ q ≫ w) {s : z ⟶ y} {s' : z' ⟶ y'} (ns : w ≫ s' ≅ s ≫ t)
    {αX : P.map x ≫ r ⟶ q ≫ s} {αY : P.map x' ≫ r' ⟶ q' ≫ s'}
    (e : moveFst (mapTwo P σ.hom) r' ≫ P.map x ◁ nr.hom ≫ moveFst αX t =
      P.map u ◁ αY ≫ moveFst nq.hom s' ≫ q ◁ ns.hom) :
    SquareComm (pasteNat (P.mapSquare σ) nr) (pasteNat nq ns) αX αY := by
  simp only [moveFst, mapTwo] at e
  simp only [SquareComm, pasteNat, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [← cancel_mono (α_ q s t).hom]
  simpa using e.symm

namespace MergeData

variable {K : Type} [Mul K] {M : Type u} [Bicategory.{w, v} M] (D : MergeData K M)

/-- The associativity cells lift each other along the naturality squares. -/
theorem squareComm_α {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n)
    (s : g * v = n) {X Y : M} (f : X ⟶ Y) :
    SquareComm (pasteNat ((D.T l).mapSquare ((D.m p).naturality f)) ((D.m r).naturality f))
      (pasteNat ((D.m q).naturality ((D.T g).map f)) ((D.m s).naturality f))
      (D.α p q r s X).hom (D.α p q r s Y).hom :=
  squareComm_of_moveFst (D.T l) _ _ _ _ (D.α_natural p q r s f)

variable {D}

/-- A pointed 1-morphism that carries cells to cells carries both ways of merging three. -/
theorem squareComm_ways {X Y : Pointed D.T} (f : X ⟶ Y)
    (μX : ∀ {g h u : K} (p : g * h = u), D.prodPath X p ≅ X.pt u)
    (μY : ∀ {g h u : K} (p : g * h = u), D.prodPath Y p ≅ Y.pt u)
    (hμ : ∀ {g h u : K} (p : g * h = u),
      SquareComm (D.prodSquare p f) (f.sq u) (μX p).hom (μY p).hom)
    {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n) (s : g * v = n) :
    ∃ σ, SquareComm σ (f.sq n) (wayFirst (D.T l) (μX p) (μX r)).hom
        (wayFirst (D.T l) (μY p) (μY r)).hom ∧
      SquareComm σ (f.sq n)
        (waySecond (D.α p q r s X.obj) ((D.m q).naturality (X.pt g)) (μX q) (μX s)).hom
        (waySecond (D.α p q r s Y.obj) ((D.m q).naturality (Y.pt g)) (μY q) (μY s)).hom := by
  refine ⟨_, wayFirst_squareComm (D.T l) (hμ p) (hμ r),
    waySecond_squareComm (D.squareComm_α p q r s f.hom) ?_ (hμ q) (hμ s)⟩
  rw [← Pseudofunctor.mapSquare_comp]
  exact (D.m q).naturality_squareComm (f.sq g)

end MergeData

end HigherFusion.Reduction
