/-
The equivariant object through which an equivariant monad splits.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.PointedMonad
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Transfer
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Equivalence

/-!
# Descent of equivariant structure along a split monad

Let a monad on an equivariant object split downstairs through an object.  The 1-morphisms into
the images and the merging cells descend to that object, so that the free 1-morphism becomes
equivariant and the action of the monad a 2-morphism of equivariant 1-morphisms.

* `HigherFusion.Reduction.MergeData.Equivariant.splitObject`,
  `HigherFusion.Reduction.MergeData.Equivariant.splitFree`,
  `HigherFusion.Reduction.MergeData.Equivariant.splitAct`: the descended structure.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.MergeData.Equivariant

variable {K : Type} [Mul K] {M : Type u} [Bicategory.{w, v} M] {D : MergeData K M}

/-- The monad of the underlying pointed 1-morphism. -/
@[reducible] def monObjPointed {a : D.Equivariant} (P : a ⟶ a) [MonObj P] : MonObj P.1 where
  one := monadUnit P
  mul := monadMul P
  one_mul := MonObj.one_mul P
  mul_one := MonObj.mul_one P
  mul_assoc := MonObj.mul_assoc P

variable [∀ x y : M, IsIdempotentComplete (x ⟶ y)] {a : D.Equivariant} (P : a ⟶ a) [MonObj P]
  {c : M} {l : a.obj ⟶ c} (S : Codescent (monadMul P).1 (monadUnit P).1 l)

omit [∀ x y : M, IsIdempotentComplete (x ⟶ y)] in
/-- The squares of an equivariant monad are squares of monads. -/
theorem isMonadSquare_sq (g : K) :
    IsMonadSquare (monadMul P).1 (monadUnit P).1 (mapMul (D.T g) (monadMul P).1)
      (((D.T g).mapId a.obj).inv ≫ (D.T g).map₂ (monadUnit P).1) (P.1.sq g) :=
  letI := monObjPointed P
  Pointed.isMonadSquare_naturality (Pointed.ptTrans D.T g) P.1

/-- The descended 1-morphisms into the images. -/
def splitPt (g : K) : c ⟶ (D.T g).obj c :=
  (S.exists_linear (S.map (D.T g)) (P.1.sq g) (isMonadSquare_sq P g)).choose

/-- The squares of the free 1-morphism. -/
def splitSq (g : K) : l ≫ splitPt P S g ≅ a.pt g ≫ (D.T g).map l :=
  (S.exists_linear (S.map (D.T g)) (P.1.sq g) (isMonadSquare_sq P g)).choose_spec.choose

/-- The squares of the free 1-morphism are linear. -/
theorem linear_splitSq (g : K) :
    IsLinearSquare S.act (S.map (D.T g)).act (P.1.sq g) (splitSq P S g) :=
  (S.exists_linear (S.map (D.T g)) (P.1.sq g) (isMonadSquare_sq P g)).choose_spec.choose_spec

/-- The free 1-morphism with its squares. -/
def splitFreePointed : a.toPointed ⟶ ⟨c, splitPt P S⟩ :=
  ⟨l, splitSq P S⟩

/-- The action of the monad is compatible. -/
theorem isCompat_act :
    Pointed.IsCompat (P.1 ≫ splitFreePointed P S) (splitFreePointed P S) S.act := fun g ↦ by
  have h : LegsComm (sqVPaste (P.1.sq g) (splitSq P S g)) (splitSq P S g) S.act
      (((D.T g).mapComp P.1.hom l).inv ≫ (D.T g).map₂ S.act) :=
    Codescent.map_act S (D.T g) ▸ linear_splitSq P S g
  change S.act ▷ splitPt P S g ≫ (splitSq P S g).hom =
    (Pointed.compSq P.1 (splitFreePointed P S) g).hom ≫ a.pt g ◁ (D.T g).map₂ S.act
  simp only [LegsComm, Bicategory.whiskerLeft_comp] at h
  simp [Pointed.compSq, h, splitFreePointed]

/-- The squares over merged pairs are linear. -/
theorem linear_prodSquare_splitFree {g h u : K} (p : g * h = u) :
    IsLinearSquare S.act (S.map (D.T u)).act (D.prodSquare p P.1)
      (D.prodSquare p (splitFreePointed P S)) := by
  rw [← prodTrans_naturality, ← prodTrans_naturality]
  exact Pointed.linear_naturality (D.prodTrans p) S
    (⟨S.act, isCompat_act P S⟩ : P.1 ≫ splitFreePointed P S ⟶ splitFreePointed P S) rfl

/-- The descended merging cells. -/
def splitCell {g h u : K} (p : g * h = u) :
    D.prodPath ⟨c, splitPt P S⟩ p ≅ splitPt P S u :=
  (S.exists_iso (linear_prodSquare_splitFree P S p) (linear_splitSq P S u) (a.μ p) (P.2 p)).choose

/-- The free 1-morphism carries merging cells to the descended ones. -/
theorem squareComm_splitCell {g h u : K} (p : g * h = u) :
    SquareComm (D.prodSquare p (splitFreePointed P S)) (splitSq P S u) (a.μ p).hom
      (splitCell P S p).hom :=
  (S.exists_iso (linear_prodSquare_splitFree P S p) (linear_splitSq P S u) (a.μ p)
    (P.2 p)).choose_spec

/-- The equivariant object through which the monad splits. -/
def splitObject : D.Equivariant where
  toPointed := ⟨c, splitPt P S⟩
  pt_isEquivalence g :=
    S.isEquivalence_of_linear (S.map (D.T g)) (a.pt_isEquivalence g) (isMonadSquare_sq P g)
      (linear_splitSq P S g)
  μ p := splitCell P S p
  coherence p q r s := by
    obtain ⟨σ, h₁, h₂⟩ := squareComm_ways (splitFreePointed P S) (fun p ↦ a.μ p)
      (fun p ↦ splitCell P S p) (fun p ↦ squareComm_splitCell P S p) p q r s
    rw [← a.coherence p q r s] at h₂
    exact Iso.ext (S.squareComm_unique h₁ h₂)

/-- The free equivariant 1-morphism. -/
def splitFree : a ⟶ splitObject P S :=
  ⟨splitFreePointed P S, fun _ _ _ p ↦ squareComm_splitCell P S p⟩

/-- The action of the monad on the free equivariant 1-morphism. -/
def splitAct : P ≫ splitFree P S ⟶ splitFree P S :=
  ⟨S.act, isCompat_act P S⟩

end HigherFusion.Reduction.MergeData.Equivariant
