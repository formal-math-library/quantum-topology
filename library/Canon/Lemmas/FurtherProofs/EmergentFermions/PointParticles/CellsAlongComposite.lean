import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageComposite
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellsOver

/-!
# Single cells along composites

A single cell that lies under a cell along a homomorphism, which lies under another one along a
second homomorphism, lies under the latter along the composite.

## Main result

* `FurtherProofs.EmergentFermions.CellAtOver.compSquares`
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open SymBicatComp (compMonoidal)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {S₀ : TensorAssociator A} {S : TensorAssociator B}
  {S' : TensorAssociator D} {U₀ : TensorUnit S₀} {U : TensorUnit S} {U' : TensorUnit S'}
  {J : MonoidalHomomorphismData U₀ U} {H : MonoidalHomomorphismData U U'} {a : B} {b : A} {z : D}
  {Y : BraidingCells S₀ b} {X : BraidingCells S a} {Z : BraidingCells S' z}
  {e : z ⟶ H.obj a} {t : a ⟶ J.obj b} {sq : BraidSquares H e X.app Z.app}

/-- **Single cells along composites.** -/
theorem CellAtOver.compSquares (h : Y.Under J X t) {f : z ⟶ z} {p : a ⟶ a} {q : b ⟶ b}
    {nf : f ≫ e ≅ e ≫ H.map p} {np : p ≫ t ≅ t ≫ J.map q} {w : D} {y : A}
    {k : w ⟶ H.obj (J.obj y)} {c : CellAt Z.app Z.app f w} {c' : CellAt X.app X.app p (J.obj y)}
    {c'' : CellAt Y.app Y.app q y} (hc : CellAtOver sq sq nf k c c')
    (hc' : J.toPseudofunctor.OverCell
      (J.toPseudofunctor.compOver (J.tensorSquare np (J.toPseudofunctor.idOver (𝟙 _))) (h.square y))
      (J.toPseudofunctor.compOver (h.square y) (J.tensorSquare (J.toPseudofunctor.idOver (𝟙 _)) np))
      c'.hom c''.hom) :
    CellAtOver (h.compSquares sq) (h.compSquares sq) (pasteNat nf (H.mapSquare np)) k c c'' := by
  let K := compMonoidal J H
  let c₀ : e ≫ H.map t ≅ e ≫ H.map t := Iso.refl _
  have hf : SquareComm (pasteNat nf (H.mapSquare np)) (pasteNat nf (H.mapSquare np)) c₀.hom
      c₀.hom := SquareComm.refl _
  have hk : SquareComm (pasteNat (H.toPseudofunctor.idOver k)
        (H.mapSquare (J.toPseudofunctor.idOver (𝟙 (J.obj y))))) (K.toPseudofunctor.idOver k)
        (endId H k).hom (endId H k).hom := Pseudofunctor.idOver_composite _
  exact .composite
    (Pseudofunctor.compOver_composite (compTensorSquare hf hk) (h.compSquares_squareComm sq k))
    (Pseudofunctor.compOver_composite (h.compSquares_squareComm sq k) (compTensorSquare hk hf))
    hc hc'

end FurtherProofs.EmergentFermions
