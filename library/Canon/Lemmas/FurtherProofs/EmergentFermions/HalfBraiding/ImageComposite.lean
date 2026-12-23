/-
Images of half-braidings along composite monoidal homomorphisms.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OverComposite
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PastedCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.SquaresAlong
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Under

/-!
# Images of half-braided objects along composites

If a half-braided object is the image of a second one along a monoidal homomorphism, and that one
lies under a third one, then the first lies under the third one along the composite. The squares at
an end of the composite are pasted from those at two factors of the end; they do not depend on the
factors. In particular images of images are images along the composite.

## Main results

* `FurtherProofs.EmergentFermions.BraidingCells.Under.exists_comp`
* `FurtherProofs.EmergentFermions.BraidingCells.IsImage.comp`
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
  {e : z ⟶ H.obj a} {e₁ : a ⟶ J.obj b} {e' : z ⟶ H.obj (J.obj b)} {c₀ : e ≫ H.map e₁ ≅ e'}
  {sq : BraidSquares H e X.app Z.app}

/-- Squares that are pasted from those of two natural families are natural. -/
theorem overCell_pasted (hn : SquaresNatural sq X.squares Z.squares) {w w' : D} {x x' : B}
    {y y' : A} {i : w ⟶ H.obj x} {i' : w' ⟶ H.obj x'} {l : x ⟶ J.obj y} {l' : x' ⟶ J.obj y'}
    {k : w ⟶ H.obj (J.obj y)} {k' : w' ⟶ H.obj (J.obj y')} {c : i ≫ H.map l ≅ k}
    {c' : i' ≫ H.map l' ≅ k'} {q : X.app x ≫ J.tensorEnd l e₁ ≅ J.tensorEnd e₁ l ≫ J.map (Y.app y)}
    {q' : X.app x' ≫ J.tensorEnd l' e₁ ≅ J.tensorEnd e₁ l' ≫ J.map (Y.app y')}
    {Q : Z.app w ≫ (compMonoidal J H).tensorEnd k e' ≅
      (compMonoidal J H).tensorEnd e' k ≫ H.map (J.map (Y.app y))}
    {Q' : Z.app w' ≫ (compMonoidal J H).tensorEnd k' e' ≅
      (compMonoidal J H).tensorEnd e' k' ≫ H.map (J.map (Y.app y'))}
    (hQ : SquareComm (pasteNat (sq i) (H.mapSquare q)) Q (compTensorEnd c₀ c).hom
      (compTensorEnd c c₀).hom)
    (hQ' : SquareComm (pasteNat (sq i') (H.mapSquare q')) Q' (compTensorEnd c₀ c').hom
      (compTensorEnd c' c₀).hom)
    (hi : Bicategory.IsEquivalence i) {u : w ⟶ w'} {v : x ⟶ x'} {g : y ⟶ y'}
    {n : u ≫ i' ≅ i ≫ H.map v} {m : v ≫ l' ≅ l ≫ J.map g}
    {N : u ≫ k' ≅ k ≫ (compMonoidal J H).map g}
    (hN : SquareComm (pasteNat n (H.mapSquare m)) N c.hom c'.hom)
    (hm : J.toPseudofunctor.OverCell
      (J.toPseudofunctor.compOver (J.tensorSquare (J.toPseudofunctor.idOver e₁) m) q')
      (J.toPseudofunctor.compOver q (J.tensorSquare m (J.toPseudofunctor.idOver e₁)))
      (X.squares v).hom (Y.squares g).hom) :
    (compMonoidal J H).toPseudofunctor.OverCell
      ((compMonoidal J H).toPseudofunctor.compOver ((compMonoidal J H).tensorSquare
        ((compMonoidal J H).toPseudofunctor.idOver e') N) Q')
      ((compMonoidal J H).toPseudofunctor.compOver Q ((compMonoidal J H).tensorSquare N
        ((compMonoidal J H).toPseudofunctor.idOver e')))
      (Z.squares u).hom (Y.squares g).hom :=
  .composite
    (Pseudofunctor.compOver_composite
      (compTensorSquare (Pseudofunctor.idOver_composite c₀) hN) hQ')
    (Pseudofunctor.compOver_composite hQ
      (compTensorSquare hN (Pseudofunctor.idOver_composite c₀)))
    (hn i i' hi n) hm

variable (H) in
/-- An end followed by the image of an identity. -/
def endId {w : D} {x : B} (k : w ⟶ H.obj x) : k ≫ H.map (𝟙 x) ≅ k :=
  whiskerLeftIso k (H.mapId x) ≪≫ ρ_ k

variable (H) in
/-- The image of an identity is an equivalence. -/
theorem isEquivalence_map_id (x : B) : Bicategory.IsEquivalence (H.map (𝟙 x)) :=
  SymBicatGeneral.isEquivalence_pseudofunctor_map H.toPseudofunctor (.id x)

/-- A pasted square does not depend on the factors of its end. -/
theorem pasted_unique (hn : SquaresNatural sq X.squares Z.squares) {w : D} {x : B} {y : A}
    {i : w ⟶ H.obj x} {l : x ⟶ J.obj y} {k : w ⟶ H.obj (J.obj y)} {c : i ≫ H.map l ≅ k}
    {q : X.app x ≫ J.tensorEnd l e₁ ≅ J.tensorEnd e₁ l ≫ J.map (Y.app y)}
    {q' : X.app (J.obj y) ≫ J.tensorEnd (𝟙 _) e₁ ≅ J.tensorEnd e₁ (𝟙 _) ≫ J.map (Y.app y)}
    {Q Q' : Z.app w ≫ (compMonoidal J H).tensorEnd k e' ≅
      (compMonoidal J H).tensorEnd e' k ≫ H.map (J.map (Y.app y))}
    (hQ : SquareComm (pasteNat (sq i) (H.mapSquare q)) Q (compTensorEnd c₀ c).hom
      (compTensorEnd c c₀).hom)
    (hQ' : SquareComm (pasteNat (sq k) (H.mapSquare q')) Q'
      (compTensorEnd c₀ (endId H k)).hom (compTensorEnd (endId H k) c₀).hom)
    (hi : Bicategory.IsEquivalence i) (hk : Bicategory.IsEquivalence k)
    (hl : J.toPseudofunctor.OverCell (J.toPseudofunctor.compOver
        (J.tensorSquare (J.toPseudofunctor.idOver e₁) (endSquare J l)) q')
      (J.toPseudofunctor.compOver q (J.tensorSquare (endSquare J l) (J.toPseudofunctor.idOver e₁)))
      (X.squares l).hom (Y.squares (𝟙 y)).hom)
    (h1 : J.toPseudofunctor.OverCell (J.toPseudofunctor.compOver (J.tensorSquare
        (J.toPseudofunctor.idOver e₁) (idNat (J.map (𝟙 y)))) q')
      (J.toPseudofunctor.compOver q' (J.tensorSquare (idNat (J.map (𝟙 y)))
        (J.toPseudofunctor.idOver e₁))) (X.squares (J.map (𝟙 y))).hom (Y.squares (𝟙 y)).hom) :
    Q = Q' := by
  let K := compMonoidal J H
  obtain ⟨n, hm⟩ := exists_pasteNat_right (x := i) (x' := k) (isEquivalence_map_id H _)
    (H.mapSquare (endSquare J l)) (conjSquare (K.toPseudofunctor.idOver k) c.symm (endId H k).symm)
  obtain ⟨n', hm'⟩ := exists_pasteNat_right (x := k) (x' := k) (isEquivalence_map_id H _)
    (H.mapSquare (idNat (J.map (𝟙 y))))
    (conjSquare (K.toPseudofunctor.idOver k) (endId H k).symm (endId H k).symm)
  have h₁ := overCell_pasted hn hQ hQ' hi (n := n) (m := endSquare J l)
    (hm ▸ SquareComm.inv _ _ (conjSquare_squareComm _ c.symm (endId H k).symm)) hl
  have h₂ := overCell_pasted hn hQ' hQ' hk (n := n') (m := idNat (J.map (𝟙 y)))
    (hm' ▸ SquareComm.inv _ _ (conjSquare_squareComm _ (endId H k).symm (endId H k).symm)) h1
  exact Pseudofunctor.compOver_injective_left (F := K.toPseudofunctor)
    (SymBicatGeneral.isEquivalence_pseudofunctor_map K.toPseudofunctor
      (SymBicatGeneral.isEquivalence_tensorHom S₀ (.id _) (.id _))) _
    (Iso.ext ((cancel_epi _).1 (h₁.trans h₂.symm)))

/-- The squares of a half-braiding that lies under another one are pasted with those of an image to
squares along the composite. -/
def BraidingCells.Under.compSquares {t : a ⟶ J.obj b} (h : Y.Under J X t)
    (sq : BraidSquares H e X.app Z.app) :
    BraidSquares (compMonoidal J H) (e ≫ H.map t) Y.app Z.app := fun _ y k =>
  conjSquare (pasteNat (sq k) (H.mapSquare (h.square y))) (compTensorEnd (Iso.refl _) (endId H k))
    (compTensorEnd (endId H k) (Iso.refl _))

theorem BraidingCells.Under.compSquares_squareComm {t : a ⟶ J.obj b} (h : Y.Under J X t)
    (sq : BraidSquares H e X.app Z.app) {w : D} {y : A} (k : w ⟶ H.obj (J.obj y)) :
    SquareComm (pasteNat (sq k) (H.mapSquare (h.square y))) (h.compSquares sq k)
      (compTensorEnd (Iso.refl (e ≫ H.map t)) (endId H k)).hom
      (compTensorEnd (endId H k) (Iso.refl _)).hom :=
  conjSquare_squareComm _ _ _

/-- The pasted squares are natural. -/
theorem BraidingCells.Under.squaresNatural_compSquares {t : a ⟶ J.obj b} (h : Y.Under J X t)
    (hn : SquaresNatural sq X.squares Z.squares) :
    SquaresNatural (h.compSquares sq) Y.squares Z.squares := by
  intro w w' y y' k k' hk u g N
  obtain ⟨n, h₁⟩ := exists_pasteNat_right (x := k) (x' := k') (isEquivalence_map_id H _)
    (H.mapSquare (idNat (J.map g))) (conjSquare N (endId H k).symm (endId H k').symm)
  exact overCell_pasted hn (h.compSquares_squareComm sq k) (h.compSquares_squareComm sq k') hk
    (n := n) (m := idNat (J.map g))
    (h₁ ▸ SquareComm.inv _ _ (conjSquare_squareComm N (endId H k).symm (endId H k').symm))
    (h.natural g)

/-- The pasted squares are monoidal. -/
theorem BraidingCells.Under.squaresMonoidal_compSquares {t : a ⟶ J.obj b} (h : Y.Under J X t)
    (hn : SquaresNatural sq X.squares Z.squares)
    (hm : SquaresMonoidal sq X.monoidality Z.monoidality) :
    SquaresMonoidal (h.compSquares sq) Y.monoidality Z.monoidality := by
  intro w w' x y k k' hk hk'
  let K := compMonoidal J H
  let c₀ : e ≫ H.map t ≅ e ≫ H.map t := Iso.refl _
  have hi {w : D} {x : A} (k : w ⟶ H.obj (J.obj x)) :
      SquareComm (pasteNat (H.toPseudofunctor.idOver k)
        (H.mapSquare (J.toPseudofunctor.idOver (𝟙 (J.obj x))))) (K.toPseudofunctor.idOver k)
        (endId H k).hom (endId H k).hom := Pseudofunctor.idOver_composite _
  have h₁ := conjSquare_squareComm
    (pasteNat (sq (H.tensorEnd k k')) (H.mapSquare (h.tensorSquare x y)))
    (compTensorEnd c₀ (compTensorEnd (endId H k) (endId H k')))
    (compTensorEnd (compTensorEnd (endId H k) (endId H k')) c₀)
  rw [pasted_unique hn h₁ (h.compSquares_squareComm sq _) (isEquivalence_tensorEnd hk hk')
    (isEquivalence_tensorEnd (H := K) hk hk') (h.natural_tensor x y) (h.natural _)] at h₁
  exact .composite
    (Pseudofunctor.compOver_composite (compωSquareAt J H c₀ (endId H k) (endId H k'))
      (Pseudofunctor.compOver_composite h₁ (compωSquareAt J H (endId H k) (endId H k') c₀)))
    (Pseudofunctor.compOver_composite (compTensorSquare (h.compSquares_squareComm sq k) (hi k'))
      (Pseudofunctor.compOver_composite (compωSquareAt J H (endId H k) c₀ (endId H k'))
        (compTensorSquare (hi k) (h.compSquares_squareComm sq k'))))
    (hm k k' hk hk') (h.monoidal x y)

/-- **An image of a half-braiding that lies under another one lies under it.** -/
theorem BraidingCells.Under.exists_comp {t : a ⟶ J.obj b} (h : Y.Under J X t) (h' : X.IsImage H Z) :
    ∃ (e : z ⟶ H.obj a) (sq : BraidSquares (compMonoidal J H) (e ≫ H.map t) Y.app Z.app),
      Bicategory.IsEquivalence e ∧ SquaresNatural sq Y.squares Z.squares ∧
        SquaresMonoidal sq Y.monoidality Z.monoidality := by
  obtain ⟨e, sq, he, hn, hm⟩ := h'
  exact ⟨e, h.compSquares sq, he, h.squaresNatural_compSquares hn,
    h.squaresMonoidal_compSquares hn hm⟩

/-- **Images along composites.** -/
theorem BraidingCells.IsImage.comp (h : Y.IsImage J X) (h' : X.IsImage H Z) :
    Y.IsImage (compMonoidal J H) Z := by
  obtain ⟨e₁, sq₁, he₁, hn₁, hm₁⟩ := h
  obtain ⟨e, sq, he, hn, hm⟩ := (BraidingCells.Under.ofNatural hn₁ hm₁).exists_comp h'
  exact ⟨e ≫ H.map e₁, sq, he.comp
    (SymBicatGeneral.isEquivalence_pseudofunctor_map H.toPseudofunctor he₁), hn, hm⟩

end FurtherProofs.EmergentFermions
