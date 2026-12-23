import Canon.Lemmas.Bicategory.CompositeEnds
import Canon.Lemmas.Bicategory.LiftComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Image
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OverComposite

/-!
# Images of half-braidings along the first factor of a composite

Let `J` and `H` be composable monoidal homomorphisms, of which `H` is an equivalence on every
category of 1-morphisms. If a half-braiding is the image of one along `J` followed by `H`, and of
another one along `H`, then the latter is the image of the former along `J`.

* `FurtherProofs.EmergentFermions.BraidingCells.IsImage.of_comp`
-/

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

namespace FurtherProofs.EmergentFermions

variable {A : Type u} [Bicategory.{w, v} A] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {D : Type u₂} [Bicategory.{w₂, v₂} D] {S₀ : TensorAssociator A} {S : TensorAssociator B}
  {S' : TensorAssociator D} {U₀ : TensorUnit S₀} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'} {J : MonoidalHomomorphismData U₀ U} {a : B} {b : A} {z : D}
  {Y : BraidingCells S₀ b} {X : BraidingCells S a} {Z : BraidingCells S' z}

section

variable {e : z ⟶ H.obj a} {f : a ⟶ J.obj b} {g : z ⟶ (SymBicatComp.compMonoidal J H).obj b}
  (sX : BraidSquares H e X.app Z.app)
  (sY : BraidSquares (SymBicatComp.compMonoidal J H) g Y.app Z.app) (ε : e ≫ H.map f ≅ g)

/-- The square at `k` along the composite is pasted from the square at `i` along `H` and a square
`m` along `J`. -/
def IsFactor {u : D} {w : B} {x : A} {i : u ⟶ H.obj w} {j : w ⟶ J.obj x}
    {k : u ⟶ (SymBicatComp.compMonoidal J H).obj x} (s : i ≫ H.map j ≅ k)
    (m : X.app w ≫ J.tensorEnd j f ≅ J.tensorEnd f j ≫ J.map (Y.app x)) : Prop :=
  SquareComm (pasteNat (sX i) (H.toPseudofunctor.mapSquare m)) (sY k) (compTensorEnd ε s).hom
    (compTensorEnd s ε).hom

variable {sX sY ε} [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]

/-- The naturality squares lie over one another along factors. -/
theorem IsFactor.natural (he : Bicategory.IsEquivalence e)
    (hX : SquaresNatural sX X.squares Z.squares) (hY : SquaresNatural sY Y.squares Z.squares)
    {u u' : D} {w w' : B} {x x' : A} {i : u ⟶ H.obj w} {i' : u' ⟶ H.obj w'} {j : w ⟶ J.obj x}
    {j' : w' ⟶ J.obj x'}
    {k : u ⟶ (SymBicatComp.compMonoidal J H).obj x}
    {k' : u' ⟶ (SymBicatComp.compMonoidal J H).obj x'} {s : i ≫ H.map j ≅ k}
    {s' : i' ≫ H.map j' ≅ k'} {m : X.app w ≫ J.tensorEnd j f ≅ J.tensorEnd f j ≫ J.map (Y.app x)}
    {m' : X.app w' ≫ J.tensorEnd j' f ≅ J.tensorEnd f j' ≫ J.map (Y.app x')}
    (hi : Bicategory.IsEquivalence i) (hk : Bicategory.IsEquivalence k)
    (hm : IsFactor sX sY ε s m) (hm' : IsFactor sX sY ε s' m') {p : u ⟶ u'} {q : w ⟶ w'}
    {r : x ⟶ x'} (n : p ≫ i' ≅ i ≫ H.map q) (n' : q ≫ j' ≅ j ≫ J.map r) :
    J.toPseudofunctor.OverCell
      (J.toPseudofunctor.compOver (J.tensorSquare (J.toPseudofunctor.idOver f) n') m')
      (J.toPseudofunctor.compOver m (J.tensorSquare n' (J.toPseudofunctor.idOver f)))
      (X.squares q).hom (Y.squares r).hom := by
  have hn := conjSquare_squareComm (pasteNat n (H.toPseudofunctor.mapSquare n')) s s'
  exact Pseudofunctor.OverCell.of_composite (isEquivalence_tensorEnd he hi)
    (Pseudofunctor.compOver_composite
      (compTensorSquare (Pseudofunctor.idOver_composite ε) hn) hm')
    (Pseudofunctor.compOver_composite hm
      (compTensorSquare hn (Pseudofunctor.idOver_composite ε)))
    (hX i i' hi n) (hY k k' hk _)

/-- A factor of the square at one equivalence is a factor of the squares at all. -/
theorem IsFactor.congr (he : Bicategory.IsEquivalence e)
    (hX : SquaresNatural sX X.squares Z.squares) (hY : SquaresNatural sY Y.squares Z.squares)
    {u u' : D} {w : B} {x : A} {i : u ⟶ H.obj w} {i' : u' ⟶ H.obj w} {j : w ⟶ J.obj x}
    {k : u ⟶ (SymBicatComp.compMonoidal J H).obj x}
    {k' : u' ⟶ (SymBicatComp.compMonoidal J H).obj x} {s : i ≫ H.map j ≅ k}
    (s' : i' ≫ H.map j ≅ k') {m : X.app w ≫ J.tensorEnd j f ≅ J.tensorEnd f j ≫ J.map (Y.app x)}
    (hi : Bicategory.IsEquivalence i) (hi' : Bicategory.IsEquivalence i')
    (hk : Bicategory.IsEquivalence k) (hm : IsFactor sX sY ε s m) : IsFactor sX sY ε s' m := by
  obtain ⟨r, ⟨η⟩, ⟨μ⟩⟩ := hi'
  let n : (i ≫ r) ≫ i' ≅ i ≫ H.map (𝟙 w) :=
    α_ _ _ _ ≪≫ whiskerLeftIso i (μ ≪≫ (H.toPseudofunctor.mapId w).symm)
  have hn := conjSquare_squareComm
    (pasteNat n (H.toPseudofunctor.mapSquare (J.toPseudofunctor.idOver j))) s s'
  have h₂ := hm.natural he hX hY hi hk hm (H.toPseudofunctor.idOver i) (J.toPseudofunctor.idOver j)
  have h := (Pseudofunctor.OverCell.composite_squareComm_iff (hX i i' hi n) h₂
    (hY k k' hk (conjSquare _ s s'))).2 (Pseudofunctor.compOver_composite hm
      (compTensorSquare hn (Pseudofunctor.idOver_composite ε)))
  exact Pseudofunctor.of_compOver_composite
    (SymBicatGeneral.isEquivalence_tensorHom S' (IsEquivalence.id z)
      (hi.comp ⟨i', ⟨μ.symm⟩, ⟨η.symm⟩⟩)) (compTensorSquare (Pseudofunctor.idOver_composite ε) hn) h

/-- The monoidality cells lie over one another along factors. -/
theorem IsFactor.monoidal (he : Bicategory.IsEquivalence e)
    (hX : SquaresMonoidal sX X.monoidality Z.monoidality)
    (hY : SquaresMonoidal sY Y.monoidality Z.monoidality) {u u' : D} {w w' : B} {x x' : A}
    {i : u ⟶ H.obj w} {i' : u' ⟶ H.obj w'} {j : w ⟶ J.obj x} {j' : w' ⟶ J.obj x'}
    {k : u ⟶ (SymBicatComp.compMonoidal J H).obj x}
    {k' : u' ⟶ (SymBicatComp.compMonoidal J H).obj x'} {s : i ≫ H.map j ≅ k}
    {s' : i' ≫ H.map j' ≅ k'} {m : X.app w ≫ J.tensorEnd j f ≅ J.tensorEnd f j ≫ J.map (Y.app x)}
    {m' : X.app w' ≫ J.tensorEnd j' f ≅ J.tensorEnd f j' ≫ J.map (Y.app x')}
    {m'' : X.app (S.tensorObj w w') ≫ J.tensorEnd (J.tensorEnd j j') f ≅
      J.tensorEnd f (J.tensorEnd j j') ≫ J.map (Y.app (S₀.tensorObj x x'))}
    (hi : Bicategory.IsEquivalence i) (hi' : Bicategory.IsEquivalence i')
    (hk : Bicategory.IsEquivalence k) (hk' : Bicategory.IsEquivalence k')
    (hm : IsFactor sX sY ε s m) (hm' : IsFactor sX sY ε s' m')
    (hm'' : IsFactor sX sY ε (compTensorEnd s s') m'') :
    J.toPseudofunctor.OverCell
      (J.toPseudofunctor.compOver (J.ωSquareAt f j j')
        (J.toPseudofunctor.compOver m'' (J.ωSquareAt j j' f)))
      (J.toPseudofunctor.compOver (J.tensorSquare m (J.toPseudofunctor.idOver j'))
        (J.toPseudofunctor.compOver (J.ωSquareAt j f j')
          (J.tensorSquare (J.toPseudofunctor.idOver j) m')))
      (X.monoidality w w').hom (Y.monoidality x x').hom :=
  Pseudofunctor.OverCell.of_composite
    (isEquivalence_tensorEnd (isEquivalence_tensorEnd he hi) hi')
    (Pseudofunctor.compOver_composite (compωSquareAt J H ε s s')
      (Pseudofunctor.compOver_composite hm'' (compωSquareAt J H s s' ε)))
    (Pseudofunctor.compOver_composite (compTensorSquare hm (Pseudofunctor.idOver_composite s'))
      (Pseudofunctor.compOver_composite (compωSquareAt J H s ε s')
        (compTensorSquare (Pseudofunctor.idOver_composite s) hm')))
    (hX i i' hi hi') (hY k k' hk hk')

end

/-- If `H` is an equivalence on every category of 1-morphisms, images along `J` followed by `H` are
images along `J`. -/
theorem BraidingCells.IsImage.of_comp [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
    (h : Y.IsImage (SymBicatComp.compMonoidal J H) Z) (h' : X.IsImage H Z) : Y.IsImage J X := by
  obtain ⟨g, sY, hg, hYn, hYm⟩ := h
  obtain ⟨e, sX, he, hXn, hXm⟩ := h'
  obtain ⟨f, ⟨ε⟩⟩ := H.toPseudofunctor.exists_over he (𝟙 z) g
  have hf : Bicategory.IsEquivalence f :=
    H.toPseudofunctor.isEquivalence_of_over he hg (IsEquivalence.id z) ε
  have hfac : ∀ ⦃w : B⦄ ⦃x : A⦄ (j : w ⟶ J.obj x),
      ∃ m : X.app w ≫ J.tensorEnd j f ≅ J.tensorEnd f j ≫ J.map (Y.app x),
        IsFactor sX sY (ε.symm ≪≫ λ_ g) (λ_ (H.map j)) m := fun w x j =>
    Pseudofunctor.exists_composite
      (isEquivalence_tensorEnd he (IsEquivalence.id (H.obj w))) _ _ _ _
  choose m hm using hfac
  have hmap : ∀ ⦃w : B⦄ ⦃x : A⦄ (j : w ⟶ J.obj x), Bicategory.IsEquivalence j →
      Bicategory.IsEquivalence (H.map j) := fun _ _ _ h =>
    SymBicatGeneral.isEquivalence_pseudofunctor_map H.toPseudofunctor h
  exact ⟨f, m, hf, fun _ _ _ _ i i' hi p _ n => (hm i).natural he hXn hYn (IsEquivalence.id _)
    (hmap i hi) (hm i') (idNat (H.map p)) n, fun _ _ _ _ i j hi hj => (hm i).monoidal he hXm hYm
    (IsEquivalence.id _) (IsEquivalence.id _) (hmap i hi) (hmap j hj) (hm j)
    ((hm _).congr he hXn hYn _ (IsEquivalence.id _)
      (isEquivalence_tensorEnd (IsEquivalence.id _) (IsEquivalence.id _))
      (hmap _ (isEquivalence_tensorEnd hi hj)))⟩

end FurtherProofs.EmergentFermions
