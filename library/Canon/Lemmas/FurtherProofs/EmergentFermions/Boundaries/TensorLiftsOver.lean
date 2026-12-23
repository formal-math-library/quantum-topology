/-
The cells of half-braided tensor products lie over one another along a monoidal homomorphism.
-/
import Canon.Lemmas.Bicategory.OverComposite
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverTensorFamily
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.BraidingOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CoveredCellsOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.SquaresOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.AssociativityImages

/-!
# Tensor products of images over one another

Let `H : Z ⟶ C` and `K : Z ⟶ D` be central homomorphisms and `Φ : C ⟶ D` homomorphism data under
`Z` that are an equivalence on every category of 1-cells. Suppose that the half-braidings of images
under `K` lie over those under `H` (`BraidingOver`). If the images under `K` cover all objects, then
the cells that make the tensor comparisons of `K` 1-morphisms of the centre lie over those of `H`.
At images this is the second hexagon of the two homomorphisms.

## Main results

* `FurtherProofs.EmergentFermions.BraidingOver.cellAtOver_tensorLift`: the cells at an image.
* `FurtherProofs.EmergentFermions.BraidingOver.tensorOver`
-/

universe w₀ w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MD : MonoidalBicategory D}
  {H : CentralHomomorphism Br C} {K : CentralHomomorphism Br MD}
  {Φ : MonoidalHomomorphismData C.tensorUnit MD.tensorUnit}
  {τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp Φ.toPseudofunctor}
  {T : TensorOver (Descent.hom H) (Descent.hom K) Φ τ}

variable (T) in
/-- The squares of inverse associators lie over one another. -/
theorem overCell_assocInvSquare (a b c : Z) : Φ.toPseudofunctor.OverCell
    (Φ.toPseudofunctor.compOver (ωInvSquareAt (τ.app a) (τ.app b) (τ.app c))
      (T.endOver (T.square a b) (Φ.toPseudofunctor.idOver (τ.app c))))
    (Φ.toPseudofunctor.compOver (T.endOver (Φ.toPseudofunctor.idOver (τ.app a)) (T.square b c))
      (τ.naturality (MZ.assocInvApp a b c)))
    (Descent.assocInvSquare K a b c).hom (Descent.assocInvSquare H a b c).hom := by
  have h := T.overCell_ωSquare a b c
  exact overCell_mateOver overCell_assocCounit h

variable (S : ∀ a, BraidingOver T a)

/-- The squares of half-braidings tensored with an object on the right lie over one another. -/
theorem BraidingOver.overCell_braidLeft (a b c : Z) : Φ.toPseudofunctor.OverCell
    (Φ.toPseudofunctor.compOver
      (Φ.tensorSquare ((S a).square (τ.app b)) (Φ.toPseudofunctor.idOver (τ.app c)))
      (T.endOver (T.square b a) (Φ.toPseudofunctor.idOver (τ.app c))))
    (Φ.toPseudofunctor.compOver (T.endOver (T.square a b) (Φ.toPseudofunctor.idOver (τ.app c)))
      (τ.naturality (MZ.tensorHom (Br.braiding.bApp a b) (𝟙 c))))
    (Descent.braidLeft K a b c).hom (Descent.braidLeft H a b c).hom := by
  unfold Descent.braidLeft
  rw [Descent.idOver_eq_idSquare, Descent.idOver_eq_idSquare]
  exact T.overCell_tensorSquare ((S a).over_u b) (TensorOver.overCell_idSquare (H := Descent.hom H)
    (K := Descent.hom K) τ c)

/-- The squares of half-braidings tensored with an object on the left lie over one another. -/
theorem BraidingOver.overCell_braidRight (a b c : Z) : Φ.toPseudofunctor.OverCell
    (Φ.toPseudofunctor.compOver
      (Φ.tensorSquare (Φ.toPseudofunctor.idOver (τ.app a)) ((S b).square (τ.app c)))
      (T.endOver (Φ.toPseudofunctor.idOver (τ.app a)) (T.square c b)))
    (Φ.toPseudofunctor.compOver (T.endOver (Φ.toPseudofunctor.idOver (τ.app a)) (T.square b c))
      (τ.naturality (MZ.tensorHom (𝟙 a) (Br.braiding.bApp b c))))
    (Descent.braidRight K a b c).hom (Descent.braidRight H a b c).hom := by
  unfold Descent.braidRight
  rw [Descent.idOver_eq_idSquare, Descent.idOver_eq_idSquare]
  exact T.overCell_tensorSquare (TensorOver.overCell_idSquare (H := Descent.hom H)
    (K := Descent.hom K) τ a) ((S b).over_u c)

/-- The squares of composite half-braidings, with the associators moved outside, lie over one
another. -/
theorem BraidingOver.overCell_hexagonSquare (a b c : Z) : Φ.toPseudofunctor.OverCell
    (Φ.toPseudofunctor.compOver
      (Φ.toPseudofunctor.compOver (ωInvSquareAt (τ.app a) (τ.app b) (τ.app c))
        (Φ.toPseudofunctor.compOver (tensorBraidSquares (S a).square (S b).square (τ.app c))
          (ωInvSquareAt (τ.app c) (τ.app a) (τ.app b))))
      (T.endOver (T.square c a) (Φ.toPseudofunctor.idOver (τ.app b))))
    (Φ.toPseudofunctor.compOver (T.endOver (Φ.toPseudofunctor.idOver (τ.app a)) (T.square b c))
      (τ.naturality (MZ.assocInvApp a b c ≫ Br.braiding.bApp (MZ.tensorObj a b) c ≫
        MZ.assocInvApp c a b)))
    ((Descent.hom K).toPseudofunctor.compOver (Descent.assocInvSquare K a b c)
      ((Descent.hom K).toPseudofunctor.compOver (Descent.outerLeft K a b c)
        (Descent.assocInvSquare K c a b))).hom
    ((Descent.hom H).toPseudofunctor.compOver (Descent.assocInvSquare H a b c)
      ((Descent.hom H).toPseudofunctor.compOver (Descent.outerLeft H a b c)
        (Descent.assocInvSquare H c a b))).hom := by
  have h₁ := Pseudofunctor.overCell_compOver (overCell_assocInvSquare T a c b)
    (BraidingOver.overCell_braidLeft S a c b)
  have h₂ := Pseudofunctor.overCell_compOver (BraidingOver.overCell_braidRight S a b c) h₁
  have h₃ := overCell_hexagonCell (sq := (S a).square) (sk := (S b).square) (τ.app c)
  have h₄ := Pseudofunctor.overCell_naturality_map₂ τ (Br.hexagonators.hexS a b c).hom
  exact overCell_square_of_legsComm (t := K.map₂Iso (Br.hexagonators.hexS a b c))
    (T := H.map₂Iso (Br.hexagonators.hexS a b c)) h₂ h₃ h₄ (Descent.overCell_hexS K a b c)
    (Descent.overCell_hexS H a b c)

/-- The cells of tensor products at an image lie over one another. -/
theorem BraidingOver.cellAtOver_tensorLift (a b c : Z) :
    CellAtOver (tensorBraidSquares (S a).square (S b).square) (S (MZ.tensorObj a b)).square
      (T.square a b) (τ.app c) (K.tensorLift a b (K.obj c)) (H.tensorLift a b (H.obj c)) := by
  have hD : Bicategory.IsEquivalence (MD.assocInvApp (K.obj a) (K.obj b) (K.obj c)) :=
    ⟨_, ⟨(MD.assocCounitIso _ _ _).symm⟩, ⟨(MD.assocUnitIso _ _ _).symm⟩⟩
  have hZ : Bicategory.IsEquivalence (MZ.assocInvApp c a b) :=
    ⟨_, ⟨(MZ.assocCounitIso _ _ _).symm⟩, ⟨(MZ.assocUnitIso _ _ _).symm⟩⟩
  have h₁ := overCell_sqVPaste_of_compOver (BraidingOver.overCell_hexagonSquare S a b c)
  have h₂ := overCell_sqVPaste_of_compOver
    (overCell_snd_of_sqVPaste hD (overCell_assocInvSquare T a b c) h₁)
  have h₃ := overCell_fst_of_sqVPaste
    (SymBicatGeneral.isEquivalence_pseudofunctor_map H.toPseudofunctor hZ)
    (overCell_assocInvSquare T c a b) h₂
  exact (overCell_fst_of_pasteNat (isEquivalence_χApp (G := Descent.hom H) c (MZ.tensorObj a b))
    ((S (MZ.tensorObj a b)).over_u c) h₃).inv (t := (K.tensorLift a b (K.obj c)).symm)
      (s := (H.tensorLift a b (H.obj c)).symm)

variable {k : Type w₀} [Field k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  [∀ a b : M, (Φ.toPseudofunctor.mapFunctor a b).IsEquivalence]

/-- **The cells of tensor products lie over one another.** -/
theorem BraidingOver.tensorOver (hD : MD.IsLinear k)
    (hcov : ∀ z : D, ∃ c : ObjectCover K.obj z, ∑ i, c.part i = 𝟙 (𝟙 z))
    (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a)) (a b : Z) :
    CellsOver (tensorBraidSquares (S a).square (S b).square) (S (MZ.tensorObj a b)).square
      (T.square a b) (H.tensorLift a b) (K.tensorLift a b) :=
  cellsOver_of_cover k hD hcov (hτ _) ((S a).natural.tensor (hτ a) (hτ b) (S b).natural)
    (S _).natural (H.tensorLift_natural a b) (K.tensorLift_natural a b) hτ
    fun c => cellAtOver_tensorLift S a b c

end FurtherProofs.EmergentFermions
