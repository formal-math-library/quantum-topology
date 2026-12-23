/-
The identity of a restored endofunctor is a 1-morphism of half-braided endofunctors.
-/
import Canon.Lemmas.FurtherNotions.FusionTwo.Commutant.RestCounit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EquivalenceOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.LiftSquares

/-!
# Half-braidings over the commutant are images

Every half-braided endofunctor over the endofunctors of a module 2-category `M` is equivalent to the
image of the half-braided endofunctor of `M` that it restores, if the action of the 2-category on
`M` is its double commutant.

* `FurtherNotions.FusionTwo.exists_equivalence_restHalfBraided`.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherProofs.EmergentFermions
open CategoryTheory.Bicategory (pasteNat idNat)
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherNotions.FusionTwo

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A)))

/-- The cells of the identity at the actions. -/
def restCell (c : C) : CellAt (sharpBraiding (restHalfBraided X)).app X.braiding.app (restCounit X)
    ((comm k A).obj c) :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m ↦ restCellApp (restCross X c) m)
      fun x ↦ restCellApp_natural (restCross X c) (restCross_naturality X c) x)
    ((isModuleModification_iff _).2 fun G m ↦ restCellApp_module (restCross X c)
      (fun G m ↦ (commutesWithAction_restPass X G).exchangeSquare_hom c m) G m))

/-- Their squares are those of the exchanges. -/
theorem squareAt_restCell (c : C) (m : M) :
    squareAt k (evalModule k A) (restCell X c) m =
      padSquare (((comm k A).obj c).1.mapId (X.obj.1.obj m)) (restCross X c m) :=
  core_squareRead (Q := M) (OppEnd.readRight k (evalModule k A) (restCounit X) ((comm k A).obj c) m)
    (OppEnd.readLeft k (evalModule k A) ((comm k A).obj c) (restCounit X) m) _

section Commute

variable {X} {Y Y' : LinearModuleEnd k (evalModule k A)} {r : RestExchange X Y}
  {r' : RestExchange X Y'} (g : Y ⟶ Y')

/-- Cells with the squares of exchanges commute with a 1-morphism if the exchanges do. -/
theorem cellsCommute_rest
    {γ : CellAt (sharpBraiding (restHalfBraided X)).app X.braiding.app (restCounit X) Y}
    {γ' : CellAt (sharpBraiding (restHalfBraided X)).app X.braiding.app (restCounit X) Y'}
    (hγ : ∀ m, squareAt k (evalModule k A) γ m = padSquare (Y.1.mapId (X.obj.1.obj m)) (r m))
    (hγ' : ∀ m, squareAt k (evalModule k A) γ' m = padSquare (Y'.1.mapId (X.obj.1.obj m)) (r' m))
    (h : ∀ m, SquareComm (actionSquare g.hom (restObj X) m)
      (natSquare k (evalModule k A) X.braiding.squares g m) (r m).hom (r' m).hom) :
    CellsCommute (sharpBraiding (restHalfBraided X)).squares X.braiding.squares g γ γ' :=
  (cellsCommute_iff k (evalModule k A) _ _ g γ γ').2 fun m ↦ by
    rw [natSquare_sharpBraiding, hγ, hγ']
    exact padSquare_squareComm (h m) (squareComm_naturality_id g.hom.trans (X.obj.1.obj m))

/-- Cells pasted from those with the squares of exchanges have the squares of the exchange with the
composite. -/
theorem squareAt_of_cellsPaste
    {γ : CellAt (sharpBraiding (restHalfBraided X)).app X.braiding.app (restCounit X) Y}
    {γ' : CellAt (sharpBraiding (restHalfBraided X)).app X.braiding.app (restCounit X) Y'}
    (hγ : ∀ m, squareAt k (evalModule k A) γ m = padSquare (Y.1.mapId (X.obj.1.obj m)) (r m))
    (hγ' : ∀ m, squareAt k (evalModule k A) γ' m = padSquare (Y'.1.mapId (X.obj.1.obj m)) (r' m))
    {ε : CellAt (sharpBraiding (restHalfBraided X)).app X.braiding.app (restCounit X)
      ((OppEnd.monoidal k (evalModule k A)).tensorObj Y Y')}
    (h : CellsPaste (sharpBraiding (restHalfBraided X)).monoidality X.braiding.monoidality γ γ' ε)
    (m : M) : squareAt k (evalModule k A) ε m =
      padSquare (((OppEnd.monoidal k (evalModule k A)).tensorObj Y Y').1.mapId (X.obj.1.obj m))
        (restTensor r r' m) := by
  have h' := (cellsPaste_iff k (evalModule k A) _ _ γ γ' ε).1 h m
  rw [hγ, hγ'] at h'
  exact eq_padSquare (Q := M) h' (pasteNat_padSquare (R := M) (Q := M) Y.1.toPseudofunctor
    (Y'.1.mapId (X.obj.1.obj m)) (r (Y'.1.obj m)) (r' m))
      (splitIso_passSplit (restHalfBraided X) Y Y' m)

end Commute

/-- The identity of the restored endofunctor is an equivalence. -/
theorem isEquivalence_restCounit : Bicategory.IsEquivalence (restCounit X) :=
  LinearModuleEnd.isEquivalence_of_app (restCounit X) fun m ↦
    Bicategory.IsEquivalence.id (B := M) (X.obj.1.obj m)

variable (A) in
/-- Joining two actions is an equivalence. -/
theorem isEquivalence_pairPass (a b : C) : Bicategory.IsEquivalence (pairPass k A a b) :=
  LinearModuleEnd.isEquivalence_of_app (pairPass k A a b) fun m ↦
    ⟨A.assocApp a b m, ⟨(actCounit A a b m).symm⟩, ⟨(A.assocUnit a b m).symm⟩⟩

/-- **Half-braidings over the commutant are images of half-braided endofunctors.** -/
theorem exists_equivalence_restHalfBraided (hc : (comm k A).IsBiequivalence) :
    Nonempty (Bicategory.Equivalence (⟨_, sharpBraiding (restHalfBraided X)⟩ :
      HalfBraided (OppEnd.monoidal k (evalModule k A))) X) := by
  obtain ⟨γ, hn, hm, -⟩ := exists_cells_of_image (comm k A)
    (X := ⟨_, sharpBraiding (restHalfBraided X)⟩) (X' := X) hc (T := MC.tensorObj)
    (fun a b ↦ pairPass k A a b) (isEquivalence_pairPass A) (s := restCounit X) (restCell X)
    (fun f ↦ cellsCommute_rest _ (squareAt_restCell X _) (squareAt_restCell X _)
      (restCross_action X f))
    (fun a b r hr ↦ cellsCommute_rest _ (squareAt_of_cellsPaste (squareAt_restCell X a)
      (squareAt_restCell X b) hr) (squareAt_restCell X _) (restCross_pair X a b))
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := isEquivalence_of_below (X := ⟨_, sharpBraiding (restHalfBraided X)⟩)
    (Y := X) ⟨restCounit X, γ, hn, hm⟩ (isEquivalence_restCounit X)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩

end FurtherNotions.FusionTwo

end
