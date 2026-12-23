/-
Half-braided endofunctors have half-braidings over the endofunctors.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.Cocycle
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassBraid
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassSplitNatural

/-!
# The half-braiding of a half-braided endofunctor over the endofunctors

A half-braided endofunctor of a module 2-category passes the module 2-functors over the evaluation
action of the endofunctors, naturally and compatibly with their composites. The passings satisfy the
cocycle law, so that the half-braided endofunctor, as a module 2-functor, has a half-braiding.

* `FurtherProofs.EmergentFermions.passSplit_cocycle`: the cocycle law.
* `FurtherProofs.EmergentFermions.sharpBraiding`: the half-braiding.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- An inverse square whose second side is read. -/
theorem core_readsSymm {a b c d : Q} {f : a ⟶ b} {g g' : b ⟶ d} {h : a ⟶ c} {l : c ⟶ d}
    (e : g ≅ g') (κ : f ≫ g' ≅ h ≫ l) :
    Reads (whiskerLeftIso f e ≪≫ κ).symm.hom (readComp (Iso.refl h) (Iso.refl l))
      (readComp (Iso.refl f) e) κ.inv := by
  simp [Reads, readComp]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (X : HalfBraided (LinearModuleEnd.monoidal k A)) (Y Y' Y'' : LinearModuleEnd k (evalModule k A))

/-- **The passings satisfy the cocycle law.** -/
theorem passSplit_cocycle :
    cocycleA (OppEnd.monoidal k (evalModule k A)).pentagonator (fun φ ↦ passNat X φ)
        (passSplit X) Y Y' Y'' =
      cocycleB (OppEnd.monoidal k (evalModule k A)).pentagonator (passSplit X) Y Y' Y'' := by
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
    fun m ↦ ?_))
  let S := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator
  let φ := S.assocApp Y Y' Y''
  have h := core_assocSquare (Q := M)
    (Y.1.mapComp (Y'.1.χApp X.obj (Y''.1.obj m)) (Y'.1.map (Y''.1.χApp X.obj m)))
    ((evalModule k A).actIdIso X.obj (Y.1.obj (Y'.1.obj (Y''.1.obj m))))
    (core_readsSymm (Q := M) (OppEnd.readRight k (evalModule k A) φ (sharpObj X) m)
      (φ.hom.comparison X.obj m)) rfl
  exact OppEnd.cocycle_at k (evalModule k A) (fun φ ↦ passNat X φ) Y Y' Y'' m (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (core_reads_congr h (congrArg (readComp · (Iso.refl _)) (Iso.refl_trans _))
      (congrArg (readComp _) (Iso.trans_refl _).symm))
    (reads_passSplit X Y (S.tensorObj Y' Y'') m) (reads_passSplit X (S.tensorObj Y Y') Y'' m)
    (reads_passSplit X Y Y' (Y''.1.obj m)) (reads_passSplit X Y' Y'' m)

/-- **The half-braiding of a half-braided endofunctor with the module 2-functors over the
endofunctors.** -/
def sharpBraiding : TwoHalfBraiding (OppEnd.monoidal k (evalModule k A)) (sharpObj X) where
  braid := passBraid X
  isEquivalence := passBraid_isPseudonaturalEquivalence X
  monoidality := passSplit X
  monoidality_naturality := passSplit_naturality X
  cocycle := passSplit_cocycle X

end FurtherProofs.EmergentFermions

end
