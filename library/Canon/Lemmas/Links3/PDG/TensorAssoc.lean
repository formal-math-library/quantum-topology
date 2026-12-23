/-
The components of the associativity of derived tensor functors of p-DG modules.
-/
import Canon.Lemmas.PDG.Morita.TensorComm

/-!
# Components of the associativity of derived tensor functors

At a p-DG module the natural isomorphism between the derived tensor functor of a tensor product and
the composite of the derived tensor functors is the class of the isomorphism that moves the
brackets.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG.TensorAssociativity

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- An isomorphism after its inverse. -/
theorem comp_inv_hom {C : Type*} [Category C] {X₁ X₂ X₃ X₄ : C} (a : X₁ ⟶ X₂) (t : X₂ ⟶ X₃)
    (b : X₄ ≅ X₃) : (a ≫ t ≫ b.inv) ≫ b.hom = a ≫ t := by
  rw [Category.assoc, Category.assoc, b.inv_hom_id, Category.comp_id]

/-- The components of the isomorphism of the library. -/
theorem derivedTensorTensorIso_app (M : PDG.Mod A) (W V : PDG.Mod B) :
    (M.derivedTensorTensorIso W).hom.app (PDG.toDerived V) ≫
        M.derivedTensor.map (W.derivedTensorIso V).hom ≫ (M.derivedTensorIso (W.tensorMod V)).hom =
      ((M.tensorMod W).derivedTensorIso V).hom ≫
        (PDG.derivedQ A).map ((PDG.toHomotopy A).map (M.tensorTensorIso V W).hom) := by
  have h : ∃ (τ : ((M.tensorMod W).homotopyTensor ⋙ PDG.derivedQ A) ⟶
      (W.homotopyTensor (B := B) ⋙ M.homotopyTensor ⋙ PDG.derivedQ A))
      (hL : Localization.Lifting (PDG.derivedQ B) (PDG.quasiIso B)
        (W.homotopyTensor ⋙ M.homotopyTensor ⋙ PDG.derivedQ A)
        (W.derivedTensor (B := B) ⋙ M.derivedTensor)),
      (M.derivedTensorTensorIso W).hom = Localization.liftNatTrans (PDG.derivedQ B) (PDG.quasiIso B)
        ((M.tensorMod W).homotopyTensor ⋙ PDG.derivedQ A)
        (W.homotopyTensor ⋙ M.homotopyTensor ⋙ PDG.derivedQ A) (M.tensorMod W).derivedTensor
        (W.derivedTensor (B := B) ⋙ M.derivedTensor) τ ∧
      τ.app ((PDG.toHomotopy B).obj V) =
        (PDG.derivedQ A).map ((PDG.toHomotopy A).map (M.tensorTensorIso V W).hom) ∧
      hL.iso.hom.app ((PDG.toHomotopy B).obj V) =
        M.derivedTensor.map (W.derivedTensorIso V).hom ≫
          (M.derivedTensorIso (W.tensorMod V)).hom := by
    refine ⟨_, _, rfl, Category.comp_id _, ?_⟩
    exact (Category.id_comp _).trans
      (congrArg (M.derivedTensor.map (W.derivedTensorIso V).hom ≫ ·) (Category.id_comp _))
  obtain ⟨τ, hL, h1, h2, h3⟩ := h
  rw [← h3, ← h2, h1]
  refine (congrArg (· ≫ _) (Localization.liftNatTrans_app _ _ _ _ _ _ τ _)).trans ?_
  exact comp_inv_hom _ _ (hL.iso.app _)

end Published3.PDG.TensorAssociativity
