/-
Maps homotopic to a transferred action are coherently associative actions.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.HomotopicAction

/-!
# Maps homotopic to a transferred action

Let a differential graded algebra `A` act strictly on a complex `M` and let `B` be a retract of
`M`, by `i` and `r`, up to a homotopy from `r ≫ i` to the identity.  Every map `e : A ⊗ B ⟶ B`
homotopic to the action transferred to `B` is the action transferred from a larger strict module:
the sum of `M` and the free module on the cone of `B`.  So `e` is associative up to homotopy and is
the first operation of an A∞ module.

## Main results

* `BlobAction.exists_aInfinityModule_of_homotopy_transferredAction`.
-/

open CategoryTheory Limits MonoidalCategory DirectSum ChainFactorization FieldTheoryResults.BlobAction
open scoped MonObj TensorProduct

universe u

noncomputable section

namespace BlobAction

variable {R : Type u} [CommRing R] {A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)}
  {B M : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The sum of a module and a free module. -/
def sumFreeAction (act : A.X ⊗ M ⟶ M) (D : ChainComplex (ModuleCat.{u} R) ℕ) :
    A.X ⊗ (M ⊞ (A.X ⊗ D)) ⟶ M ⊞ (A.X ⊗ D) :=
  biprod.lift (A.X ◁ biprod.fst ≫ act) (A.X ◁ biprod.snd ≫ freeAction A D)

/-- The sum of a module and a free module is a module. -/
theorem sumFreeAction_assoc (act : A.X ⊗ M ⟶ M)
    (hact : μ[A.X] ▷ M ≫ act = (α_ _ _ _).hom ≫ A.X ◁ act ≫ act)
    (D : ChainComplex (ModuleCat.{u} R) ℕ) :
    μ[A.X] ▷ _ ≫ sumFreeAction act D =
      (α_ _ _ _).hom ≫ A.X ◁ sumFreeAction act D ≫ sumFreeAction act D := by
  refine biprod.hom_ext _ _ ?_ ?_
  · simp only [sumFreeAction, Category.assoc, biprod.lift_fst]
    rw [← whisker_exchange_assoc, hact, ← MonoidalCategory.whiskerLeft_comp_assoc,
      biprod.lift_fst, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_naturality_right_assoc]
  · simp only [sumFreeAction, Category.assoc, biprod.lift_snd]
    rw [← whisker_exchange_assoc, freeAction_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      biprod.lift_snd, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_naturality_right_assoc]

/-- A map homotopic to an action transferred along a retraction up to homotopy is the first
operation of an A∞ module, and is associative up to homotopy. -/
theorem exists_aInfinityModule_of_homotopy_transferredAction (act : A.X ⊗ M ⟶ M)
    (hact : μ[A.X] ▷ M ≫ act = (α_ _ _ _).hom ≫ A.X ◁ act ≫ act) {i : B ⟶ M} {r : M ⟶ B}
    (hri : Homotopy (r ≫ i) (𝟙 M)) (e : A.X ⊗ B ⟶ B)
    (h : Homotopy e (transferredAction act i r)) :
    Nonempty (Homotopy (μ[A.X] ▷ B ≫ e) ((α_ _ _ _).hom ≫ A.X ◁ e ≫ e)) ∧
    ∃ m : AInfinityModule A B, ∀ (p q : ℕ) (a : A.X.X p) (b : B.X q),
      m.op 1 ![lof R ℕ (fun l => A.X.X l) p a] (lof R ℕ (fun l => B.X l) q b) =
        lof R ℕ (fun l => B.X l) (p + q)
          (e.f (p + q) ((HomologicalComplex.ιTensorObj A.X B p q (p + q) rfl).hom
            (a ⊗ₜ[R] b))) := by
  let D := identityCone B
  let W := A.X ⊗ D
  let act' := sumFreeAction act D
  have hact' := sumFreeAction_assoc act hact D
  let iW : B ⟶ W := HomologicalComplex.homotopyCofiber.inr (𝟙 B) ≫ (λ_ D).inv ≫ η[A.X] ▷ D
  let rW : W ⟶ B := coneExtension (Homotopy.equivSubZero h)
  let i' : B ⟶ M ⊞ W := biprod.lift i iW
  let r' : M ⊞ W ⟶ B := biprod.desc r rW
  have hW : Homotopy (𝟙 W) 0 := tensorConeContraction B A.X
  have h₁ : Homotopy (𝟙 (M ⊞ W)) (biprod.fst ≫ biprod.inl) :=
    (Homotopy.ofEq biprod.total.symm).trans (((Homotopy.refl _).add
      ((Homotopy.ofEq (by simp)).trans ((hW.compLeft biprod.snd).compRight biprod.inr))).trans
      (Homotopy.ofEq (by simp)))
  have hri' : Homotopy (r' ≫ i') (𝟙 (M ⊞ W)) :=
    (Homotopy.ofEq (show r' ≫ i' = 𝟙 _ ≫ (r' ≫ i') ≫ 𝟙 _ by simp)).trans
      ((h₁.comp ((Homotopy.refl (r' ≫ i')).comp h₁)).trans
        ((Homotopy.ofEq (by simp [r', i'])).trans
          (((hri.compRight biprod.inl).compLeft biprod.fst).trans
            ((Homotopy.ofEq (by simp)).trans h₁.symm))))
  have he : transferredAction act' i' r' = e := by
    have hiW : A.X ◁ iW ≫ freeAction A D = A.X ◁ HomologicalComplex.homotopyCofiber.inr (𝟙 B) := by
      show A.X ◁ (_ ≫ _ ≫ _) ≫ _ = _
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_unit_freeAction]
      exact Category.comp_id _
    have hlift : A.X ◁ i' ≫ act' =
        biprod.lift (A.X ◁ i ≫ act) (A.X ◁ HomologicalComplex.homotopyCofiber.inr (𝟙 B)) := by
      refine biprod.hom_ext _ _ ?_ ?_
      · simp only [act', sumFreeAction, i', Category.assoc, biprod.lift_fst]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, biprod.lift_fst]
        exact (biprod.lift_fst _ _).symm
      · simp only [act', sumFreeAction, i', Category.assoc, biprod.lift_snd]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, biprod.lift_snd, hiW]
    rw [transferredAction, reassoc_of% hlift, biprod.lift_desc, whiskerLeft_inr_coneExtension,
      transferredAction, Category.assoc]
    abel
  exact ⟨⟨he ▸ associatorHomotopy act' hact' hri'⟩,
    he ▸ exists_aInfinityModule_of_retraction act' hact' hri'⟩

end BlobAction

end
