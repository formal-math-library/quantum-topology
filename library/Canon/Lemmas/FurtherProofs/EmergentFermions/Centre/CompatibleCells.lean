/-
2-morphisms of the centre of a monoidal bicategory.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.AssociatorCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.InverseCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorCell

/-!
# 2-morphisms of the centre of a monoidal bicategory

A 2-morphism between 1-morphisms of the centre is one of the centre if it is `CellCompatible` with
their cells.

* `FurtherProofs.EmergentFermions.cellCompatible_of_whiskerLeft`: this may be tested after
  whiskering with an equivalence.
* `FurtherProofs.EmergentFermions.cellCompatible_of_squareComm`: for an invertible 2-morphism
  between composites it is a modification law.
* `FurtherProofs.EmergentFermions.cellCompatible_assocNat`: the naturality squares of associators.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C]

/-- 2-morphisms between the legs of a square are determined after pasting with a square over an
equivalence. -/
theorem legsComm_of_sqVPaste {a b c a' b' c' : C} {f : a ⟶ b} {f' : a' ⟶ b'} {h : a ⟶ a'}
    {h' : b ⟶ b'} {h'' : c ⟶ c'} {g g₂ : b ⟶ c} {g' g₂' : b' ⟶ c'} (γ : f ≫ h' ≅ h ≫ f')
    {δ : g ≫ h'' ≅ h' ≫ g'} {δ₂ : g₂ ≫ h'' ≅ h' ≫ g₂'} {s : g ⟶ g₂} {t : g' ⟶ g₂'}
    (hf : Bicategory.IsEquivalence f)
    (H : LegsComm (sqVPaste γ δ) (sqVPaste γ δ₂) (f ◁ s) (f' ◁ t)) : LegsComm δ δ₂ s t := by
  refine hf.whiskerLeft_injective ?_
  have e : (α_ f h' g').inv ≫ γ.hom ▷ g' ≫ (α_ h f' g').hom ≫ h ◁ f' ◁ t =
      f ◁ h' ◁ t ≫ (α_ f h' g₂').inv ≫ γ.hom ▷ g₂' ≫ (α_ h f' g₂').hom := by
    rw [← associator_naturality_right, ← whisker_exchange_assoc,
      ← associator_inv_naturality_right_assoc]
  simp [LegsComm, sqVPaste, e] at H ⊢
  simpa only [← Category.assoc, cancel_mono] using H

section Families

variable {S : TensorAssociator C} {a a' a'' b b' c c' : C} {h : BraidFamily S a}
  {h' : BraidFamily S a'} {h'' : BraidFamily S a''} {p : a ⟶ a'}

/-- Whiskering with an equivalence reflects 2-morphisms of the centre. -/
theorem cellCompatible_of_whiskerLeft {f f' : a' ⟶ a''} {η : f ⟶ f'}
    (hp : Bicategory.IsEquivalence p) (γ : CellOver S h h' p) {δ : CellOver S h' h'' f}
    {δ' : CellOver S h' h'' f'}
    (H : CellCompatible (HigherFusion.compCell γ δ) (HigherFusion.compCell γ δ') (p ◁ η)) :
    CellCompatible δ δ' η := by
  intro x
  have hx : Bicategory.IsEquivalence (S.tensorHom p (𝟙 x)) := hp.map' (tensorRightBy S x)
  have h₁ := LegsComm.inv (rightComp p f' x).symm (leftComp x p f').symm
    (legsComm_sqVPaste_compCell γ δ' x)
  have h₂ : LegsComm _ _ ((tensorRightBy S x).map₂ (p ◁ η)) ((tensorLeftBy S x).map₂ (p ◁ η)) := H x
  have h₃ := ((legsComm_sqVPaste_compCell γ δ x).comp h₂).comp h₁
  rw [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_left] at h₃
  refine legsComm_of_sqVPaste (γ x) hx ?_
  have hc {X Y : C} {u v u' v' : X ⟶ Y} (e : u ≅ v) (e' : u' ≅ v') (z : v ⟶ v') :
      (e.inv ≫ e.hom ≫ z ≫ e'.inv) ≫ e'.hom = z := by simp
  convert h₃ using 1
  · exact (hc (rightComp p f x) (rightComp p f' x) _).symm
  · exact (hc (leftComp x p f) (leftComp x p f') _).symm

/-- A modification law between vertical pastings of squares, as one between their legs. -/
theorem legsComm_of_squareComm {o o' r r' s s' t t' : C} {F : o ⟶ o'} {F' : r ⟶ r'} {G : s ⟶ s'}
    {G' : t ⟶ t'} {a₁ : o ⟶ r} {a₁' : o' ⟶ r'} {a₂ : s ⟶ t} {a₂' : s' ⟶ t'} {h : o ⟶ s}
    {h' : o' ⟶ s'} {k : r ⟶ t} {k' : r' ⟶ t'} {T : F ≫ h' ≅ h ≫ G} {T' : F' ≫ k' ≅ k ≫ G'}
    {A : a₁ ≫ k ≅ h ≫ a₂} {A' : a₁' ≫ k' ≅ h' ≫ a₂'} {ρ : F ≫ a₁' ≅ a₁ ≫ F'}
    {τ : G ≫ a₂' ≅ a₂ ≫ G'}
    (H : SquareComm (CategoryTheory.Bicategory.pasteNat ρ T')
      (CategoryTheory.Bicategory.pasteNat T τ) A.hom A'.hom) :
    LegsComm (sqVPaste T A') (sqVPaste A T') ρ.hom τ.hom := by
  have H' := congrArg (fun z => (α_ F a₁' k').hom ≫ z ≫ (α_ h a₂ G').hom) H
  simpa [LegsComm, SquareComm, sqVPaste, CategoryTheory.Bicategory.pasteNat] using H'.symm

variable {b b' c c' : C} {k : BraidFamily S b} {k' : BraidFamily S b'}
  {l : BraidFamily S c} {l' : BraidFamily S c'} {q : b ⟶ b'} {r : c ⟶ c'}

/-- A modification law between cells, as compatibility with a square. -/
theorem cellCompatible_of_squareComm {a₁ a₂ a₃ a₄ : C} {h₁ : BraidFamily S a₁}
    {h₂ : BraidFamily S a₂} {h₃ : BraidFamily S a₃} {h₄ : BraidFamily S a₄} {f : a₁ ⟶ a₂}
    {g : a₂ ⟶ a₄} {f' : a₁ ⟶ a₃} {g' : a₃ ⟶ a₄} {γ : CellOver S h₁ h₂ f} {δ : CellOver S h₂ h₄ g}
    {γ' : CellOver S h₁ h₃ f'} {δ' : CellOver S h₃ h₄ g'} (σ : f ≫ g ≅ f' ≫ g')
    (H : ∀ x, SquareComm
      (CategoryTheory.Bicategory.pasteNat (S.tensorNat σ (idNat (𝟙 x))) (δ' x))
      (CategoryTheory.Bicategory.pasteNat (γ x) (S.tensorNat (idNat (𝟙 x)) σ)) (γ' x).hom
      (δ x).hom) :
    CellCompatible (HigherFusion.compCell γ δ) (HigherFusion.compCell γ' δ') σ.hom := by
  intro x
  have h₁ := LegsComm.inv (rightComp f g x).symm (leftComp x f g).symm
    (legsComm_sqVPaste_compCell γ δ x)
  have h₂ := (h₁.comp (legsComm_of_squareComm (H x))).comp (legsComm_sqVPaste_compCell γ' δ' x)
  rw [← tensorRightBy_mapSquare, ← tensorLeftBy_mapSquare] at h₂
  have hc {X Y : C} {u v u' v' : X ⟶ Y} (e : u ≅ v) (e' : u' ≅ v') (z : u ⟶ u') :
      (e.hom ≫ e.inv ≫ z ≫ e'.hom) ≫ e'.inv = z := by simp
  show LegsComm _ _ (rightMap₂ σ.hom x) (leftMap₂ x σ.hom)
  convert h₂ using 1
  · exact (hc (rightComp f g x) (rightComp f' g' x) _).symm
  · exact (hc (leftComp x f g) (leftComp x f' g') _).symm

/-- The naturality squares of associators are 2-morphisms of the centre. -/
theorem cellCompatible_assocNat (π : Pentagonator S) (γ : CellOver S h h' p) (δ : CellOver S k k' q)
    (ε : CellOver S l l' r) :
    CellCompatible
      (HigherFusion.compCell (tensorCell (tensorCell γ δ) ε) (associatorCell π h' k' l'))
      (HigherFusion.compCell (associatorCell π h k l) (tensorCell γ (tensorCell δ ε)))
      (S.assocNat p q r).hom :=
  cellCompatible_of_squareComm _ fun x => associatorCell_squareComm π (γ x) (δ x) (ε x)

end Families

end FurtherProofs.EmergentFermions
end
