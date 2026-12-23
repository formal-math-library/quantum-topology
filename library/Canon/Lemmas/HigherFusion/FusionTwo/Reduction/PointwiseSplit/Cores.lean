/-
The equations of a module transformation as squares between pasted squares.
-/
import Canon.Lemmas.Bicategory.SquareCalculus
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerPrisms

/-!
# The equations of a module transformation as modification laws

Over plain cells of a bicategory, the cube of the naturality of a comparison, the prism of the
associativity equation and the prism of the unit equation are modification laws for pasted
squares, read along the transformation.

* `HigherFusion.Reduction.core_cube_iff`: the cube.
* `HigherFusion.Reduction.core_assocPrism_iff`: the associativity prism.
* `HigherFusion.Reduction.core_unitPrism_iff`: the unit prism.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable {B : Type u} [Bicategory.{w, v} B]

/-- The cube with faces `L₁`, `R₂` at the front and the back, read along the other direction. -/
theorem core_cube_iff {a a' b b' c c' d d' : B} {m : a ⟶ a'} {u : c ⟶ c'} {v : b ⟶ b'}
    {k : d ⟶ d'} {P : c ⟶ a} {P' : c' ⟶ a'} {Q : a ⟶ b} {Q' : a' ⟶ b'}
    {R : c ⟶ d} {R' : c' ⟶ d'} {S : d ⟶ b} {S' : d' ⟶ b'}
    (L₁ : u ≫ P' ≅ P ≫ m) (L₂ : m ≫ Q' ≅ Q ≫ v) (R₁ : u ≫ R' ≅ R ≫ k) (R₂ : k ≫ S' ≅ S ≫ v)
    (w : P ≫ Q ≅ R ≫ S) (w' : P' ≫ Q' ≅ R' ≫ S') :
    SquareComm (pasteNat L₁ L₂) (pasteNat R₁ R₂) w.hom w'.hom ↔
      SquareComm (pasteNat R₁.symm w'.symm) (pasteNat w.symm L₂.symm) L₁.hom R₂.hom :=
  ⟨fun h => ((SquareComm.transpose R₁ R₂ L₁ L₂ w.symm w'.symm (h.inv w w')).inv
      L₁.symm R₂.symm), fun h =>
    SquareComm.transpose R₁.symm w'.symm w.symm L₂.symm L₁ R₂ h⟩

/-- The associativity prism read along the transformation. -/
theorem core_assocPrism_iff {P₁ Q₁ R₁ S₁ T₁ P₂ Q₂ R₂ S₂ T₂ : B}
    {a₁ : P₁ ⟶ Q₁} {c₁ : Q₁ ⟶ R₁} {d₁ : R₁ ⟶ T₁} {e₁ : P₁ ⟶ S₁} {h₁ : S₁ ⟶ T₁}
    {a₂ : P₂ ⟶ Q₂} {c₂ : Q₂ ⟶ R₂} {d₂ : R₂ ⟶ T₂} {e₂ : P₂ ⟶ S₂} {h₂ : S₂ ⟶ T₂}
    {p : P₁ ⟶ P₂} {q : Q₁ ⟶ Q₂} {r : R₁ ⟶ R₂} {s : S₁ ⟶ S₂} {t : T₁ ⟶ T₂}
    (ω : e₁ ≫ h₁ ≅ a₁ ≫ c₁ ≫ d₁) (ω' : e₂ ≫ h₂ ≅ a₂ ≫ c₂ ≫ d₂)
    (N : h₁ ≫ t ≅ s ≫ h₂) (Se : e₁ ≫ s ≅ p ≫ e₂) (Sd : d₁ ≫ t ≅ r ≫ d₂)
    (Sc : c₁ ≫ r ≅ q ≫ c₂) (Sa : p ≫ a₂ ≅ a₁ ≫ q) :
    e₁ ◁ N.inv ⊗≫ ω.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂ =
      𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω'.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _ ↔
    SquareComm (pasteNat Se.symm N.symm) (pasteNat Sa (pasteNat Sc.symm Sd.symm))
      ω.hom ω'.hom :=
  ⟨isoNat_of_assocPrism ω ω' N Se Sd Sc Sa, assocPrism_of_isoNat ω ω' N Se Sd Sc Sa⟩

/-- The unit prism read along the transformation. -/
theorem core_unitPrism_iff {O₁ O₂ S₁ S₂ T₁ T₂ : B} {g₁ : O₁ ⟶ T₁} {g₂ : O₂ ⟶ T₂}
    {e₁ : O₁ ⟶ S₁} {h₁ : S₁ ⟶ T₁} {e₂ : O₂ ⟶ S₂} {h₂ : S₂ ⟶ T₂}
    {p : O₁ ⟶ O₂} {s : S₁ ⟶ S₂} {t : T₁ ⟶ T₂}
    (γ : g₁ ≅ e₁ ≫ h₁) (γ' : g₂ ≅ e₂ ≫ h₂) (N : h₁ ≫ t ≅ s ≫ h₂)
    (Se : e₁ ≫ s ≅ p ≫ e₂) (U : p ≫ g₂ ≅ g₁ ≫ t) :
    γ.hom ▷ t ⊗≫ e₁ ◁ N.hom ⊗≫ Se.hom ▷ h₂ = U.inv ⊗≫ p ◁ γ'.hom ⊗≫ 𝟙 _ ↔
      SquareComm U (pasteNat Se.symm N.symm) γ.hom γ'.hom :=
  ⟨isoNat_of_unitPrism γ γ' N Se U, unitPrism_of_isoNat γ γ' N Se U⟩

end HigherFusion.Reduction
