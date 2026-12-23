/-
2-morphisms between 1-morphisms and between their inverses.
-/
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Cores

/-!
# Corresponding 2-morphisms of inverses

Let `η : 𝟙 ≅ x ≫ y` and `η' : 𝟙 ≅ x' ≫ y'`. A 2-morphism `x ⟶ x'` and a 2-morphism `y ⟶ y'`
correspond when they carry `η` to `η'`. If `x'` is an equivalence, an invertible 2-morphism
determines the corresponding one.

* `FurtherProofs.EmergentFermions.InverseCells`: the correspondence.
* `FurtherProofs.EmergentFermions.InverseCells.unique`: uniqueness.
* `FurtherProofs.EmergentFermions.InverseCells.of_isInverseSquare`: inverse squares between
  identities.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {R : Type u₂} [Bicategory.{w₂, v₂} R] {a b c d : Q}

/-- The 2-morphism `φ` between two 1-morphisms and the 2-morphism `ψ` between their inverses carry
the unit `η` to the unit `η'`. -/
def InverseCells {x x' : a ⟶ b} {y y' : b ⟶ a} (η : 𝟙 a ≅ x ≫ y) (η' : 𝟙 a ≅ x' ≫ y')
    (φ : x ⟶ x') (ψ : y ⟶ y') : Prop :=
  η.hom ≫ φ ▷ y ≫ x' ◁ ψ = η'.hom

namespace InverseCells

variable {x x' x'' : a ⟶ b} {y y' y'' : b ⟶ a} {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 a ≅ x' ≫ y'}
  {η'' : 𝟙 a ≅ x'' ≫ y''} {φ : x ⟶ x'} {ψ : y ⟶ y'}

/-- Corresponding 2-morphisms compose. -/
theorem comp {φ' : x' ⟶ x''} {ψ' : y' ⟶ y''} (h : InverseCells η η' φ ψ)
    (h' : InverseCells η' η'' φ' ψ') : InverseCells η η'' (φ ≫ φ') (ψ ≫ ψ') := by
  unfold InverseCells at *
  rw [← h', ← h]
  simp [whisker_exchange_assoc]

/-- The inverses of corresponding invertible 2-morphisms correspond. -/
theorem inv {φ : x ≅ x'} {ψ : y ≅ y'} (h : InverseCells η η' φ.hom ψ.hom) :
    InverseCells η' η φ.inv ψ.inv := by
  unfold InverseCells at *
  rw [← h]
  simp [whisker_exchange_assoc]

/-- The correspondence for equal 2-morphisms. -/
theorem of_eq {φ₂ : x ⟶ x'} {ψ₂ : y ⟶ y'} (h : InverseCells η η' φ ψ) (e : φ = φ₂)
    (e' : ψ = ψ₂) : InverseCells η η' φ₂ ψ₂ :=
  e ▸ e' ▸ h

/-- The 2-morphism that corresponds to an invertible one is unique. -/
theorem unique (hx : Bicategory.IsEquivalence x') {φ : x ≅ x'} {ψ₂ : y ⟶ y'}
    (h : InverseCells η η' φ.hom ψ) (h' : InverseCells η η' φ.hom ψ₂) : ψ = ψ₂ := by
  refine hx.whiskerLeft_injective ?_
  rw [← cancel_epi (whiskerRightIso φ y).hom, ← cancel_epi η.hom]
  exact h.trans h'.symm

/-- Pasting a unit after corresponding 2-morphisms. -/
theorem pasteFirst (h : InverseCells η η' φ ψ) {z : b ⟶ c} {w : c ⟶ b} (ζ : 𝟙 b ≅ z ≫ w) :
    InverseCells (pasteUnit η ζ) (pasteUnit η' ζ) (φ ▷ z) (w ◁ ψ) := by
  unfold InverseCells at *
  rw [pasteUnit, pasteUnit]
  simp only [Iso.trans_hom, ← h, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  calc
    _ = η.hom ⊗≫ (x ◁ (ζ.hom ▷ y) ≫ φ ▷ ((z ≫ w) ≫ y)) ⊗≫ x' ◁ z ◁ w ◁ ψ ⊗≫ 𝟙 _ := by
      bicategory
    _ = η.hom ⊗≫ φ ▷ y ⊗≫ x' ◁ (ζ.hom ▷ y ≫ (z ≫ w) ◁ ψ) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Pasting corresponding 2-morphisms after a unit. -/
theorem pasteSecond {z z' : b ⟶ c} {w w' : c ⟶ b} {ζ : 𝟙 b ≅ z ≫ w} {ζ' : 𝟙 b ≅ z' ≫ w'}
    {φ : z ⟶ z'} {ψ : w ⟶ w'} (η : 𝟙 a ≅ x ≫ y) (h : InverseCells ζ ζ' φ ψ) :
    InverseCells (pasteUnit η ζ) (pasteUnit η ζ') (x ◁ φ) (ψ ▷ y) := by
  unfold InverseCells at *
  rw [pasteUnit, pasteUnit]
  simp only [Iso.trans_hom, ← h, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- Pasting units is associative. -/
theorem assoc (η : 𝟙 a ≅ x ≫ y) {z : b ⟶ c} {w : c ⟶ b} (ζ : 𝟙 b ≅ z ≫ w) {s : c ⟶ d}
    {t : d ⟶ c} (θ : 𝟙 c ≅ s ≫ t) : InverseCells (pasteUnit (pasteUnit η ζ) θ)
      (pasteUnit η (pasteUnit ζ θ)) (α_ x z s).hom (α_ t w y).inv := by
  unfold InverseCells
  simp only [pasteUnit, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- Pseudofunctors keep the correspondence. -/
theorem map {a b : R} {x x' : a ⟶ b} {y y' : b ⟶ a} {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 a ≅ x' ≫ y'}
    {φ : x ⟶ x'} {ψ : y ⟶ y'} (T : R ⥤ᵖ Q) (h : InverseCells η η' φ ψ) :
    InverseCells (T.mapUnitIso η) (T.mapUnitIso η') (T.map₂ φ) (T.map₂ ψ) := by
  unfold InverseCells at *
  simp only [Pseudofunctor.mapUnitIso, Iso.trans_hom, ← h, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_comp, T.map₂_whisker_left, T.map₂_whisker_right, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Squares over identities that are inverse to each other compare their sides in corresponding
ways. -/
theorem of_isInverseSquare {u : a ⟶ a} {v : b ⟶ b} {n : u ≫ x' ≅ x ≫ v} {Z : v ≫ y' ≅ y ≫ u}
    (h : IsInverseSquare η η' n Z) {φ : x' ≅ x} {ψ : y' ≅ y} (i : u ≅ 𝟙 a) (j : v ≅ 𝟙 b)
    (hn : LegsComm n (λ_ x' ≪≫ φ ≪≫ (ρ_ x).symm) i.hom j.hom)
    (hZ : LegsComm Z (λ_ y' ≪≫ ψ ≪≫ (ρ_ y).symm) j.hom i.hom) :
    InverseCells η' η φ.hom ψ.hom := by
  have h₁ : LegsComm _ _ i.hom i.hom := LegsComm.pasteNat hn hZ
  unfold IsInverseSquare SquareComm at h
  unfold LegsComm at h₁
  have h₂ : i.hom ▷ 𝟙 a ≫ 𝟙 a ◁ η'.hom ≫ (pasteNat (λ_ x' ≪≫ φ ≪≫ (ρ_ x).symm)
      (λ_ y' ≪≫ ψ ≪≫ (ρ_ y).symm)).hom = (idNat u).hom ≫ 𝟙 a ◁ i.hom ≫ η.hom ▷ 𝟙 a := by
    rw [← whisker_exchange_assoc, h₁, reassoc_of% h, whisker_exchange]
  have h₃ : (idNat u).hom ≫ 𝟙 a ◁ i.hom = i.hom ▷ 𝟙 a := by
    simp [idNat]
  rw [reassoc_of% h₃, cancel_epi] at h₂
  unfold InverseCells
  rw [← cancel_mono (ρ_ (x ≫ y)).inv]
  simpa [pasteNat] using h₂

end InverseCells

end FurtherProofs.EmergentFermions
