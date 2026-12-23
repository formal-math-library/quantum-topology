import Canon.DefectTQFT.Bord.Points
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Filling a sphere in the boundary of a bordism

* `FurtherTheory.pointCount W`: the number of points of a decorated bordism.
* `FurtherTheory.fill β V`: the bordism `V` with a part of its incoming end filled by `β`.
* `FurtherTheory.exchange U`: the order of two parts of the incoming end is exchanged.
-/

open CategoryTheory MonoidalCategory DefectTQFT

noncomputable section

universe u

namespace FurtherTheory

variable {n : ℕ} {E : DefectData.{u} (n + 1)} {M M' N N' S S' L : DefectObj E}

/-- The number of points of a decorated bordism. -/
def pointCount (W : DefectBordism M N) : ℕ :=
  {v | ∃ x, W.complex.label {v} = some ⟨0, x⟩}.ncard

/-- The morphism `V` with the part `S` of its incoming end filled by `β`. -/
def fill (β : 𝟙_ (DefectObj E) ⟶ S) (V : M ⊗ S ⟶ N) : M ⟶ N :=
  (ρ_ M).inv ≫ M ◁ β ≫ V

/-- The last two parts of the incoming end are exchanged. -/
def exchange (U : (M ⊗ S) ⊗ S' ⟶ N) : (M ⊗ S') ⊗ S ⟶ N :=
  (α_ M S' S).hom ≫ M ◁ (β_ S' S).hom ≫ (α_ M S S').inv ≫ U

/-- Filling commutes with morphisms of the incoming and outgoing ends. -/
theorem comp_fill_comp (φ : M' ⟶ M) (β : 𝟙_ (DefectObj E) ⟶ S) (v : M ⊗ S ⟶ N) (ψ : N ⟶ N') :
    φ ≫ fill β v ≫ ψ = fill β (φ ▷ S ≫ v ≫ ψ) := by
  simp only [fill, Category.assoc, whisker_exchange_assoc]
  rw [rightUnitor_inv_naturality_assoc]

theorem comp_fill (φ : M' ⟶ M) (β : 𝟙_ (DefectObj E) ⟶ S) (v : M ⊗ S ⟶ N) :
    φ ≫ fill β v = fill β (φ ▷ S ≫ v) := by
  simpa using comp_fill_comp φ β v (𝟙 _)

/-- A filling with a changed state. -/
theorem fill_comp (β : 𝟙_ (DefectObj E) ⟶ S) (h : S ⟶ S') (v : M ⊗ S' ⟶ N) :
    fill (β ≫ h) v = fill β (M ◁ h ≫ v) := by
  simp [fill]

/-- Filling the only part of the incoming end. -/
theorem comp_leftUnitor_inv_comp (β : 𝟙_ (DefectObj E) ⟶ S) (v : 𝟙_ (DefectObj E) ⊗ S ⟶ N) :
    β ≫ (λ_ S).inv ≫ v = fill β v := by
  rw [fill, leftUnitor_inv_naturality_assoc, unitors_inv_equal]

/-- The exchange of two parts is natural. -/
theorem exchange_comp (φ : M ⟶ M') (h : S ⟶ S') (U : (M' ⊗ S') ⊗ L ⟶ N) (ψ : N ⟶ N') :
    exchange ((φ ⊗ₘ h) ▷ L ≫ U ≫ ψ) = φ ▷ L ▷ S ≫ (M' ⊗ L) ◁ h ≫ exchange U ≫ ψ := by
  have h₁ : (α_ M S L).inv ≫ φ ▷ S ▷ L ≫ (M' ◁ h) ▷ L =
      φ ▷ (S ⊗ L) ≫ M' ◁ h ▷ L ≫ (α_ M' S' L).inv := by simp
  have h₂ : M ◁ (β_ L S).hom ≫ φ ▷ (S ⊗ L) ≫ M' ◁ h ▷ L =
      φ ▷ (L ⊗ S) ≫ M' ◁ L ◁ h ≫ M' ◁ (β_ L S').hom := by
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, BraidedCategory.braiding_naturality_right]
  simp only [exchange, tensorHom_def, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂]
  simp

end FurtherTheory
