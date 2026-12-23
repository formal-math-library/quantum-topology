import Canon.Lemmas.Links3.Proofs.Frobenius.Handle
import Canon.Lemmas.Links3.Proofs.Surface.ClosedSurfaceType
import Canon.Published3.Frobenius.Extended
import Canon.Published3.Frobenius.SurfaceState

/-!
# Crosscaps of Frobenius objects

The proofs about surfaces with crosscaps use an involution `φ` and a state `θ` of a Frobenius object
with the relations `Canon.FrobeniusWord.IsCrosscap`, where `φ` respects the structure of the object.
For commutative Frobenius objects these are the extended Frobenius algebras of the official library,
and the states of the connected surfaces are the same.

## Main results

In the namespace `Published3.Links.FrobeniusCrosscap`:

* `isExtendedFrobenius_iff`: the relations agree.
* `surfaceState_eq`: the states agree.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Published3.Links.FrobeniusCrosscap

open Canon.FrobeniusWord FrobeniusHandle

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The product of two states is the second one multiplied by the first. -/
theorem tensorHom_mul [MonObj X] (x y : 𝟙_ C ⟶ X) :
    (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ μ[X] = y ≫ mulBy x := by
  rw [mulBy, leftUnitor_inv_naturality_assoc, tensorHom_def']
  simp

variable [MonObj X] [ComonObj X] [Canon.IsFrobeniusObj X]

/-- An involution and a state of a commutative Frobenius object satisfy the laws of an extended
Frobenius algebra if and only if the involution respects the Frobenius structure and both satisfy
the relations of the proofs. -/
theorem isExtendedFrobenius_iff [BraidedCategory C] [IsCommMonObj X] (φ : X ⟶ X) (θ : 𝟙_ C ⟶ X) :
    letI := frobeniusObj X
    IsExtendedFrobenius φ θ ↔ Canon.IsFrobeniusHom φ ∧ IsCrosscap φ θ := by
  let := frobeniusObj X
  have hsq (h : φ ≫ φ = 𝟙 X) [IsMonHom φ] [IsComonHom φ] :
      η[X] ≫ Δ[X] ≫ φ ▷ X ≫ μ[X] = η[X] ≫ Δ[X] ≫ X ◁ φ ≫ μ[X] := by
    conv_lhs => rw [← IsMonHom.one_hom φ]
    rw [Category.assoc, IsComonHom.hom_comul_assoc, tensorHom_def', Category.assoc,
      ← comp_whiskerRight_assoc, h, id_whiskerRight, Category.id_comp]
  constructor
  · intro h
    have := h.isFrobeniusHom
    have hθ : mulBy θ ≫ φ = mulBy θ := by
      rw [mulBy, Category.assoc]
      exact congrArg _ h.crosscap_mul
    have hfix : θ ≫ φ = θ := by
      rw [← one_mulBy θ, Category.assoc, hθ]
    refine ⟨⟨⟩, h.involutive, hfix, ?_, ?_⟩
    · conv_lhs => rw [← hfix, ← mulBy_hom, hθ]
    · rw [← tensorHom_mul, ← hsq h.involutive]
      exact h.crosscap_sq
  · rintro ⟨h, hc⟩
    refine ⟨⟨⟩, hc.involutive, ?_, ?_⟩
    · rw [← cancel_epi (λ_ X).inv]
      simpa only [mulBy, Category.assoc] using CrosscapLabel.mulBy_crosscap_map hc
    · rw [hsq hc.involutive, ← hc.sq]
      exact tensorHom_mul θ θ

/-- The state of `j + 1` crosscaps is the power of the crosscap element with exponent `j + 1`. -/
theorem crosscapState_succ (θ : 𝟙_ C ⟶ X) (j : ℕ) :
    letI := frobeniusObj X
    Frobenius.crosscapState θ (j + 1) = CrosscapLabel.crosscaps θ j := by
  let := frobeniusObj X
  induction j with
  | zero =>
    rw [Frobenius.crosscapState, tensorHom_mul, Frobenius.crosscapState, mulBy, MonObj.one_mul]
    simp [CrosscapLabel.crosscaps]
  | succ j ih =>
    rw [Frobenius.crosscapState, ih, tensorHom_mul]
    exact (CrosscapLabel.crosscaps_add 0 j).trans (by rw [Nat.zero_add])

/-- The states of the connected surfaces agree. -/
theorem surfaceState_eq (θ : 𝟙_ C ⟶ X) (t : CrosscapLabel) :
    letI := frobeniusObj X
    CrosscapLabel.state θ t = Frobenius.surfaceState θ (ClosedSurface.crosscapLabelEquiv t) := by
  cases t with
  | orientable g => exact genusState_eq X g
  | nonorientable j => exact (crosscapState_succ θ j).symm

end Published3.Links.FrobeniusCrosscap
