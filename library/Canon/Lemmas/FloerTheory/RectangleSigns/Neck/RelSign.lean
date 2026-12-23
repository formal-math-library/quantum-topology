/-
Borders of two pieces patched along a long neck.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.PatchUniform
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.NearPatching
import Canon.Lemmas.FloerTheory.RectangleSigns.Setting

/-!
# Borders pushed to a long neck

The vectors of borders of two pieces, inserted at the neck, and their forms, after restriction,
are a border of the glued strip in its Banach spaces.  Patched from pieces with bounded inverses
it frames, with a bound on the inverse that depends on the pieces alone.

## Main definitions

* `FloerTheory.RectangleSigns.pushBorder`: the border of a piece on the whole.

## Main results

* `FloerTheory.RectangleSigns.isBorderBlock_pushBorder`: a block of borders.
* `FloerTheory.RectangleSigns.isFraming_pushBorder_append`: the framing.
-/

open MeasureTheory Set Filter Topology SingularInstanton FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Orientation
open FarFloer.Signs (Patching IsLeadMap)
open scoped ENNReal Matrix

noncomputable section

namespace FloerTheory.RectangleSigns

section Push

variable {X W Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The border with vectors `e` and forms `ℓ` of a piece, inserted in the whole and read there
after restriction. -/
def pushBorder (cut : Y →L[ℝ] E) (res : W →L[ℝ] X) {m n : ℕ} (e : Fin m → Y)
    (ℓ : Fin n → X →L[ℝ] ℝ) (M : Matrix (Fin n) (Fin m) ℝ) : Border W E :=
  ⟨m, n, fun j => cut (e j), fun w i => ℓ i (res w), M⟩

variable {X' Y' U₁ T₁ : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup T₁]
  [Module ℝ T₁] {U0₁ : Submodule ℝ U₁} {T0₁ : Submodule ℝ T₁} {Q0₁ : Set (U₁ → ℝ)}
  {R₁ : Realisation U0₁ T0₁ Q0₁ X Y}

/-- A block between Banach spaces is a block of borders. -/
theorem isBorderBlock_pushBorder {P : Patching X X' W Y Y' E} {m n : ℕ} {ψ : Fin m → T₁}
    (hψ : ∀ j, ψ j ∈ T0₁) {ℓ : Fin n → X →L[ℝ] ℝ} {δ : ℝ}
    (h : P.IsBlock (fun j => R₁.tgt ⟨ψ j, hψ j⟩) ℓ (fun j => P.cutE (R₁.tgt ⟨ψ j, hψ j⟩))
      (fun i => (ℓ i).comp P.resW) δ) :
    P.IsBorderBlock R₁ (banachRealisation W E) ψ ℓ (fun j => P.cutE (R₁.tgt ⟨ψ j, hψ j⟩))
      (fun w i => ℓ i (P.resW w)) (fun i => (ℓ i).comp P.resW) δ :=
  ⟨hψ, fun _ => trivial, fun i => ⟨(ℓ i).comp P.resW, rfl⟩, fun _ _ => rfl, h⟩

/-- Patched blocks of bordered pieces with bounded inverses frame the whole, with a bound on the
inverse from the pieces. -/
theorem isFraming_pushBorder_append [CompleteSpace W] [CompleteSpace E]
    {P : Patching X X' W Y Y' E} {L : W →L[ℝ] E} {L₁ : X →L[ℝ] Y} {L₂ : X' →L[ℝ] Y'} {c η δ : ℝ}
    (hP : P.IsPatched L L₁ L₂ c η) (hL : L.IsFredholm) {m n m' n' : ℕ} {e : Fin m → Y}
    {e' : Fin m' → Y'} {ℓ : Fin n → X →L[ℝ] ℝ} {ℓ' : Fin n' → X' →L[ℝ] ℝ}
    (hb : P.IsBlock e ℓ (fun j => P.cutE (e j)) (fun i => (ℓ i).comp P.resW) δ)
    (hb' : P.swap.IsBlock e' ℓ' (fun j => P.cutE' (e' j)) (fun i => (ℓ' i).comp P.resW') δ)
    {M : Matrix (Fin n) (Fin m) ℝ} {M' : Matrix (Fin n') (Fin m') ℝ}
    (a : (X × (Fin m → ℝ)) ≃L[ℝ] Y × (Fin n → ℝ))
    (a' : (X' × (Fin m' → ℝ)) ≃L[ℝ] Y' × (Fin n' → ℝ))
    (ha : ∀ x, a x = bordered L₁ e ℓ M x) (ha' : ∀ x, a' x = bordered L₂ e' ℓ' M' x) {M₀ : ℝ}
    (haM : ‖a.symm.toContinuousLinearMap‖ ≤ M₀) (haM' : ‖a'.symm.toContinuousLinearMap‖ ≤ M₀)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hsmall : 2 * c * M₀ * (η + (m + m') * δ) ≤ 1 / 2) :
    let G := (pushBorder P.cutE P.resW e ℓ M).append (pushBorder P.cutE' P.resW' e' ℓ' M')
    G.IsFraming L ⊤ ⊤ (boundedForms W) ∧
      ∃ A : (W × (Fin (m + m') → ℝ)) ≃L[ℝ] E × (Fin (n + n') → ℝ),
        (∀ x, A x = bordered L (Fin.append (fun j => P.cutE (e j)) fun j => P.cutE' (e' j))
          (Fin.append (fun i => (ℓ i).comp P.resW) fun i => (ℓ' i).comp P.resW') G.M x) ∧
        ‖A.symm.toContinuousLinearMap‖ ≤ 4 * c * c * M₀ := by
  intro G
  have hMG : ∀ p p', G.M *ᵥ Fin.append p p' = Fin.append (M *ᵥ p) (M' *ᵥ p') := fun p p' => by
    obtain ⟨_, _, h⟩ := FarFloer.Signs.append_mulVec (pushBorder P.cutE P.resW e ℓ M)
      (pushBorder P.cutE' P.resW' e' ℓ' M') p p'
    exact h
  exact ⟨Patching.isFraming_append (banachRealisation W E) (banachRealisation_realises L) hL hP
    (pushBorder P.cutE P.resW e ℓ M) (pushBorder P.cutE' P.resW' e' ℓ' M') (fun _ => trivial)
    (fun _ => trivial) (fun i => ⟨(ℓ i).comp P.resW, rfl⟩)
    (fun i => ⟨(ℓ' i).comp P.resW', rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) hb hb' a a' ha ha'
    haM haM' hη hδ hsmall,
    Patching.exists_inverse (MG := G.M) hP hb hb' hMG a a' ha ha' haM haM' hη hδ hsmall⟩

end Push

end FloerTheory.RectangleSigns
