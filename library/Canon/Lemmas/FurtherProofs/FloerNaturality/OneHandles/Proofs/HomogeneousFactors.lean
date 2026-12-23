/-
The maps of a factorisation may be taken homogeneous.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.Algebra
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.Complements

/-!
# Degrees of factorisations

When the complexes are graded and the maps are homogeneous, the one-sided inverse in a factorisation
may be replaced by its part of the opposite degree.

## Main results

* `FurtherProofs.FloerNaturality.SplitsOff.exists_homogeneous_factor`: maps that split off an
  endomorphism.
* `FurtherProofs.FloerNaturality.IsComplement.exists_homogeneous_factor`: maps that complement
  one.
-/

open FloerAnalysis
open FloerTheory.ConjugationDegree HeegaardFloer.Involutive.LocalMap
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FurtherProofs.FloerNaturality

section Graded

variable {P Q L : Type*} {gr : P → ℤ} {gr' : Q → ℤ} {gr'' : L → ℤ}
  {U δ a : Module.End (ZMod 2) (P →₀ ZMod 2)} {V ε : Module.End (ZMod 2) (Q →₀ ZMod 2)}
  {W η : Module.End (ZMod 2) (L →₀ ZMod 2)} {f : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)}
  (hU : IsHomogeneous gr gr (-2) U) (hδ : IsHomogeneous gr gr (-1) δ)
  (hV : IsHomogeneous gr' gr' (-2) V) (hε : IsHomogeneous gr' gr' (-1) ε)
include hU hδ hV hε

/-- The parts of one degree of homotopic maps are homotopic. -/
theorem homotopic_degreePart {φ ψ : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)} (d : ℤ)
    (h : AreEquivariantlyHomotopic U δ V ε φ ψ) :
    AreEquivariantlyHomotopic U δ V ε (degreePart gr gr' d φ) (degreePart gr gr' d ψ) := by
  obtain ⟨hφ, hψ, H, hHU, hH⟩ := h
  refine ⟨isEquivariantChainMap_degreePart hU hV hδ hε d hφ,
    isEquivariantChainMap_degreePart hU hV hδ hε d hψ, degreePart gr gr' (d + 1) H, ?_, ?_⟩
  · rw [← degreePart_comp_right hU, ← degreePart_comp_left hV, hHU, add_comm]
  · rw [← degreePart_comp_right hδ, ← degreePart_comp_left hε, neg_add_cancel_comm_assoc,
      add_neg_cancel_right, ← degreePart_add, ← hH, degreePart_sub]

/-- **The factorisation with degrees**: for homogeneous maps the right inverse is homogeneous. -/
theorem SplitsOff.exists_homogeneous_factor (h : SplitsOff U δ a V ε f) {k l : ℤ}
    (hf : IsHomogeneous gr gr' k f) {g : (P →₀ ZMod 2) →ₗ[ZMod 2] (L →₀ ZMod 2)}
    (hg : IsEquivariantChainMap U δ W η g) (hg' : IsHomogeneous gr gr'' l g)
    (hW : IsHomogeneous gr'' gr'' (-2) W) (hη : IsHomogeneous gr'' gr'' (-1) η)
    (hga : AreEquivariantlyHomotopic U δ W η (g ∘ₗ a) 0) :
    ∃ e : (Q →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2), IsEquivariantChainMap V ε U δ e ∧
      IsHomogeneous gr' gr (-k) e ∧
      AreEquivariantlyHomotopic V ε V ε (f ∘ₗ e) LinearMap.id ∧
      AreEquivariantlyHomotopic U δ W η g ((g ∘ₗ e) ∘ₗ f) := by
  obtain ⟨e, he, h₁, h₂⟩ := h.exists_factor hg hga
  refine ⟨degreePart gr' gr (-k) e, isEquivariantChainMap_degreePart hV hU hε hδ (-k) he,
    isHomogeneous_degreePart e, ?_, ?_⟩
  · have := homotopic_degreePart_id hV hε h₁
    rwa [← neg_add_cancel k, degreePart_comp_left hf] at this
  · have := homotopic_degreePart (gr' := gr'') hU hδ hW hη l h₂
    rwa [degreePart_eq_self hg', LinearMap.comp_assoc, ← zero_add l, degreePart_comp_left hg',
      ← add_neg_cancel k, degreePart_comp_right hf, ← LinearMap.comp_assoc] at this

/-- **The factorisation on the other side with degrees**: for homogeneous maps the left inverse is
homogeneous. -/
theorem IsComplement.exists_homogeneous_factor {b : Module.End (ZMod 2) (Q →₀ ZMod 2)}
    (h : IsComplement U δ V ε b f) {k l : ℤ} (hf : IsHomogeneous gr gr' k f)
    {g : (L →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)} (hg : IsEquivariantChainMap W η V ε g)
    (hg' : IsHomogeneous gr'' gr' l g) (hW : IsHomogeneous gr'' gr'' (-2) W)
    (hη : IsHomogeneous gr'' gr'' (-1) η)
    (hgb : AreEquivariantlyHomotopic W η V ε (b ∘ₗ g) 0) :
    ∃ p : (Q →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2), IsEquivariantChainMap V ε U δ p ∧
      IsHomogeneous gr' gr (-k) p ∧
      AreEquivariantlyHomotopic U δ U δ (p ∘ₗ f) LinearMap.id ∧
      AreEquivariantlyHomotopic W η V ε g (f ∘ₗ (p ∘ₗ g)) := by
  obtain ⟨p, hp, h₁, h₂⟩ := h.exists_factor hg hgb
  refine ⟨degreePart gr' gr (-k) p, isEquivariantChainMap_degreePart hV hU hε hδ (-k) hp,
    isHomogeneous_degreePart p, ?_, ?_⟩
  · have := homotopic_degreePart_id hU hδ h₁
    rwa [← add_neg_cancel k, degreePart_comp_right hf] at this
  · have := homotopic_degreePart hW hη hV hε l h₂
    rwa [degreePart_eq_self hg', ← neg_add_cancel_right l k, degreePart_comp_left hf,
      degreePart_comp_right hg'] at this

end Graded

end FurtherProofs.FloerNaturality
