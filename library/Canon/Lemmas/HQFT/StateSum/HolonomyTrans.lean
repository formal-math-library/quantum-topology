/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Holonomy

/-!
# Transitivity of having the same holonomy

Having the same holonomy relative to a set (`HQFT.StateSum.SameHolonomy`) is transitive.
-/

noncomputable section

namespace HQFT.StateSum

namespace SameHolonomy

variable {X : Type*} [TopologicalSpace X] {M : Type*} [TopologicalSpace M] {A : Set M}
  {g g' g'' : C(M, X)}

/-- The composite of two null-homotopic closed paths is null-homotopic. -/
theorem homotopic_cast_trans_refl {a b b' : X} (c : Path a b) (c' : Path b b') (h : b = a)
    (h' : b' = b) (hc : (c.cast rfl h.symm).Homotopic (Path.refl a))
    (hc' : (c'.cast rfl h'.symm).Homotopic (Path.refl b)) :
    ((c.trans c').cast rfl (h'.trans h).symm).Homotopic (Path.refl a) := by
  subst h h'
  rw [Path.cast_rfl_rfl] at hc hc' ⊢
  exact (hc.hcomp hc').trans (by simpa using Path.Homotopic.refl _)

/-- Having the same holonomy relative to a set is transitive. -/
protected theorem trans (h : SameHolonomy A g g') (h' : SameHolonomy A g' g'') :
    SameHolonomy A g g'' := by
  obtain ⟨δ, hA, hδ⟩ := h
  obtain ⟨δ', hA', hδ'⟩ := h'
  refine ⟨fun m => (δ m).trans (δ' m), fun m hm => ?_, fun a b p => ?_⟩
  · obtain ⟨h, hm₁⟩ := hA m hm
    obtain ⟨h', hm₂⟩ := hA' m hm
    exact ⟨h'.trans h, homotopic_cast_trans_refl (δ m) (δ' m) h h' hm₁ hm₂⟩
  · have h₁ := Path.Homotopic.Quotient.eq.2 (hδ a b p)
    have h₂ := Path.Homotopic.Quotient.eq.2 (hδ' a b p)
    refine Path.Homotopic.Quotient.eq.1 ?_
    simp only [Path.Homotopic.Quotient.mk_trans] at h₁ h₂ ⊢
    rw [← Path.Homotopic.Quotient.trans_assoc, h₁, Path.Homotopic.Quotient.trans_assoc, h₂,
      Path.Homotopic.Quotient.trans_assoc]

end SameHolonomy

end HQFT.StateSum

end
