/-
Belonging to the same chord diagram is an equivalence relation.
-/
import Canon.Published2.ChordWord
import Mathlib.Algebra.Group.End

/-!
# Families of words of the same chord diagram

## Main result

* `Published2.ChordWord.Equivalent.equivalence`: belonging to the same chord diagram is an
  equivalence relation on the families of words.
-/

namespace Published2.ChordWord

/-- Belonging to the same chord diagram is an equivalence relation on the families of words. -/
theorem Equivalent.equivalence {L C α : Type*} [Fintype L] [Fintype C] [DecidableEq α] :
    Equivalence (Equivalent (L := L) (C := C) (α := α)) where
  refl w := ⟨1, fun l => by simp, fun c => by simp [List.IsRotated.refl]⟩
  symm := by
    rintro w v ⟨σ, hl, hc⟩
    refine ⟨σ⁻¹, fun l => by simp [← hl l], fun c => ?_⟩
    simpa using (hc c).symm.map (σ⁻¹ : Equiv.Perm α)
  trans := by
    rintro u v w ⟨σ, hl, hc⟩ ⟨τ, hl', hc'⟩
    refine ⟨τ * σ, fun l => by simp [← hl' l, ← hl l], fun c => ?_⟩
    simpa using ((hc c).map τ).trans (hc' c)

end Published2.ChordWord
