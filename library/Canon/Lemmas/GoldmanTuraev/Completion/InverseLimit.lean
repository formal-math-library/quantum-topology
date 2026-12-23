import Canon.GoldmanTuraev.Completion
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# The completion for a filtration as an inverse limit

* `GoldmanTuraev.mem_filtrationCompletion_iff`: for a decreasing family of submodules the completion
  is the inverse limit of the quotients.
* `GoldmanTuraev.filtrationCompletion_pow_smul`: for the powers of an ideal it is the adic
  completion of Mathlib.
-/

namespace GoldmanTuraev

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {F : ℕ → Submodule R M}

/-- **The completion is an inverse limit.** For a decreasing family `F` the completion consists of
the families `s` of residues in the modules `M ⧸ F m` that the projections `M ⧸ F n → M ⧸ F m`
respect. -/
theorem mem_filtrationCompletion_iff (hF : Antitone F) {s : (m : ℕ) → M ⧸ F m} :
    s ∈ filtrationCompletion F ↔ ∀ ⦃m n⦄ (h : m ≤ n), Submodule.factor (hF h) (s n) = s m := by
  refine ⟨fun hs m n h => ?_, fun hs m n => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := hs m n
    rw [← ha, ← ha']
    rfl
  · obtain ⟨a, ha⟩ := (F (max m n)).mkQ_surjective (s (max m n))
    refine ⟨a, ?_, ?_⟩
    · rw [← hs (le_max_left m n), ← ha]
      rfl
    · rw [← hs (le_max_right m n), ← ha]
      rfl

end Ring

/-- For the powers of an ideal the completion is the adic completion. -/
theorem filtrationCompletion_pow_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) :
    filtrationCompletion (fun n => (I ^ n • ⊤ : Submodule R M)) = AdicCompletion.submodule I M :=
  Submodule.ext fun _ => mem_filtrationCompletion_iff fun _ _ h =>
    Submodule.smul_mono_left (Ideal.pow_le_pow_right h)

end GoldmanTuraev
