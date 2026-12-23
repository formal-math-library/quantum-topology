/-
The level classes of the reflected diagram.
-/
import Canon.Lemmas.Grid.UnitIteration
import Canon.Lemmas.Grid.UnitLevelClass
import Canon.Lemmas.Grid.UnitMirror

/-!
# Level classes of the mirror image

The reflection of a diagram of a knot in a vertical line takes the least weight `ν` with a level
class to `-ν`: with all variables equal to one it dualises the complex, and the least level of a
class and the least level of all classes differ there by the same amount for every diagram of the
grid number.

## Main results

* `Grid.Diagram.hasLevelClass_reflectCols_iff`.
-/

open Finset Homology GridConcordance

namespace Grid.Diagram

/-- **The level classes of the reflected diagram**: one at `-s` exactly if the diagram has none
below `s`. -/
theorem hasLevelClass_reflectCols_iff {m : ℕ} (G : Diagram (m + 2))
    (hG : ∀ i j, G.comp i = G.comp j) (μ ν : Fin (m + 2)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2)
    (s : ℝ) :
    (reflectCols G).HasLevelClass ν t (-s) ↔ ∀ s', s' < s → ¬ G.HasLevelClass μ t s' := by
  have hG' : ∀ i j, (reflectCols G).comp i = (reflectCols G).comp j := fun i j =>
    (reflectCols_comp_eq_iff G).2 (hG _ _)
  have hdd : ∀ H : Diagram (m + 2), H.differential (ZMod 2) (fun _ => 1) ∘ₗ
      H.differential (ZMod 2) (fun _ => 1) = 0 := fun H =>
    LinearMap.ext H.differential_differential_two
  set c : ℝ := (((m + 2 : ℕ) : ℝ) - 1) * ((1 - t) / 2) with hc
  have h1 := (reflectCols G).hasClassBelowLevel_univ_iff ht (hdd _) hG' ν (c - (s + max 0 c))
  rw [show c - (s + max 0 c) - min 0 c = -s by linarith [max_add_min 0 c],
    ← (reflectCols G).hasLevelClass_iff_hasClassBelowLevel ν t] at h1
  rw [← h1, G.hasClassBelowLevel_reflectCols_iff (by omega) hG t]
  simp only [G.spannedBelowLevel_univ_iff ht (hdd _) hG μ, ← hc,
    G.spannedBelowLevel_singleton_iff μ, ← G.hasLevelClass_iff_hasClassBelowLevel μ t]
  exact ⟨fun h s' hs => by simpa using h (s' + max 0 c) (by linarith),
    fun h s' hs => h _ (by linarith)⟩

end Grid.Diagram
