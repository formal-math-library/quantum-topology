/-
The end of the chain: a flat connection as a form constant along the fibre.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.FlatFrame
import Canon.Lemmas.Gauge.SeifertFlow.Value

/-!
# The flat connection at the end of the chain

The frame of a flat connection of the class `(m, v)` makes it a form constant along the fibre for
the pairs `(u i + m, -u i)`.

## Main results

* `Gauge.SeifertFlow.exists_isFibreConstant_flat`: the frame and the form.
-/

open Set Manifold3.SeifertBlocks
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- **The flat connection as a configuration.** A flat connection of the class `d`,
`d.2 = 2 u + d.1`, reads in a frame of the pairs `(u + d.1, -u)` as constant along the fibre with
the fibre components `d.1 / 2`. -/
theorem exists_isFibreConstant_flat (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 1 ≤ β i)
    {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    {d : ℕ × (Fin 3 → ℕ)} {u : Fin 3 → ℕ} (hu : ∀ i, d.2 i = 2 * u i + d.1)
    (hd : B.HasFibreData A d) :
    ∃ (G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ) (D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      IsPantsFrame α β a b (lineInt α fun i => ((u i : ℤ) + d.1, -(u i : ℤ))) G ∧
      IsFibreConstant α β (lineInt α fun i => ((u i : ℤ) + d.1, -(u i : ℤ)))
        (fun _ => (d.1 : ℝ) / 2) D ∧
      HasReading B G D (connectionMatrixForm A).1 := by
  obtain ⟨m, v⟩ := d
  obtain rfl : v = fun i => 2 * u i + m := funext hu
  obtain ⟨G, D, hG, hD, hinv, hfib, hskew, hcusp, hread⟩ := exists_flatFrame B hβ hA hd
  have hn : (fun i => ![-((u i : ℤ) + m) * α i, u i * α i]) =
      lineInt α fun i => ((u i : ℤ) + m, -(u i : ℤ)) := by
    funext i j
    fin_cases j <;> simp [lineInt]
    ring
  rw [hn] at hG hcusp
  exact ⟨G, D, hG, ⟨hD, fun φ ψ z hz => (hinv φ z hz).trans (hinv ψ z hz).symm, hskew, hfib, hcusp⟩,
    hread⟩

end Gauge.SeifertFlow

end
