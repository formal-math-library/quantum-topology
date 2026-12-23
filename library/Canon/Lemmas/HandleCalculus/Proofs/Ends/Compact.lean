/-
Closed manifolds as manifolds with standard ends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Defs

/-!
# Closed manifolds have empty ends

A compact manifold has standard ends for the zero height and field, and for any ends all
functions are tame, all fields and cuts standard.  So what is proved for standard ends holds for
closed manifolds.

## Main definitions

* `HandleCalculus.Ends.ofCompact`: the empty ends of a compact manifold.

## Main results

* `HandleCalculus.Ends.isMorse_of_compact`, `isGradient_of_compact`, `isStdCut_of_compact`.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M]

/-- The empty ends of a compact manifold. -/
def ofCompact : Ends n M where
  height := fun _ => 0
  field := fun _ => 0
  flow := fun _ x => x
  contMDiff_height := contMDiff_const
  contMDiff_field := Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 n) (M := M))
  isFlow :=
    { contMDiff := contMDiff_snd
      map_zero := fun _ => rfl
      map_add := fun _ _ _ => rfl
      isIntegralCurve := fun x => isMIntegralCurve_const (x := x) rfl }
  tendsto_abs := by rw [cocompact_eq_bot]; exact tendsto_bot
  pos := by simp [cocompact_eq_bot]

variable {E : Ends n M} {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)}

/-- A Morse function on a compact manifold is tame. -/
theorem isMorse_of_compact (hf : IsMorseFunction (𝓡 n) f) : E.IsMorse f :=
  ⟨hf, by constructor <;> simp [top, bot, cocompact_eq_bot]⟩

/-- A pseudo-gradient on a compact manifold is standard. -/
theorem isGradient_of_compact (hX : IsPseudoGradient f X) : E.IsGradient f X :=
  ⟨hX, by simp [IsStdField, cocompact_eq_bot]⟩

/-- Every cut of a compact manifold is standard. -/
theorem isStdCut_of_compact (h : M → ℝ) : E.IsStdCut h := by
  constructor <;> simp [top, bot, cocompact_eq_bot]

end Ends

end HandleCalculus

end
