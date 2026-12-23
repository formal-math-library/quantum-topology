/-
The rotation of the values of the deformation operator is smooth.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedDeformation

/-!
# The rotation of the values of the deformation operator is smooth

* `FurtherProofs.PropertyP.contMDiffAt_valueTurn`: its entries are polynomials in those of the
  frame.
-/

open scoped ContDiff Quaternion
open Set Manifold

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {hf : IsLocalFrameOn I E ∞ f univ} {A : Fin 4 → M → ℍ[ℝ]} {u w : M → FormSpace} {x : M}

omit [IsManifold I ∞ M] in
/-- The rotation of the values is smooth. -/
theorem contMDiffAt_valueTurn {S : M → Matrix (Fin 4) (Fin 4) ℝ}
    (hS : ∀ i k, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => S y i k) x) (i k : Fin 4) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => valueTurn (S y) i k) x := by
  have h (i j k l) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => minor (S y i) (S y j) k l) x :=
    ((hS i k).mul (hS j l)).sub ((hS i l).mul (hS j k))
  refine Fin.cases contMDiffAt_const (fun i => ?_) i
  refine Fin.cases contMDiffAt_const (fun j => ?_) k
  exact (h 0 i.succ 0 j.succ).add (h 0 i.succ (j + 1).succ (j + 2).succ)

end FurtherProofs.PropertyP
