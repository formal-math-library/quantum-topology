/-
Coherent signs for a term of order zero over a slice and two complex linear terms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CoherentLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultParts
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SmallShifts

/-!
# Coherent signs for the operators at an end

The linearised equation at an end of a four-orbifold has the extended Hessian of a connection as its
limit.  Its complex linear part and the operator `∂̄ + ∂̄*` are complex linear.  After every small
shift all three are limits of isomorphisms over the cylinder, and so they have coherent signs.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.UnitForm.eventually_exists_areCoherentSigns`
-/

open scoped Manifold Topology
open Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.SliceDatum

/-- **Coherent signs** for a term, its complex linear part and the operator `∂̄ + ∂̄*` after a small
shift. -/
theorem UnitForm.eventually_exists_areCoherentSigns {N : SliceDatum (𝓡 3)} (v : N.UnitForm)
    (β β' : N.ZeroTerm) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ σ, AreCoherentSigns v
      (fun s : Fin 3 => ![β, v.complexPart β, v.dolbeaultPart β'] s - ε • .id ℝ _) {1, 2} σ := by
  filter_upwards [eventually_isInvertible_line_sub_smul β,
    eventually_isInvertible_line_sub_smul (v.complexPart β),
    eventually_isInvertible_line_sub_smul (v.dolbeaultPart β')] with ε h1 h2 h3
  refine exists_areCoherentSigns (fun s => ?_) (fun s hs => ?_) ⟨1, .inl rfl⟩
  · fin_cases s
    exacts [h1, h2, h3]
  · rcases hs with rfl | rfl
    exacts [QuaternionBundle.Cobordism.line_sub_comp_jetStructure v β ε,
      QuaternionBundle.Cobordism.line_sub_comp_jetStructure v _ ε]

end FurtherProofs.Orbifold.SliceDatum
