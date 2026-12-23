/-
The framed vertex at the weights of a fixed point of a torus-knot brane.
-/
import Canon.Lemmas.Homfly.FangZong.AmplitudeSpecialisation
import Canon.Lemmas.Homfly.FangZong.VertexWeights
import Canon.Lemmas.TopologicalVertex.HodgeSide.Transfer
import Canon.Lemmas.TopologicalVertex.OneLeg.ChernVanishing
import Canon.Lemmas.TopologicalVertex.OneLeg.FirstLeg

/-!
# The framed vertex at rational weights

On one leg the Hodge amplitude is the framed amplitude for complex framings, hence on three legs
for generic weights of sum zero, hence by specialisation at the rational weights of the two fixed
points, away from the poles of the two-pointed vertices.

## Main results

* `GromovWitten.TorusKnotBrane.hodgeAmplitude_eq_markingAmplitude`: the equality.
-/

noncomputable section

open Homfly.TorusKnot TopologicalVertex.HodgeSide TopologicalVertex.Continuation

namespace GromovWitten.TorusKnotBrane

variable {P Q : ℕ}

/-- **The framed vertex at a fixed point**, away from the poles of the two-pointed vertices. -/
theorem hodgeAmplitude_eq_markingAmplitude (hP : 0 < P) (hQ : 0 < Q) (α : Fin 2)
    {L : Multiset (Fin 3 × ℕ)} (hL : ∀ p ∈ L, 0 < p.2)
    (hpole : ∀ p ∈ L, ∀ q ∈ L, flagParameter (tangentWeights P Q α) p +
      flagParameter (tangentWeights P Q α) q ≠ 0) :
    hodgeAmplitude (tangentWeights P Q α) L = markingAmplitude
      (fun i => tangentWeights P Q α (i + 1) / tangentWeights P Q α i) L := by
  set w := tangentWeights P Q α
  have hw : ∀ i, w i ≠ 0 := tangentWeights_ne_zero hP hQ α
  have hs : w 0 + w 1 + w 2 = 0 := sum_tangentWeights α
  refine hodgeAmplitude_eq_markingAmplitude_of_movedWeights hw hL hpole
    (hodgeAmplitude_eq_markingAmplitude_of_complex (T := {f : ℂ | f ≠ 0 ∧ f ≠ -1}) ?_
      (fun f hf L hL => TopologicalVertex.OneLeg.hodgeAmplitude_eq_markingAmplitude_firstLeg
        (fun g i d hi => hodgeNumber_X_eq_zero hi d) hf.1 hf.2 hL)
      (fun i => movedWeights_ne_zero (hw i)) (sum_movedWeights hs) (movedWeights_ratio_ne hw hs) hL)
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective
    (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ)) fun a b h => by simpa using h)
  rintro _ ⟨n, rfl⟩
  refine ⟨Nat.cast_ne_zero.2 n.succ_ne_zero, fun e => ?_⟩
  have := congrArg Complex.re e
  simp at this
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

end GromovWitten.TorusKnotBrane

end
