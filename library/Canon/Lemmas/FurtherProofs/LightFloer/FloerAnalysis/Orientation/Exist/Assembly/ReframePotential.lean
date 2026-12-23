/-
Lemmas of `ReframePotential`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.TimeFamily

/-!
# Potentials under changes of frame

The lemmas of `FloerAnalysis.Orientation.Exist.Assembly.ReframePotential`
that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.Orientation.IsTamedJoining.shift'`
-/

open scoped Manifold ContDiff Topology

open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {r q : StripRep d X} {c : ℝ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}

/-- A tamed joining moved in time is one. -/
theorem IsTamedJoining.shift' (h : IsTamedJoining Tα Tβ K T) (c : ℝ) :
    IsTamedJoining Tα Tβ (fun t => K (t - c)) (T + |c|) := by
  have h1 := le_abs_self c
  have h2 := neg_abs_le c
  refine ⟨fun t => h.tamed _, fun t ht => ?_, fun t ht => ?_, fun z =>
    (h.contDiffOn z).comp
      (f := fun a : ℝ × (ℝ × (Fin d → ℂ)) => (a.1 - c, a.2))
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
      fun a ha => ⟨mem_univ _, ha.2⟩⟩
  · rw [h.eq_bot (t - c) (by linarith), h.eq_bot (-(T + |c|) - c) (by linarith)]
  · rw [h.eq_top (t - c) (by linarith), h.eq_top (T + |c| - c) (by linarith)]

end FloerAnalysis.Orientation
