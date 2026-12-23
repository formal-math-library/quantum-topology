import Canon.CharacterVariety.LoopTraceFunction
import Canon.Lemmas.Links2.Proofs.Topology.LoopRepresents
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Transport

/-!
# The trace of a representation round a closed curve

`Canon.Skein.loopTrace ρ c` is the trace of the transport of a representation `ρ` of the fundamental
group in `SL₂` once round a curve `c` on the real line of period one.  For complex matrices it is
the value at `ρ` of the official trace function of the closed curve,
`CharacterVariety.loopTraceFunction`.  Over any commutative ring it is the value of the trace
function of each element of the fundamental group that the curve represents.

## Main results

* `Published2.Links.Skein.loopTrace_eq_traceFun`: the case of any commutative ring.
* `Published2.Links.Skein.loopTrace_eq_loopTraceFunction`: the case of the complex numbers.
-/

open scoped MatrixGroups

namespace Published2.Links.Skein

variable {M : Type*} [TopologicalSpace M] [PathConnectedSpace M] {x₀ : M} {c : C(ℝ, M)}
  {γ : C(Circle, M)}

/-- The trace of the transport once round a curve of period one is the trace of the image of each
element of the fundamental group that the curve represents, as a map from the circle. -/
theorem loopTrace_eq_traceFun {R : Type*} [CommRing R] (ρ : FundamentalGroup M x₀ →* SL(2, R))
    (hγ : ∀ s : ℝ, γ (Circle.exp (2 * Real.pi * s)) = c s) {g : FundamentalGroup M x₀}
    (hg : FundamentalGroup.RepresentsLoop g γ) :
    Canon.Skein.loopTrace ρ c =
      CharacterVariety.traceFun Matrix.SpecialLinearGroup.coeMonoidHom g ρ :=
  (Canon.Skein.trace_eq_loopTrace ((Topology.loopRepresents_iff_representsLoop hγ).2 hg)).symm

/-- The trace of the transport of a complex representation once round a curve of period one is the
value of the official trace function of this closed curve, as a map from the circle. -/
theorem loopTrace_eq_loopTraceFunction (ρ : FundamentalGroup M x₀ →* SL(2, ℂ))
    (hγ : ∀ s : ℝ, γ (Circle.exp (2 * Real.pi * s)) = c s) :
    Canon.Skein.loopTrace ρ c = CharacterVariety.loopTraceFunction x₀ γ ρ :=
  loopTrace_eq_traceFun ρ hγ ⟨PathConnectedSpace.somePath x₀ (γ 1), MulEquiv.apply_symm_apply _ _⟩

end Published2.Links.Skein
