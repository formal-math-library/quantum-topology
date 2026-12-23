/-
The linearised operators of paths of singular connections on the weighted spaces.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.TransitionOperator
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedSpaces

/-!
# Linearised operators on the weighted spaces

The linearised operator of a path of singular connections, deformed to its complex linear part, acts
on sections over `ℝ × S³` with a weight.  Over an orbifold it is an operator `d/dt + D₀ + c t`.

## Main results

* `FurtherProofs.Orbifold.WeightedSpaces.IsReadBy.isLine_transitionOperator`.
-/

open scoped Manifold Quaternion BoundedContinuousFunction
open SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold.WeightedSpaces.IsReadBy

set_option maxSynthPendingDepth 3

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]}
  {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ} {v : N.UnitForm} {𝒮 : WeightedSpaces N V G}

/-- **The linearised operators of paths of connections**, deformed to their complex linear parts. -/
theorem isLine_transitionOperator [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)]
    (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r) (hf : IsTermOf V R r G A₀ f N.term)
    (hw : ∀ a, SmoothOn (w a) V) (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
    {B : ℝ → Form} (hB : ∀ t, B t ∈ configurationSpace V G A₀)
    (hc : N.bundle.IsConnectionPath fun t => toForm V R r N.bundle (B t - A₀)) {s : ℝ → ℝ}
    (hs : Continuous s) {c : ℝ →ᵇ N.ZeroTerm} (h' : ∀ t, c t =
      (1 - s t) • N.term.limitTerm (hc.isConnection t) +
        s t • v.complexPart (N.term.limitTerm (hc.isConnection t))) :
    𝒮.IsLine (transitionOperator V G f w B s) c :=
  h𝒮.isLine h fun hA => h.isClosure_transitionOperator hf hw hv hA hB hc hs fun t =>
    congrArg (· - _) (h' t)

end FurtherProofs.Orbifold.WeightedSpaces.IsReadBy
