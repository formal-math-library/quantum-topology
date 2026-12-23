/-
Perturbations on the ends of a four-orbifold which are functions of the slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CarriedTerms

/-!
# Weights on the ends

A perturbation of the equation on a four-orbifold with ends may live on the ends and depend on the
slices of the connection only.  Then it is given by functions of connections on the slices, which
also give perturbations on other orbifolds with the same ends.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsWeight W τ q R R'`: the perturbation `q` is
  given by the functions `τ` between the times `R` and `R'`.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The perturbation `q` lives on the ends `W` between the times `R` and `R'`.  On the slice at the
time `t` of the end `k` it is the function `τ k t` of the slice of the connection. -/
structure IsWeight (W : F.Ends N ε)
    (τ : ∀ k, ℝ → ((N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →
      (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (q : Perturbation F) (R R' : ℝ) : Prop where
  apply_map {A : M → FormSpace} (hA : F.IsConnection A) (k : κ) {t : ℝ} (ht : 0 < ε k * t)
    (y : (N k).Slice) :
    q.toFun A ((W.endAt k).map (t, y)) = liftForm (τ k t ((W.toEnd k).slice A t) y)
  pos : 0 < R
  mem_Icc {x : M} : x ∈ q.support → W.time x ∈ Icc R R'
  isWithin : q.IsWithin {x | R ≤ W.time x}
  isLocalOver : q.IsLocalOver W.time
  hasCompactDomain : q.HasCompactDomain

end FurtherProofs.Orbifold.QuaternionBundle.Ends
