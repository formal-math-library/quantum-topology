/-
Regular equations over a four-manifold with ends whose trajectories are counted.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Breaks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.IntegrandSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Fields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn

/-!
# Counted trajectories on the ends

Closed forms on the slices of the ends of a four-manifold have matrices, their integrals over the
trajectories.  Products with these forms at late times are integrals on which the matrices act.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceDatum.IsCounted`: signs and numbers of trajectories.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsCounted`: regular data with signs.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasLimits`: products at late times.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- The signs `o` on the cylinder over `N` are invariant, and `n` are the numbers of trajectories
with these signs.  Smooth functions tell the critical classes apart. -/
structure SliceDatum.IsCounted (N : SliceDatum J) (o : N.Signs)
    (n : N.CriticalClass → N.CriticalClass → ℂ) : Prop extends SliceDatum.IsCount o n where
  isSmoothTerm : N.perturbation.IsSmoothTerm
  isInvariant (s t : N.CriticalClass) : (o (limits s t)).IsInvariant
  apply_self (s : N.CriticalClass) : n s s = 0
  exists_isClock (s : N.CriticalClass) : ∃ S, N.IsClock S s ∧ S.IsSmoothTerm

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The equation with the perturbation `P` is regular up to the dimension `m`, and the signs `o` are
coherent with the signs `o₀` on the cylinders over the ends. -/
structure IsCounted (W : F.Ends N ε) (P : Perturbation F) (m : ℕ) (r : κ → ℕ)
    (d : ∀ e, (N e).CriticalClass → ZMod 2) (o₀ : ∀ e, (N e).Signs)
    (o : ∀ x, (P.family Unit).Signs (W.withLimits x)) : Prop where
  isRegularUpTo : W.IsRegularUpTo P m
  isSmoothTerm : P.IsSmoothTerm
  isCoherent : W.IsCoherent r d o₀ (P.family Unit) o
  exists_time_pos (U : Set M) : IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y

/-- Products with forms on late slices of an end have limits: the integral of `Ω` over the solutions
on which the matrix of the form on the slices acts, up to a factor which depends on the degrees. -/
def HasLimits (W : F.Ends N ε) (P : Perturbation F) (m : ℕ) (r : κ → ℕ)
    (d : ∀ e, (N e).CriticalClass → ZMod 2) (o₀ : ∀ e, (N e).Signs)
    (o : ∀ x, (P.family Unit).Signs (W.withLimits x)) : Prop :=
  ∀ k l : ℕ, k + l ≤ m → ∃ c : ℂ, c ≠ 0 ∧ ∀ {Ω : SectionForm M FormSpace k} {Ω'},
    F.IsIntegrand (W.solutions P) Ω Ω' → ∀ (e : κ)
    {Ψ : SectionForm (N e).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) l} {Ψ'},
    (N e).bundle.forms.IsExtDeriv (N e).bundle.irreducibles Ψ Ψ' →
    (N e).bundle.IsBasic (N e).bundle.irreducibles Ψ →
    (N e).bundle.IsBasic (N e).bundle.irreducibles Ψ' → ∀ x,
    Tendsto (fun t : ℝ => W.integral (o x) (Ω.wedge
      (Ψ.comap (sliceForm (W.endAt e).map (ε e * t))))) atTop
        (𝓝 (c * ((if ε e = 1 then (-1) ^ (k * l) else 1) * W.act r d e
          (SliceDatum.integral (o₀ e) Ψ) (fun y => W.integral (o y) Ω) x)))

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
