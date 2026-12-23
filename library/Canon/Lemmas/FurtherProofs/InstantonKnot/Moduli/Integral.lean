/-
Integrals of forms over the solutions with given limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.EndActions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Dimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Volume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.BasicForm

/-!
# Integrals over the solutions with given limits

A form of degree `k` on the connections is integrated over the solutions with given limits at which
the equation has the index `k`.  For a form on the connections over a slice the integrals over the
trajectories, restricted to the time `0`, are a matrix.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsIntegrand S Ω Ω'`: forms which can be integrated
  over the connections in `S`, and their derivatives.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.integral o Ω`: the integral of `Ω` over the
  solutions with given limits.
* `FurtherProofs.InstantonKnot.SliceDatum.integral o Ω s t`: the integral over the trajectories.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Function Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

section Integrand

variable {n k : ℕ} {T : MetricFrame I M n}

/-- All connections near `A` on a compact set belong to `𝒟`. -/
def QuaternionBundle.IsNeighbourhood (F : QuaternionBundle T)
    (𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  ∃ K, IsCompact K ∧ ∃ (m : ℕ) (δ : ℝ≥0∞), 0 < δ ∧ ∀ B, F.IsConnection B →
    (∀ x ∈ K, F.forms.orderSize m (B - A) x ≤ δ) → B ∈ 𝒟

/-- Near the connections in `S` the form `Ω` is smooth, and `Ω'` is its derivative.  Both are basic
and see only a compact set. -/
structure QuaternionBundle.IsIntegrand (F : QuaternionBundle T)
    (S : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]))
    (Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k)
    (Ω' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) (k + 1)) : Prop where
  exists_isExtDeriv : ∃ 𝒟, F.forms.IsExtDeriv 𝒟 Ω Ω' ∧ F.IsBasic 𝒟 Ω ∧ F.IsBasic 𝒟 Ω' ∧
    ∀ A ∈ S, F.IsNeighbourhood 𝒟 A
  exists_isCompact : ∃ K, IsCompact K ∧ Ω.SeesOnly K ∧ Ω'.SeesOnly K

end Integrand

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

namespace QuaternionBundle.Ends

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

section Integral

variable [BoundarylessManifold I M] [T2Space M]

/-- The solutions of the equation with the perturbation `P` which have limits at the ends. -/
def solutions (W : F.Ends N ε) (P : Perturbation F) : Set (M → FormSpace) :=
  {A | ∃ x, ((), A) ∈ P.problem.solutions {z | z.2 ∈ W.withLimits x}}

variable {W : F.Ends N ε} {P : Perturbation F}

instance (x : ∀ k, (N k).CriticalClass) (d : ℤ) :
    P.problem.IsInvariant (W.ofDimension P.problem x d) where
  mem_solutions {z _} hz hA h := by
    have hP := (P.family Unit).isGaugeInvariant_problem
      (F.theory.isCondition_of_contDiff (contDiff_const (c := ())))
    obtain ⟨A₀, R, hA₀, h0, hR⟩ := hz.2.1
    exact ⟨((hP.isInvariant (K := univ) fun _ _ _ _ => _root_.trivial).mem_solutions
      ⟨hz.1, _root_.trivial⟩ hA h).1, ⟨A₀, R, hA₀, h0.of_isGaugeEquivalent h, hR⟩,
        hz.2.2.of_isGaugeEquivalent hP hz.1.isField hA h⟩

/-- **The integral** of the form `Ω` over the solutions with the limits `x`. -/
def integral {x : ∀ k, (N k).CriticalClass} (o : (P.family Unit).Signs (W.withLimits x)) {k : ℕ}
    (Ω : SectionForm M FormSpace k) : ℂ :=
  (P.problem.integral (W.ofDimension P.problem x k) o.sgn (Ω.onPairs Unit) : ℝ)

end Integral

end QuaternionBundle.Ends

/-- The integral of the form `Ω` over the trajectories from `s` to `t`, restricted to the time
`0`. -/
def SliceDatum.integral [J.Boundaryless] {N : SliceDatum J} (o : N.Signs) {k : ℕ}
    (Ω : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k) (s t : N.CriticalClass) : ℂ :=
  N.cylinder.integral (P := N.perturbation) (o (limits s t))
    (Ω.comap (QuaternionBundle.sliceForm id 0))

end FurtherProofs.InstantonKnot
