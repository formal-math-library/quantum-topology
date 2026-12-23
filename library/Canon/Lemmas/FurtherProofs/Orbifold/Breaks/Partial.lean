/-
Solutions on sequences of four-orbifolds up to late times on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Before
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Segment
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.InnerPart

/-!
# Solutions up to late times

The equations on a sequence of four-orbifolds with cylindrical ends are solved up to later and later
times on the ends, near which the solutions are calm.  Their charges and limits have an index.  A
lower bound of these indices is a property of the sequence which behaves well under gluing.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.chargeBefore W A t`: the charge before the
  times `t`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPartial l W P A t u`: solutions up to the
  times `t`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasIndicesFrom l W P m`: lower bounds of
  indices.
-/

open scoped Topology
open Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

section One

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} (W : F.Ends N ε)

/-- The charge of a connection before the times `t k` on the ends. -/
def chargeBefore (A : M → FormSpace) (t : κ → ℝ) : ℝ :=
  (Real.pi ^ 2)⁻¹ * ∫ x in W.before t, F.chargeDensity A x ∂T.volume

end One

variable {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The connections `A i` solve the equations up to the times `t k i` on the ends, near which they
have less and less energy and tend to the classes `u k`. -/
structure IsPartial (l : Filter ι) (W : ∀ i, (F i).Ends N ε) (P : ∀ i, Family (F i) Unit)
    (A : ∀ i, M i → FormSpace) (t : κ → ι → ℝ) (u : ∀ k, (N k).CriticalClass) : Prop where
  tendsto (k : κ) : Tendsto (t k) l atTop
  isConnection (i : ι) : (F i).IsConnection (A i)
  equation_eq_zero (r : ℝ) : ∀ᶠ i in l, ∀ x ∈ (W i).before fun k => t k i + r,
    ((P i).problem fun _ _ => ()).equation ((), A i) x = 0
  isCalmAt (k : κ) : ∃ B : ι → ℝ × (N k).Slice → FormSpace,
    (∀ i, (N k).bundle.cylinder.IsConnection (B i)) ∧
      (∀ i p, 1 ≤ ε k * p.1 → B i =ᶠ[𝓝 p] A i ∘ ((W i).endAt k).map) ∧
        (N k).IsCalmAt l B (fun i => ε k * t k i) (u k)

/-- **Lower bounds of indices** for the equations on a sequence of four-orbifolds.  For solutions up
to late times on the ends the charge has a lower bound, and it bounds the energy on the ends.  The
numbers of the orbifolds are bounded.  If solutions are calm at late times their index is at least
`m` in the limit. -/
structure HasIndicesFrom (l : Filter ι) (W : ∀ i, (F i).Ends N ε) (P : ∀ i, Family (F i) Unit)
    (m : ℝ) : Prop where
  exists_energy_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ A, (F i).IsConnection A →
    ∀ t : κ → ℝ, (∀ k, C ≤ t k) →
      (∀ x ∈ (W i).before t, ((P i).problem fun _ _ => ()).equation ((), A) x = 0) →
        0 ≤ (W i).chargeBefore A t + C ∧
          ∫⁻ x in (W i).before t ∩ {x | 0 < (W i).time x}, (F i).endDensity (W i).time A x
            ∂(T i).volume ≤ ENNReal.ofReal (C * ((W i).chargeBefore A t + C))
  eventually_innerPart_le : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ C, ∀ i, |(W i).innerPart δ| ≤ C
  le {A : ∀ i, M i → FormSpace} {t : κ → ι → ℝ} {u : ∀ k, (N k).CriticalClass} :
    IsPartial l W P A t u → (∃ q, ∀ᶠ i in l, (W i).chargeBefore (A i) (t · i) ≤ q) →
      ∀ {c : ι → (∀ k, (N k).CriticalClass) → ℝ}, (∀ i, (W i).HasIndices (P i).fixedTerm (c i)) →
        ∀ δ > 0, ∀ᶠ i in l, m - δ ≤ 4 * (W i).chargeBefore (A i) (t · i) + c i u

end FurtherProofs.Orbifold.QuaternionBundle.Ends
