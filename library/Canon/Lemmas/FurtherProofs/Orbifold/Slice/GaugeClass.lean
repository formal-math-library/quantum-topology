/-
Sobolev classes of weak gauge transformations over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.GaugeClass
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakGauge

/-!
# Sobolev classes of weak gauge transformations

A weak gauge transformation from a smooth connection to a form of class `L²_m` is of class
`L²_{m+1}`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsWeakGauge.comp_proj`: the transformation on the
  manifold over the orbifold.
* `FurtherProofs.Orbifold.QuaternionBundle.IsWeakGauge.memLoc`: the gain of a derivative.
-/

open scoped Quaternion
open Module

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
/-- Weak gauge transformations on the manifold over the orbifold. -/
theorem IsWeakGauge.comp_proj {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]} (hu : F.IsWeakGauge A B u) :
    F.onCover.IsWeakGauge (A ∘ proj) (B ∘ proj) (u ∘ proj) :=
  ⟨fun x => hu.norm_eq_one (proj x), hu.isLocalJet.comp_proj⟩

variable {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {u : M → ℍ[ℝ]} {m : ℕ}

omit [T2Space M] [SigmaCompactSpace M] in
/-- **Weak gauge transformations** from a smooth connection have one derivative more than the form
to which they lead. -/
theorem IsWeakGauge.memLoc (hE : finrank ℝ E = 4) (hA : F.forms.IsSmooth A)
    (hu : F.IsWeakGauge A B u) (hB : F.forms.MemLoc m B) : F.MemLoc (m + 1) u :=
  InstantonKnot.QuaternionBundle.IsWeakGauge.memLoc (F := F.onCover) (A := A ∘ proj) (B := B ∘ proj)
    hE hA hu.comp_proj hB

end FurtherProofs.Orbifold.QuaternionBundle
