/-
Linear and bilinear maps of one-forms over orbifolds which commute with the connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion

/-!
# Parallel maps of one-forms over orbifolds

A linear map of the fibres which commutes with the connections acts on the components of one-forms
and commutes with the connections there too.  In the same way a pairing of two bundles pairs the
sections of the first with the one-forms of the second.

## Main results

* `FurtherProofs.Orbifold.IsParallelPairing.extDeriv`: the Leibniz rule for the exterior
  derivative.
* `FurtherProofs.Orbifold.IsParallel.divergence`: linear maps commute with the divergence.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (mapForm mapForm_apply swapForm traceForm)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
  {V''' : Type*} [NormedAddCommGroup V'''] [InnerProductSpace ℝ V''']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}
  {F''' : MetricBundle T V'''} {L : V →ₗ[ℝ] V'} {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} {f : X → V} {x : X}
  {i j : Fin n}

theorem IsParallel.comp {L' : V' →ₗ[ℝ] V''} (hL' : IsParallel F' F'' L') (hL : IsParallel F F' L) :
    IsParallel F F'' (L' ∘ₗ L) := InstantonKnot.IsParallel.comp hL' hL

theorem IsParallelPairing.flip (hB : IsParallelPairing F F' F'' B) :
    IsParallelPairing F' F F'' B.flip := InstantonKnot.IsParallelPairing.flip hB

/-- A pairing followed by a linear map. -/
theorem IsParallel.comp_pairing {L : V'' →ₗ[ℝ] V'''} (hL : IsParallel F'' F''' L)
    (hB : IsParallelPairing F F' F'' B) : IsParallelPairing F F' F''' (B.compr₂ L) :=
  InstantonKnot.IsParallel.comp_pairing hL hB

/-- A linear map followed by a pairing. -/
theorem IsParallelPairing.comp {L : V''' →ₗ[ℝ] V} (hB : IsParallelPairing F F' F'' B)
    (hL : IsParallel F''' F L) : IsParallelPairing F''' F' F'' (B ∘ₗ L) :=
  InstantonKnot.IsParallelPairing.comp hB hL

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ V'']

theorem IsParallel.forms (hL : IsParallel F F' L) : IsParallel F.forms F'.forms (mapForm n L) :=
  InstantonKnot.IsParallel.forms hL

omit [FiniteDimensional ℝ V] in
theorem IsParallelPairing.forms (hB : IsParallelPairing F F' F'' B) :
    IsParallelPairing F F'.forms F''.forms (mapForm n ∘ₗ B) :=
  InstantonKnot.IsParallelPairing.forms hB

theorem MetricBundle.isParallel_traceForm (F : MetricBundle T V) :
    IsParallel F.forms.forms F traceForm := F.cover.isParallel_traceForm

theorem MetricBundle.isParallel_swapForm (F : MetricBundle T V) :
    IsParallel F.forms.forms F.forms.forms swapForm := F.cover.isParallel_swapForm

variable {a : X → PiLp 2 fun _ : Fin n => V} {b : X → PiLp 2 fun _ : Fin n => V'}

theorem IsParallel.divergence (hL : IsParallel F F' L) (ha : F.forms.IsDiffAt a x) :
    F'.divergence (fun y => mapForm n L (a y)) x = L (F.divergence a x) := by
  simp only [MetricBundle.divergence, hL.forms.deriv ha, mapForm_apply, map_sum]

/-- **The Leibniz rule for the exterior derivative.** -/
theorem IsParallelPairing.extDeriv (hB : IsParallelPairing F F' F'' B) (hf : F.IsDiffAt f x)
    (hb : F'.forms.IsDiffAt b x) : F''.extDeriv (fun y => mapForm n (B (f y)) (b y)) i j x =
      B (F.deriv i f x) (b x j) - B (F.deriv j f x) (b x i) + B (f x) (F'.extDeriv b i j x) := by
  have h (i : Fin n) := hB.forms.deriv hf hb i
  simp only [LinearMap.comp_apply] at h
  simp only [MetricBundle.extDeriv, h, PiLp.add_apply, mapForm_apply, map_sub]
  abel

end FurtherProofs.Orbifold
