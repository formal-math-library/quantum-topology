/-
The canonical grading modulo two of the flat three-torus.
-/
import Canon.InstantonFloer.Admissible.CanonicalParity
import Canon.Lemmas.InstantonFloer.Admissible.TorusData
import Canon.Lemmas.InstantonFloer.Admissible.TorusFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Parity

/-!
# The canonical grading of the three-torus

Spectral flows between connections of the flat three-torus are even.  So without perturbation all
generators are odd.

## Main results

* `InstantonFloer.Admissible.TorusModel.even_of_isSpectralFlow`: the spectral flows.
* `InstantonFloer.Admissible.TorusModel.isCanonicalParity_iff`: **the generators are odd**.
-/

open scoped Manifold
open Set InstantonWeb GaugeAnalysis
open SpectralFlow (IsSpectralFlow)

noncomputable section

namespace InstantonFloer.Admissible.TorusModel

variable {w : Set Torus} {P : BifoldBundle atlas} (L : SpinLift P (univ \ (∅ ∪ w)))

/-- **Spectral flows between connections** of the flat torus are even. -/
theorem even_of_isSpectralFlow {θ α : FrameOneForm atlas} {δ s t : ℝ} {n : ℤ}
    (h : IsSpectralFlow (hessianPath metric ([] : Perturbation atlas univ w) L θ α δ) s t n) :
    Even n :=
  even_of_isSpectralFlow_span (r := fun s => 1 - s) (q := id) L h

variable {h : IsGoodUpTo metric ([] : Perturbation atlas univ GaugeAnalysis.TwistedTorus.dualCircle) 5}

/-- The generators of the flat torus are odd. -/
theorem eq_one_of_isCanonicalParity {d : OrientationData (data h)}
    {ε : (data h).CriticalClass → ZMod 2} (hε : IsCanonicalParity d ε) : ε = fun _ => 1 := by
  funext x
  obtain ⟨θ, -, hθ⟩ := hε x
  obtain ⟨δ, n, hn, e⟩ := hθ.exists
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).2
    (even_of_isSpectralFlow (d.rep x).spin hn).two_dvd
  rw [e, Int.cast_add, h1, Int.cast_one, add_zero]

/-- **The canonical grading of the flat torus** is the one where all generators are odd. -/
theorem isCanonicalParity_iff (d : OrientationData (data h))
    {ε : (data h).CriticalClass → ZMod 2} : IsCanonicalParity d ε ↔ ε = fun _ => 1 := by
  refine ⟨eq_one_of_isCanonicalParity, fun hε => ?_⟩
  obtain ⟨ε', h'⟩ := FurtherProofs.InstantonKnot.exists_isCanonicalParity d
  rwa [hε, ← eq_one_of_isCanonicalParity h']

end InstantonFloer.Admissible.TorusModel
