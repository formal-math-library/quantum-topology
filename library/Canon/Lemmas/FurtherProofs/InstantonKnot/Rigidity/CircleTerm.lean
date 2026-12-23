/-
The term of the parallel circles is smooth.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.SmoothPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.RotationAxis
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubePotential
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeSections

/-!
# The term of the parallel circles is smooth

The holonomy around the circles parallel to the axis of a flat tube is a smooth function of the
coordinates, so the term of the equation which it gives is smooth.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.contDiffOn_transport`
* `FurtherProofs.InstantonKnot.FlatTube.isSmooth_circleTerm`
* `FurtherProofs.InstantonKnot.FlatTube.values_read_circleTerm`
-/

open scoped Manifold ContDiff Quaternion Laplacian
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ R r : ℝ} (U : FlatTube T ℓ c σ ρ)
  {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
  {v : ℝ × EuclideanSpace ℝ (Fin 3)}

/-- The coefficient of the term as a function of the coordinates. -/
private def coefficient (F : QuaternionBundle T) (R r : ℝ) (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ])
    (v : ℝ × EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  -(Δ (tubePotential R) v.2) • rotationAxis r
    (PropertyP.transport (F.alongCurve U.gauge A fun s => U.map (v.1 + s, v.2)) ℓ)

private theorem coefficient_add (hv : v ∈ tubeDomain σ ρ) (n : ℤ) :
    U.coefficient F R r A (v.1 + n * ℓ, v.2) = U.coefficient F R r A v := by
  have h (s : ℝ) : U.map (v.1 + n * ℓ + s, v.2) = U.map (v.1 + s, v.2) := by
    rw [← U.map_add_period (v := (v.1 + s, v.2)) hv n, add_right_comm]
  simp only [coefficient, h]

variable [CompleteSpace E]

/-- The connection along the parallel circles is smooth. -/
theorem contDiffAt_alongCurve (hv : v ∈ tubeDomain σ ρ) (hA : F.IsConnection A) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ =>
      F.alongCurve U.gauge A (fun s => U.map (p.1.1 + s, p.1.2)) p.2) (v, s) := by
  have hO := isOpen_tubeDomain σ ρ
  have h1 : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => F.forms.read U.gauge A x 0 +
      ∑ j, T.turn U.gauge x 0 j • F.potential U.gauge j x) (T.source U.gauge) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contMDiff.comp_contMDiffOn
      (hA.1 U.gauge)).add (F.contMDiffOn_potential U.gauge 0)
  have h2 : ContMDiffAt 𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ) I ∞
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ => U.map (p.1.1 + p.2, p.1.2)) (v, s) :=
    (U.contMDiffOn_map.contMDiffAt (hO.mem_nhds (x := (v.1 + s, v.2)) hv)).comp (v, s)
      (ContDiffAt.contMDiffAt (by fun_prop))
  have h3 := ((h1.contMDiffAt ((T.isOpen_source U.gauge).mem_nhds
    (U.map_mem (v := (v.1 + s, v.2)) hv))).comp (v, s) h2).contDiffAt
  refine (h3.const_smul c).congr_of_eventuallyEq ?_
  filter_upwards [(hO.preimage continuous_fst).mem_nhds (show (v, s) ∈ _ from hv)] with p hp
  exact U.alongCurve_eq hp p.2

/-- **The holonomy around the parallel circles** is a smooth function of the coordinates. -/
theorem contDiffOn_transport (hA : F.IsConnection A) : ContDiffOn ℝ ∞ (fun v =>
    PropertyP.transport (F.alongCurve U.gauge A fun s => U.map (v.1 + s, v.2)) ℓ)
      (tubeDomain σ ρ) := by
  have hO := isOpen_tubeDomain σ ρ
  refine fun v hv => (contDiffAt_infty.2 fun n => ?_).contDiffWithinAt
  have h1 := PropertyP.contDiffAt_transport (z₀ := v) (b := fun v s =>
    ℓ • F.alongCurve U.gauge A (fun s => U.map (v.1 + s, v.2)) (ℓ * s)) n ?_ fun s _ => ?_
  · refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hv] with w hw
    rw [PathSpace.transport_comp_mul (U.isImaginaryPath_alongCurve hw hA), mul_one]
  · filter_upwards [hO.mem_nhds hv] with w hw
    have h2 := U.isImaginaryPath_alongCurve hw hA
    exact ⟨(h2.continuous.comp (continuous_const_mul ℓ)).const_smul ℓ, fun s => by
      rw [Quaternion.re_smul, h2.re, smul_zero]⟩
  · exact (((U.contDiffAt_alongCurve hv hA (ℓ * s)).comp (v, s)
      (f := fun p : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ => (p.1, ℓ * p.2)) (by fun_prop)).const_smul
        ℓ).of_le (mod_cast le_top)

private theorem contDiffOn_coefficient (hr : 0 < r) (hA : F.IsConnection A) :
    ContDiffOn ℝ ∞ (U.coefficient F R r A) (tubeDomain σ ρ) := by
  have h1 : ContDiff ℝ ∞ (Δ (tubePotential R)) := by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
    exact ContDiff.sum fun i _ => (ContinuousMultilinearMap.apply ℝ _ ℝ ![b i, b i]).contDiff.comp
      ((contDiff_tubePotential R).iteratedFDeriv_right (m := ∞) (i := 2) le_rfl)
  exact (h1.comp contDiff_snd).neg.contDiffOn.smul
    ((contDiff_rotationAxis hr).comp_contDiffOn (U.contDiffOn_transport hA))

private theorem isShellFunction_coefficient (hR : 0 < R) (hr : 0 < r) (hA : F.IsConnection A) :
    IsShellFunction ℓ σ ρ R (U.coefficient F R r A) where
  contDiffOn := U.contDiffOn_coefficient hr hA
  add_period n hv := U.coefficient_add hv n
  eq_zero _ h := by rw [coefficient, laplacian_tubePotential hR h, neg_zero, zero_smul]

/-- **The term of the parallel circles is smooth.** -/
theorem isSmooth_circleTerm [FiniteDimensional ℝ E] [T2Space M] (hℓ : 0 < ℓ) (hR0 : 0 < R)
    (hσ : σ < R / 2) (hR : R < ρ) (hr : 0 < r) (hA : F.IsConnection A) :
    F.values.IsSmooth (U.circleTerm F R r A) :=
  U.isSmooth_spread F (h := U.coefficient F R r A) hℓ hσ hR
    (U.isShellFunction_coefficient hR0 hr hA)

/-- The term in the gauge of the tube. -/
theorem values_read_circleTerm (hR0 : 0 < R) (hσ : σ < R / 2) (hR : R < ρ) (hr : 0 < r)
    (hv : v ∈ tubeDomain σ ρ) (hA : F.IsConnection A) :
    F.values.read U.gauge (U.circleTerm F R r A) (U.map v) = WithLp.toLp 2
      (Pi.single 1 (-(Δ (tubePotential R) v.2) • rotationAxis r
        (PropertyP.transport (F.alongCurve U.gauge A fun s => U.map (v.1 + s, v.2)) ℓ))) :=
  U.values_read_spread F (h := U.coefficient F R r A) hσ hR
    (U.isShellFunction_coefficient hR0 hr hA) hv

end FurtherProofs.InstantonKnot.FlatTube
