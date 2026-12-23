/-
Gauge transformations which keep late slices of a connection over a four-orbifold with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.UniqueLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Green
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.ClosedGap
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.GapTransform

/-!
# Stabilisers of late slices

Let a connection over a four-orbifold have an irreducible limit at an end.  There are late slices
such that the gauge transformations which keep the connection there are nearly real.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.End.IsConstantAfter.exists_eLpNorm_sub_star_lt`
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]}

/-- The imaginary part of a gauge transformation which keeps a connection is parallel. -/
private theorem covForm_sub_star_eq_zero (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup)
    (h : F.gaugeTransform u A = A) : F.covForm A (fun x => u x - star (u x)) = 0 := by
  have h1 : F.IsSmooth fun x => star (u x) := isSmooth_star hu.1
  refine funext fun x => PiLp.ext fun i => ?_
  have h2 : F.deriv i (fun x => u x - star (u x)) x = F.deriv i u x - star (F.deriv i u x) := by
    rw [MetricBundle.deriv_sub (hu.1.isDiffAt x) (h1.isDiffAt x), deriv_star (hu.1.isDiffAt x)]
  have h3 : F.deriv i u x = u x * A x i - A x i * u x := by
    have h3 := congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => u x * a i) (congrFun h x)
    simp only [gaugeTransform_apply, mul_add, mul_assoc,
      mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hu x)] at h3
    exact eq_sub_of_add_eq' h3
  rw [covForm_apply, h2, h3, Ring.lie_def, star_sub, star_mul, star_mul,
    Quaternion.star_eq_neg.2 (hA.2 x i)]
  change _ = 0
  noncomm_ring

end

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A A' : M → FormSpace}

/-- **Gauge transformations which keep a late slice** of a connection with an irreducible limit are
nearly real. -/
theorem End.IsConstantAfter.exists_eLpNorm_sub_star_lt {e : F.End J} {x : e.term.CriticalClass}
    {R : ℝ} (hx : e.IsConstantAfter A x R) (h : F.InClass A A') (hA' : F.IsConnection A')
    (hi : ∀ B : {B // e.term.IsCritical B}, (⟦B⟧ : e.term.CriticalClass) = x →
      e.bundle.IsIrreducible B.1) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ s, r < e.toEnd.sign * s ∧ ∀ w ∈ e.bundle.gaugeGroup,
      e.bundle.gaugeTransform w (e.slice A' s) = e.slice A' s →
        eLpNorm (fun y => w y - star (w y)) 2 e.toEnd.frame.volume < ε := by
  obtain ⟨B, hBx, hB⟩ := hx.exists_eLpNorm_sub_lt h
  obtain ⟨C, hC⟩ := B.2.1.exists_hasGap fun φ hφ => hi B hBx φ hφ.isSmooth hφ.re_eq_zero
  obtain ⟨s, hs, v, hv, hvB⟩ := hB r (ε := ε / (4 * C + 1)) (by simp [hε]; finiteness)
  refine ⟨s, hs, fun w hw hws => ?_⟩
  have hs0 := hr.trans_lt hs
  have hA := e.isConnection_slice hA' hs0
  set a := e.slice A' s
  set φ : e.toEnd.Slice → ℍ[ℝ] := fun y => w y - star (w y)
  have hφ : e.bundle.IsTest φ :=
    ⟨hw.1.sub (isSmooth_star hw.1), .of_compactSpace _, fun y => by simp [φ]⟩
  set χ : e.toEnd.Slice → ℍ[ℝ] := fun y => (v y)⁻¹ * φ y * v y
  have h1 (y : e.toEnd.Slice) : ‖χ y‖ = ‖φ y‖ := by
    rw [norm_mul, norm_mul, norm_inv, hv.2, inv_one, one_mul, mul_one]
  have h2 (y : e.toEnd.Slice) : ‖φ y‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_star, hw.2, one_add_one_eq_two]
  have h3 : e.bundle.covForm (e.bundle.gaugeTransform v a) χ = 0 :=
    funext fun y => PiLp.ext fun i => by
      rw [covForm_gaugeTransform (hv.1.isSmoothAt y) (ne_zero_of_mem_gaugeGroup hv y)
        (hφ.isSmooth.isDiffAt y), covForm_sub_star_eq_zero hA hw hws]
      simp
  have h4 := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (p := 2) (c := 4)
    (μ := e.toEnd.frame.volume) (f := e.bundle.covForm B.1 χ)
    (g := fun y => e.bundle.gaugeTransform v a y - B.1 y) (ae_of_all _ fun y => ?_)
  · rw [← eLpNorm_congr_norm_ae (ae_of_all _ h1)]
    refine ((hC χ (hφ.conj hv)).trans (mul_le_mul' le_rfl h4)).trans_lt
      (lt_of_le_of_lt ?_ (ENNReal.mul_lt_of_lt_div hvB))
    rw [mul_comm, ENNReal.smul_def, smul_eq_mul, mul_comm _ (eLpNorm _ _ _), mul_assoc]
    exact mul_le_mul' le_rfl le_self_add
  · have h5 := norm_covForm_sub_le (F := e.bundle) (e.bundle.gaugeTransform v a) B.1 χ y
    rw [h3, Pi.zero_apply, sub_zero, h1, norm_sub_rev] at h5
    refine NNReal.coe_le_coe.1 (h5.trans ?_)
    push_cast
    nlinarith [norm_nonneg (e.bundle.gaugeTransform v a y - B.1 y), h2 y]

end FurtherProofs.Orbifold.QuaternionBundle
