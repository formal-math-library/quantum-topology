/-
Holonomies around the circles of a flat tube in the direction of a gauge transformation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Test
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry

/-!
# Holonomies in the direction of a gauge transformation

Let the form `a` be the covariant derivative of a section near a circle of a flat tube.  Then the
connections `B + h a` have holonomies around this circle whose real part differs from that of `B` by
terms of second order.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.exists_abs_re_holonomy_sub_le`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c ρ : ℝ}
  {F : QuaternionBundle T} {B : M → FormSpace}

/-- Nearly conjugate quaternions have nearly the same real part. -/
private theorem abs_re_sub_le {p q u : ℍ[ℝ]} (hu : u.re = 1) : |q.re - p.re| ≤ ‖u * q - p * u‖ := by
  have h1 : 1 ≤ ‖u‖ := by simpa [hu] using PropertyP.abs_re_le_norm u
  have h0 : u ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 : q.re - p.re = (u⁻¹ * (u * q - p * u)).re := by
    rw [mul_sub, inv_mul_cancel_left₀ h0, Quaternion.re_sub, PropertyP.re_mul_comm u⁻¹, mul_assoc,
      mul_inv_cancel₀ h0, mul_one]
  rw [h2]
  refine (PropertyP.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_inv]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)

/-- **Holonomies in the direction of a gauge transformation.** -/
theorem FlatTube.exists_abs_re_holonomy_sub_le [CompactSpace M] (U : FlatTube T ℓ c (-1) ρ)
    (hℓ : 0 < ℓ) (hc : 0 < c) {r r' : ℝ} (hρ : r' < ρ) (hB : F.IsConnection B) {η : M → ℍ[ℝ]}
    (hη : F.IsSmooth η) (hη0 : ∀ x, (η x).re = 0) : ∃ K : ℝ, ∀ a : M → FormSpace,
      F.IsConnection a → (∀ v : ℝ × EuclideanSpace ℝ (Fin 3), r ≤ ‖v.2‖ → ‖v.2‖ ≤ r' →
        a (U.map v) = F.covForm B η (U.map v)) →
      ∀ h ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × EuclideanSpace ℝ (Fin 3), r ≤ ‖v.2‖ → ‖v.2‖ ≤ r' →
        |(U.holonomy F (B + h • a) (U.map v)).re - (U.holonomy F B (U.map v)).re| ≤ K * h ^ 2 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hη.continuous_norm.mul (F.isSmooth_defect hB.1 hB.1 hη).continuous_norm).continuousOn
  refine ⟨c * (ℓ * C), fun a ha hav h hh v hr hr' => ?_⟩
  have hv : v ∈ tubeDomain (-1) ρ := ⟨by linarith [norm_nonneg v.2], hr'.trans_lt hρ⟩
  let f (x : M) : ℍ[ℝ] := 1 + h • η x
  have hf : F.IsSmooth f := QuaternionBundle.isSmooth_one.add (hη.const_smul h)
  have h1 := U.norm_read_mul_holonomy_sub_le hc.le hℓ.le hv hB (hB.add (ha.const_smul h)) hf
  have h2 : (F.read U.gauge f (U.map v)).re = 1 := by
    simp [MetricBundle.read, F.re_turn, f, hη0]
  refine (abs_re_sub_le h2).trans (h1.trans ?_)
  have h3 (s : ℝ) : ‖F.defect B (B + h • a) f (U.map (v.1 + s, v.2))‖ ≤ C * h ^ 2 := by
    set x := U.map (v.1 + s, v.2)
    have h4 : a x = F.covForm B η x := hav (v.1 + s, v.2) hr hr'
    have h5 (i : Fin 4) : F.defect B (B + h • a) f x i = -(h ^ 2 • (η x * F.defect B B η x i)) := by
      have h6 : F.deriv i f x = h • F.deriv i η x := by
        refine (MetricBundle.deriv_add (QuaternionBundle.isSmooth_one.isDiffAt x)
          ((hη.const_smul h).isDiffAt x)).trans ?_
        rw [QuaternionBundle.deriv_one, zero_add]
        exact MetricBundle.deriv_const_smul (hη.isDiffAt x) h
      have h7 : a x i = F.deriv i η x + B x i * η x - η x * B x i := by
        rw [h4, QuaternionBundle.covForm_apply, Ring.lie_def, add_sub_assoc]
      rw [QuaternionBundle.defect_apply, QuaternionBundle.defect_apply, h6, ← h7, Pi.add_apply,
        PiLp.add_apply, Pi.smul_apply, PiLp.smul_apply, ← sub_eq_zero]
      have h8 : F.deriv i η x = a x i - B x i * η x + η x * B x i := by
        rw [h7]
        abel
      rw [h8]
      simp only [f, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
      module
    have h6 : ‖F.defect B (B + h • a) f x‖ = ‖η x‖ * ‖F.defect B B η x‖ * h ^ 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [mul_pow, mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h5, norm_neg, norm_smul, norm_mul, Real.norm_of_nonneg (sq_nonneg h)]
      ring
    rw [h6]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC x (mem_univ x))) (sq_nonneg h)
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ℓ) (C := C * h ^ 2)
    (f := fun s => ‖F.defect B (B + h • a) f (U.map (v.1 + s, v.2))‖) fun s _ => by
      rw [norm_norm]
      exact h3 s
  rw [sub_zero, abs_of_pos hℓ] at h4
  calc _ ≤ c * (C * h ^ 2 * ℓ) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h4) hc.le
    _ = c * (ℓ * C) * h ^ 2 := by ring

end FurtherProofs.InstantonKnot
