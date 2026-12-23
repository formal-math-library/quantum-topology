/-
Gauge orbits of connections over a product cobordism.
-/
import Canon.InstantonFloer.CobordismOperator
import Canon.Lemmas.InstantonFloer.Admissible
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Gauge orbits over a product cobordism

The connections over the product of the line and an open subset of the three-sphere fall into orbits
of the smooth functions with values in the unit quaternions.

## Main results

* `SingularInstanton.mem_cobordismGaugeOrbit_symm`: two connections are in the orbits of each other.
* `SingularInstanton.cobordismGaugeOrbit_eq_of_mem`: two orbits with a common connection are equal.
* `SingularInstanton.const_mem_cobordismGaugeOrbit`: constant paths.
-/

open scoped Quaternion ContDiff
open Set Metric

noncomputable section

namespace SingularInstanton

variable {U V : Set ℍ[ℝ]} {A B : PairPath}

/-- Gauge transformations over the product of the line and `V` are smooth in the time and on the
slices. -/
private theorem slice_mem {g : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hV : V = U ∩ sphere 0 1)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ V})
    (h1 : ∀ t, ∀ x ∈ V, ‖g t x‖ = 1) (t : ℝ) :
    g t ∈ gaugeGroup V ∧ ∀ x ∈ V, DifferentiableAt ℝ (fun s => g s x) t := by
  refine ⟨⟨hg.comp (f := fun x : ℍ[ℝ] => (t, x)) (by fun_prop) fun x hx => hx, h1 t⟩,
    fun x hx => ?_⟩
  have hx1 : ‖x‖⁻¹ • x = x := by
    rw [hV] at hx
    rw [mem_sphere_zero_iff_norm.1 hx.2, inv_one, one_smul]
  have h2 := hg.comp (s := univ) (f := fun s : ℝ => (s, x)) (by fun_prop)
    fun s _ => by rwa [mem_ofPred_eq, hx1]
  have h3 := (h2.contDiffAt Filter.univ_mem).differentiableAt (x := t) (by simp)
  simpa only [Function.comp_def, hx1] using h3

/-- The orbit of a connection in an orbit. -/
private theorem orbit_subset (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (h : B ∈ cobordismGaugeOrbit (fun _ => V) A) :
    cobordismGaugeOrbit (fun _ => V) B ⊆ cobordismGaugeOrbit (fun _ => V) A := by
  rintro C ⟨k, hk, hk1, hC⟩
  obtain ⟨g, hg, hg1, hB⟩ := h
  refine ⟨fun t x => g t x * k t x, hg.mul hk, fun t x hx => by
    rw [norm_mul, hg1 t x hx, hk1 t x hx, one_mul], fun t x hx => ⟨?_, fun a => ?_⟩⟩
  · obtain ⟨-, hg'⟩ := slice_mem hV hg hg1 t
    obtain ⟨-, hk'⟩ := slice_mem hV hk hk1 t
    have h0 : g t x ≠ 0 := norm_ne_zero_iff.1 (by rw [hg1 t x hx]; exact one_ne_zero)
    rw [(hC t x hx).1, (hB t x hx).1, deriv_fun_mul (hg' x hx) (hk' x hx), mul_inv_rev]
    have h2 : (k t x)⁻¹ * (g t x)⁻¹ * (g t x * deriv (fun s => k s x) t) =
        (k t x)⁻¹ * deriv (fun s => k s x) t := by
      rw [mul_assoc, inv_mul_cancel_left₀ h0]
    rw [mul_add (_ * _) (_ * _), h2]
    noncomm_ring
  · rw [(hC t x hx).2 a, gaugeTransform_congr ((hB t x hx).2 a)]
    exact (gaugeTransform_mul hU hV (slice_mem hV hg hg1 t).1 (slice_mem hV hk hk1 t).1 _ a hx).symm

/-- Two connections are in the orbits of each other. -/
theorem mem_cobordismGaugeOrbit_symm (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (h : B ∈ cobordismGaugeOrbit (fun _ => V) A) : A ∈ cobordismGaugeOrbit (fun _ => V) B := by
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by ext <;> simp⟩
  obtain ⟨g, hg, hg1, hB⟩ := h
  refine ⟨fun t x => star (g t x), (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp_contDiffOn hg,
    fun t x hx => by rw [norm_star, hg1 t x hx], fun t x hx => ⟨?_, fun a => ?_⟩⟩
  · obtain ⟨-, hg'⟩ := slice_mem hV hg hg1 t
    have h0 : g t x ≠ 0 := norm_ne_zero_iff.1 (by rw [hg1 t x hx]; exact one_ne_zero)
    have h1 (s : ℝ) : g s x * star (g s x) = 1 := mul_star_of_norm_eq_one (hg1 s x hx)
    have h2 : star (g t x) = (g t x)⁻¹ := eq_inv_of_mul_eq_one_right (h1 t)
    have h3 := (hg' x hx).hasDerivAt
    have h4 : deriv (fun s => g s x) t * star (g t x) +
        g t x * deriv (fun s => star (g s x)) t = 0 := by
      rw [← deriv_fun_mul h3.differentiableAt h3.star.differentiableAt, funext h1, deriv_const]
    have h5 : g t x * deriv (fun s => star (g s x)) t =
        -(deriv (fun s => g s x) t * (g t x)⁻¹) := by
      rw [← h2]
      exact eq_neg_of_add_eq_zero_right h4
    have h6 (z : ℍ[ℝ]) : g t x * ((g t x)⁻¹ * z) = z := mul_inv_cancel_left₀ h0 z
    change _ = (star (g t x))⁻¹ * (B t).1 x * star (g t x) + (star (g t x))⁻¹ * _
    rw [h2, inv_inv, h5, (hB t x hx).1, mul_assoc, add_mul, mul_add, mul_assoc, mul_assoc, h6,
      mul_assoc, h6, mul_inv_cancel₀ h0, mul_one, add_neg_cancel_right]
  · rw [gaugeTransform_congr ((hB t x hx).2 a)]
    exact (gaugeTransform_star_gaugeTransform hU hV (slice_mem hV hg hg1 t).1 _ a hx).symm

/-- **Gauge orbits** with a common connection are equal. -/
theorem cobordismGaugeOrbit_eq_of_mem (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (h : B ∈ cobordismGaugeOrbit (fun _ => V) A) :
    cobordismGaugeOrbit (fun _ => V) B = cobordismGaugeOrbit (fun _ => V) A :=
  (orbit_subset hU hV h).antisymm (orbit_subset hU hV (mem_cobordismGaugeOrbit_symm hU hV h))

/-- Constant paths of equivalent connections. -/
theorem const_mem_cobordismGaugeOrbit {β γ : Form} {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V)
    (h : ∀ a, ∀ x ∈ V, γ a x = gaugeTransform g β a x) :
    (fun _ => (0, γ)) ∈ cobordismGaugeOrbit (fun _ => V) fun _ => (0, β) :=
  ⟨fun _ => g, hg.1.comp contDiff_snd.contDiffOn fun _ h => h, fun _ => hg.2,
    fun _ x hx => ⟨by simp, fun a => h a x hx⟩⟩

end SingularInstanton
