/-
The Riemann map of a Jordan region, in the proofs and officially.
-/
import Canon.Lemmas.Links2.UnitDisc.Conformal
import Canon.Models.Given_fb98a9a5
import Canon.Published2.RiemannMap

/-!
# The Riemann map of a Jordan region

The proofs map the region inside a Jordan curve onto the unit disc: the map is found in a family of
injective holomorphic functions and extended to the boundary.  These notions agree with the official
ones.  The Riemann maps agree up to a rotation of the disc, as the proofs do not ask for a positive
derivative.

## Main results

* `Published2.Links.RiemannMap.mem_extremalFamily_iff`: the families of functions.
* `Published2.Links.RiemannMap.rData_iff`: the Riemann maps.
* `Published2.Links.RiemannMap.Ψ_eq_boundaryExtension`: the extensions to the boundary.
-/

open Metric Set
open scoped ComplexOrder

namespace Published2.Links.RiemannMap

open Published2.RiemannMap Given_fb98a9a5

variable {U : Set ℂ} {a : ℂ} {f : ℂ → ℂ}

/-- **The two families of injective holomorphic maps into the disc agree** for every open set and
every point of it; otherwise the official family is empty. -/
theorem mem_extremalFamily_iff :
    f ∈ extremalFamily U a ↔ IsOpen U ∧ a ∈ U ∧ JS.InF U a f := by
  constructor
  · rintro ⟨ha, hf, hm, h0⟩
    obtain ⟨hU, hd, hi⟩ := UnitDisc.isConformalTransformation_iff.1 hf
    exact ⟨hU, ha, hd, hi, hm, h0, fun z hz => UnitDisc.deriv_ne_zero hf hz⟩
  · rintro ⟨hU, ha, hd, hi, hm, h0, -⟩
    exact ⟨ha, UnitDisc.isConformalTransformation_iff.2 ⟨hU, hd, hi⟩, hm, h0⟩

/-- Multiplication by a number of absolute value one maps the disc onto itself. -/
theorem image_mul_ball {u : ℂ} (hu : ‖u‖ = 1) : (fun z => u * z) '' ball 0 1 = ball 0 1 := by
  have h0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
  ext w
  refine ⟨?_, fun hw => ⟨u⁻¹ * w, ?_, mul_inv_cancel_left₀ h0 w⟩⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [hu] using hz
  · simpa [hu] using hw

/-- **The Riemann maps of a Jordan region agree up to a rotation.**  In the proofs `f` is a Riemann
map at `a` for the Jordan curve `c`, with inverse function `φ`, exactly if `a` lies in a bounded
region of the complement of `c` and, after a rotation of the disc, `f` is the official Riemann map
of this region normalised at `a`. -/
theorem rData_iff {c : Circle → ℂ} {φ : ℂ → ℂ} :
    JS.RData c a f φ ↔ (Continuous c ∧ Function.Injective c ∧ a ∉ range c ∧
      Bornology.IsBounded (JS.comp c a) ∧ φ = Function.invFunOn f (JS.comp c a)) ∧
        ∃ u : ℂ, ‖u‖ = 1 ∧ IsRiemannMap (JS.comp c a) a fun z => u * f z := by
  constructor
  · intro D
    have hd := D.hfd' a D.haU
    have hn : (‖deriv f a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hd)
    have hu : ‖(‖deriv f a‖ / deriv f a : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hd)]
    refine ⟨⟨D.hc, D.hinj, D.ha, D.hbd, D.hφ⟩, _, hu, D.haU,
      UnitDisc.isConformalTransformation_iff.2 ⟨D.hUo, D.hfd.const_mul _, fun x hx y hy h =>
        D.hfi hx hy (mul_left_cancel₀ (div_ne_zero hn hd) h)⟩, ?_, ?_, ?_⟩
    · rw [← image_mul_ball hu, ← D.hfim, image_image]
    · rw [D.hfa, mul_zero]
    · rw [deriv_const_mul_field, div_mul_cancel₀ _ hd]
      exact Complex.zero_lt_real.2 (norm_pos_iff.2 hd)
  · rintro ⟨⟨hc, hinj, ha, hbd, hφ⟩, u, hu, h⟩
    have h0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
    obtain ⟨-, hd, hi⟩ := UnitDisc.isConformalTransformation_iff.1 h.conformal
    refine ⟨hc, hinj, ha, hbd, ?_, fun x hx y hy hxy => hi hx hy (congrArg (u * ·) hxy), ?_,
      (mul_eq_zero.1 h.map_eq_zero).resolve_left h0, fun z hz hz' => ?_, hφ⟩
    · exact (hd.const_mul u⁻¹).congr fun z _ => (inv_mul_cancel_left₀ h0 (f z)).symm
    · refine (image_injective.2 (mul_right_injective₀ h0)) ?_
      rw [image_mul_ball hu, ← h.image_eq, image_image]
    · refine UnitDisc.deriv_ne_zero h.conformal hz ?_
      rw [deriv_const_mul_field, hz', mul_zero]

/-- **The extensions of the Riemann map to the boundary agree**, for every closed curve `c` and
function `f`, on the closure of the region of `a` in the complement of `c`. -/
theorem Ψ_eq_boundaryExtension (c : Circle → ℂ) (a : ℂ) (f : ℂ → ℂ) (z : closure (JS.comp c a)) :
    JS.Ψ c a f z = boundaryExtension (JS.comp c a) f z :=
  rfl

end Published2.Links.RiemannMap
