/-
Inverses of stretched homeomorphisms and of isotopic homeomorphisms.
-/
import Canon.Lemmas.Topology.Isotopy
import Canon.Surface.MeasuredFoliationPair

/-!
# Inverses of stretched homeomorphisms

A homeomorphism which shrinks one of two transverse measures and stretches the other has an inverse
which does the opposite.  So each question on the pair of foliations of a pseudo-Anosov
homeomorphism may be asked for the inverse.

## Main results

* `FurtherTheorems.PseudoAnosov.isStretchedBy_symm`
* `FurtherTheorems.PseudoAnosov.isotopicB_symm`
-/

open Filter Set Surface
open scoped Topology

namespace FurtherTheorems.PseudoAnosov

/-- The inverse of a homeomorphism which multiplies the transverse measures of a pair of foliations
by `c` and `c⁻¹` multiplies them by `c⁻¹` and `c`. -/
theorem isStretchedBy_symm {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {F : TransverseMeasuredFoliations ι} {φ : S ≃ₜ S} {c : ℝ} (hc : c ≠ 0)
    (h : F.IsStretchedBy φ c) : F.IsStretchedBy φ.symm c⁻¹ := by
  refine ⟨?_, fun e he e' he' x hx hx' => ?_⟩
  · conv_lhs => rw [← h.1]
    exact φ.symm_image_image _
  obtain ⟨σ, τ, a, b, hev⟩ := h.2 e' he' e he (φ.symm x) hx' (by rwa [φ.apply_symm_apply])
  refine ⟨σ, τ, -((σ : ℤ) * c⁻¹ * a), -((τ : ℤ) * c * b),
    (φ.symm.continuous.continuousAt.eventually hev).mono fun w hw => ?_⟩
  rw [φ.apply_symm_apply] at hw
  rw [hw.1, hw.2, inv_inv]
  have h1 : ∀ σ : ℤˣ, ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := fun σ => by
    exact_mod_cast Int.units_coe_mul_self σ
  have h2 := mul_inv_cancel₀ hc
  constructor
  · linear_combination -(e' (φ.symm w)).re * (c * c⁻¹) * h1 σ - (e' (φ.symm w)).re * h2
  · linear_combination -(e' (φ.symm w)).im * (c * c⁻¹) * h1 τ - (e' (φ.symm w)).im * h2

/-- The inverses of isotopic homeomorphisms are isotopic. -/
theorem isotopicB_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : X ≃ₜ Y}
    (h : f.IsotopicB g) : f.symm.IsotopicB g.symm := by
  have h1 := ((Homeomorph.IsotopicB.refl f.symm).trans_homeomorph h.symm).trans_homeomorph
    (.refl g.symm)
  rwa [f.symm_trans_self, show (f.symm.trans g).trans g.symm = f.symm from
    Homeomorph.ext fun x => g.symm_apply_apply _] at h1

end FurtherTheorems.PseudoAnosov
