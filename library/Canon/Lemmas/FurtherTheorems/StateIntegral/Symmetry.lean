/-
State integrals at `b` and `b⁻¹`.
-/
import Canon.Lemmas.AndersenKashaev.Strip
import Canon.Lemmas.FurtherTheorems.StateIntegral.SectorBound
import Canon.FurtherTheorems.StateIntegral

/-!
# The symmetry of state integrals in `b` and `b⁻¹`

The quantum dilogarithm is the same for `b` and `b⁻¹`.  So a state integral at `b⁻¹` is that at `b`
with the parameters exchanged, up to signs.

## Main results

* `Supplements.StateIntegral.hasStateIntegral_inv`
-/

open Complex

open FurtherTheorems.StateIntegral (HasStateIntegral)

namespace Supplements.StateIntegral

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {B : ι → ℕ} {l m : ι → ℂ} {b s : ℂ}

/-- **The state integral at `b⁻¹`** is that at `b` with the parameters exchanged, up to signs. -/
theorem hasStateIntegral_inv (h : HasStateIntegral A B l m b s) :
    HasStateIntegral A B (-m) (-l) b⁻¹ s := by
  obtain ⟨hb, ⟨p, hp, hi⟩, hs⟩ := h
  have hb' : 0 < b⁻¹.re := AndersenKashaev.inv_re_pos hb
  have e1 : faddeevPhiC b⁻¹ = faddeevPhiC b := funext (AndersenKashaev.faddeevPhiC_inv_of_re_pos hb)
  have e2 (j : ι) : (-m) j * b⁻¹ - (-l) j / b⁻¹ = l j * b - m j / b := by
    rw [Pi.neg_apply, Pi.neg_apply, div_inv_eq_mul, div_eq_mul_inv]
    ring
  have e3 : b⁻¹ + b⁻¹⁻¹ = b + b⁻¹ := by rw [inv_inv, add_comm]
  simp only [HasStateIntegral, e1, e2, e3]
  refine ⟨hb', ⟨p, fun j => ?_, hi⟩, fun p hp => hs p ⟨fun j => ?_, hp.2⟩⟩
  · exact ⟨(hp j).1, (hp j).2.1, mul_abs_im_inv_lt hb (hp j).2.2.1, (hp j).2.2.2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp.1 j
    exact ⟨h1, h2, by simpa using mul_abs_im_inv_lt hb' h3, h4⟩

end Supplements.StateIntegral
