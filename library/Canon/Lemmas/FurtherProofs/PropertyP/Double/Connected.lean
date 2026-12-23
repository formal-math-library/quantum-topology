/-
Connectedness of a double and of its fibres.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Basic

/-!
# Connectedness of a double

The fibres of the map of a double to the circle are those of the map that was folded.  The double is
connected when the region that is doubled is connected and reaches its boundary.

## Main results

* `FurtherProofs.PropertyP.connectedSpace_double`
* `FurtherProofs.PropertyP.IsFold.isConnected_fibre`
* `FurtherProofs.PropertyP.IsFold.connectedSpace`
-/

noncomputable section

open Set Filter Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

/-- **Connected doubles.**  The double of the region where a function is not negative is connected
when the region is connected and has a boundary. -/
theorem connectedSpace_double {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {f : N → ℝ}
    (H : Manifold.RegularZero n f) (h : IsConnected {x | 0 ≤ f x}) (hne : ∃ x, f x = 0) :
    ConnectedSpace H.Double := by
  have hup : IsPreconnected {p : H.Double | 0 ≤ H.height p} := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert h.isPreconnected.image (fun x => (x, √(f x)))
      (continuous_id.prodMk H.contMDiff.continuous.sqrt).continuousOn using 1
    ext ⟨x, t⟩
    constructor
    · rintro ⟨p, hp, hpx⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hpx
      refine ⟨H.proj p, (sq_nonneg _).trans_eq (H.height_sq p), Prod.ext rfl ?_⟩
      show √(f (H.proj p)) = H.height p
      rw [← H.height_sq p]
      exact Real.sqrt_sq hp
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hyx
      exact ⟨H.point y _ (Real.sq_sqrt hy), Real.sqrt_nonneg _, rfl⟩
  have hlow : IsPreconnected {p : H.Double | H.height p ≤ 0} := by
    convert hup.image H.reflection H.reflection.contMDiff.continuous.continuousOn using 1
    ext p
    refine ⟨fun hp => ⟨H.reflection p, neg_nonneg.2 (show H.height p ≤ 0 from hp),
      H.reflection.left_inv p⟩, ?_⟩
    rintro ⟨q, hq, rfl⟩
    exact neg_nonpos.2 (show 0 ≤ H.height q from hq)
  obtain ⟨x, hx⟩ := hne
  let p : H.Double := H.point x 0 (by rw [hx, zero_pow two_ne_zero])
  have huniv := hup.union p (show (0 : ℝ) ≤ 0 from le_rfl) (show (0 : ℝ) ≤ 0 from le_rfl) hlow
  have : PreconnectedSpace H.Double := ⟨by
    convert huniv using 1
    exact (eq_univ_of_forall fun q => le_total 0 (H.height q)).symm⟩
  exact { toNonempty := ⟨p⟩ }

namespace IsFold

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {E : N → ℂ} {r : ℝ} (H : IsFold n E r)
include H

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] H in
/-- The angle from `-1` of a number given by its angle. -/
theorem arg_neg_neg_exp {θ : ℝ} (hθ : |θ| < Real.pi) : arg (- -exp (θ * I)) = θ := by
  rw [neg_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  exact_mod_cast arg_cos_add_sin_mul_I ⟨(abs_lt.1 hθ).1, (abs_lt.1 hθ).2.le⟩

/-- A fibre of the map of the double to the circle, in the manifold times the line. -/
theorem image_incl_fibre {c : ℂ} (hc : ‖c‖ = 1) :
    H.regularZero.incl '' {p | H.angle p = c} =
      {x | E x = -exp (r * c.im * I)} ×ˢ {r * c.re} := by
  have hr := H.mem_Ioo.1
  ext ⟨x, t⟩
  constructor
  · rintro ⟨p, rfl, hp⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
    exact ⟨H.apply_proj p, (mul_div_cancel₀ _ hr.ne').symm⟩
  · rintro ⟨hx : E x = _, ht : t = _⟩
    have him : |r * c.im| ≤ r := by
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (hc ▸ abs_im_le_norm c)
    have harg : arg (-E x) = r * c.im := by
      rw [hx, ← ofReal_mul, arg_neg_neg_exp (him.trans_lt H.mem_Ioo.2)]
    have hn : c.re * c.re + c.im * c.im = 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq, hc, one_pow]
    refine ⟨H.pointOf x t (by rw [harg, ht]; linear_combination r ^ 2 * hn), Complex.ext ?_ ?_, rfl⟩
    · exact (div_eq_iff hr.ne').2 (ht.trans (mul_comm _ _))
    · exact (div_eq_iff hr.ne').2 (harg.trans (mul_comm _ _))

/-- The fibres of the map of the double to the circle are connected when those of the folded map
are. -/
theorem isConnected_fibre {c : ℂ} (hc : ‖c‖ = 1)
    (h : IsConnected {x | E x = -exp (r * c.im * I)}) : IsConnected {p | H.angle p = c} := by
  have h1 : IsConnected (H.regularZero.incl '' {p | H.angle p = c}) := by
    rw [H.image_incl_fibre hc]
    exact h.prod isConnected_singleton
  exact ⟨image_nonempty.1 h1.1, Topology.IsInducing.subtypeVal.isPreconnected_image.1 h1.2⟩

/-- The double is connected when the region is connected and has a boundary. -/
theorem connectedSpace [IsManifold (𝓡 n) ∞ N] (h : IsConnected {x | |arg (-E x)| ≤ r})
    (hne : ∃ x, |arg (-E x)| = r) : ConnectedSpace H.Double := by
  refine connectedSpace_double H.regularZero ?_ ?_
  · convert h using 3 with x
    rw [sub_nonneg, squaredAngle_le_iff H.mem_Ioo (H.norm_eq_one x)]
  · obtain ⟨x, hx⟩ := hne
    refine ⟨x, ?_⟩
    rw [(H.eventually_squaredAngle_eq hx.le).self_of_nhds, ← sq_abs (arg _), hx, sub_self]

end IsFold

end FurtherProofs.PropertyP
