/-
A cylinder function that tells two identified flat connections of the twisted three-torus apart.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.TopologicalTheories.Excision.TorusTurn
import Canon.Lemmas.GaugeAnalysis.TwistedTorusDual
import Canon.Lemmas.GaugeAnalysis.WebValue

/-!
# The loops along the circle of the twisted three-torus

The loops in the third direction through the points near the middle of the first two coordinates
miss the circle dual to the twisted bundle.  The holonomy of the flat connection round them is `1`,
and `-1` in the lift with the sign changed along the third period.  So the mean of its real part is
a perturbation that does not descend to the quotient by the dual of the torus across.

## Main definitions

* `GaugeAnalysis.TwistedTorus.circleLoops`: the perturbation.

## Main results

* `GaugeAnalysis.TwistedTorus.eval_circleLoops`: its values at the two marked connections.
* `GaugeAnalysis.TwistedTorus.not_isInvariant_circleLoops`: it does not descend.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter MeasureTheory
open InstantonWeb InstantonWeb.FlatModel InstantonFloer.Admissible.TorusModel
open FarTopology.Excision
open Manifold.FlatTorus (proj proj_eq_proj_iff contMDiff_proj mfderiv_proj)

noncomputable section

namespace GaugeAnalysis.TwistedTorus

/-- The point at the time `t` of the loop through the point `y` of the disc. -/
def alongThird (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : Coord 3 :=
  pt (y 0 / 4) (y 1 / 4) (t / (2 * Real.pi)) + pt (1 / 2) (1 / 2) 0

/-- The loops depend linearly on time and point, up to a translation. -/
theorem isBoundedLinearMap_alongThird :
    IsBoundedLinearMap ℝ fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      pt (p.2 0 / 4) (p.2 1 / 4) (p.1 / (2 * Real.pi)) := by
  have : IsLinearMap ℝ fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      pt (p.2 0 / 4) (p.2 1 / 4) (p.1 / (2 * Real.pi)) :=
    ⟨fun p q => coord_ext fun k => by fin_cases k <;> simp [add_div],
      fun c p => coord_ext fun k => by fin_cases k <;> simp [mul_div_assoc]⟩
  exact (LinearMap.toContinuousLinearMap (this.mk' _)).isBoundedLinearMap

/-- They are smooth. -/
theorem contDiff_alongThird :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => alongThird p.1 p.2 :=
  isBoundedLinearMap_alongThird.contDiff.add contDiff_const

/-- The loops of the disc stay off the integers of the first two coordinates. -/
theorem alongThird_mem {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) (t : ℝ) :
    alongThird t y ∈ offInteger 0 ∧ alongThird t y ∈ offInteger 1 := by
  have h (k : Fin 2) (m : ℤ) (e : y k / 4 + 1 / 2 = m) : False := by
    have h1 := abs_le.1 ((PiLp.norm_apply_le y k).trans hy)
    have h2 : (0 : ℝ) < m := by linarith
    have h3 : (m : ℝ) < 1 := by linarith
    have h4 : 0 < m := by exact_mod_cast h2
    have h5 : m < 1 := by exact_mod_cast h3
    omega
  exact ⟨fun m e => h 0 m (by simpa [alongThird] using e),
    fun m e => h 1 m (by simpa [alongThird] using e)⟩

/-- The real part of the holonomy in the lift round these loops. -/
def circleDatum : CylinderDatum atlas univ dualCircle where
  l := 1
  q _ t y := proj (alongThird t y)
  marked _ := true
  h := TorusTurn.loopDatum.h
  μ := TorusTurn.loopDatum.μ
  contMDiff_q _ := (contMDiff_proj ∞).comp contDiff_alongThird.contMDiff
  periodic_q _ y t := by
    refine proj_eq_proj_iff.2 fun k => ?_
    fin_cases k
    · exact ⟨0, by simp [alongThird]⟩
    · exact ⟨0, by simp [alongThird]⟩
    · refine ⟨-1, ?_⟩
      simp [alongThird, add_div]
  immersion_q _ t y _ := by
    have h1 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => alongThird p.1 p.2)
        isBoundedLinearMap_alongThird.toContinuousLinearMap (t, y) :=
      isBoundedLinearMap_alongThird.hasFDerivAt.add_const _
    have h2 := mfderiv_comp (t, y) (((contMDiff_proj ∞) (alongThird t y)).mdifferentiableAt
      (by simp)) h1.differentiableAt.mdifferentiableAt
    show Function.Injective (mfderiv _ (𝓡 3)
      (proj ∘ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => alongThird p.1 p.2) (t, y))
    rw [h2, mfderiv_eq_fderiv, h1.fderiv, mfderiv_proj]
    intro p q h
    have h0 (k : Fin 3) := congrArg (fun z : Coord 3 => z k)
      (show pt (p.2 0 / 4) (p.2 1 / 4) (p.1 / (2 * Real.pi)) =
        pt (q.2 0 / 4) (q.2 1 / 4) (q.1 / (2 * Real.pi)) from h)
    refine Prod.ext ?_ (PiLp.ext fun k => ?_)
    · have := h0 2
      simpa [div_left_inj' Real.two_pi_pos.ne'] using this
    · fin_cases k
      · simpa using h0 0
      · simpa using h0 1
  regular_q _ _ _ _ := id
  marked_q _ t y _ hy := ⟨mem_univ _, fun h =>
    (notMem_offInteger_of_proj_mem h).1 (alongThird_mem hy t).1⟩
  base_q _ _ _ _ := rfl
  contDiff_h := TorusTurn.loopDatum.contDiff_h
  invariant_h := TorusTurn.loopDatum.invariant_h
  contDiff_μ := TorusTurn.loopDatum.contDiff_μ
  nonneg_μ := TorusTurn.loopDatum.nonneg_μ
  support_μ := TorusTurn.loopDatum.support_μ
  integral_μ := TorusTurn.loopDatum.integral_μ

/-- A lift of a loop differs from it by a constant. -/
theorem eventually_lift_sub_eq {y : EuclideanSpace ℝ (Fin 2)} {γ : ℝ → Coord 3} {a b t₀ : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (h : ∀ t ∈ Icc a b, proj (γ t) = proj (alongThird t y))
    (ht : t₀ ∈ Icc a b) : ∀ᶠ t in 𝓝[Icc a b] t₀,
      γ t - alongThird t y = γ t₀ - alongThird t₀ y := by
  have hl : Continuous fun t => alongThird t y :=
    contDiff_alongThird.continuous.comp (f := fun t : ℝ => (t, y)) (by fun_prop)
  have hc : ContinuousWithinAt (fun t => γ t - alongThird t y) (Icc a b) t₀ :=
    (hγ t₀ ht).sub hl.continuousWithinAt
  filter_upwards [hc.eventually_mem (Metric.ball_mem_nhds _ one_pos), self_mem_nhdsWithin]
    with t hb ht'
  refine coord_ext fun k => ?_
  obtain ⟨m, hm⟩ := proj_eq_proj_iff.1 (h t ht').symm k
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 (h t₀ ht).symm k
  have hd : ‖(γ t - alongThird t y - (γ t₀ - alongThird t₀ y)) k‖ < 1 :=
    lt_of_le_of_lt (PiLp.norm_apply_le _ k) (mem_ball_iff_norm.1 hb)
  rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, hm, hn, Real.norm_eq_abs, ← Int.cast_sub,
    ← Int.cast_abs] at hd
  have : m - n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hd)
  rw [PiLp.sub_apply, PiLp.sub_apply, hm, hn, sub_eq_zero.1 this]

/-- The frame of a piece depends on the first two coordinates only. -/
theorem circleFrame_congr (p : atlas.Index × Set (Coord 3)) {x y : Coord 3} (h0 : x 0 = y 0)
    (h1 : x 1 = y 1) : circleFrame p x = circleFrame p y := by
  simp only [circleFrame, pieceSign, cornerSign, frameJI, h0, h1]

/-- The quaternion of a rotation of zero speed. -/
theorem spinValue_zero_end : spinValue (0 : End3) = 0 := by
  ext <;> simp [spin_re, spin_imI, spin_imJ, spin_imK]

/-- The third coordinate over a point of a loop, less the time, is an integer. -/
theorem exists_int_third {y : EuclideanSpace ℝ (Fin 2)} {t : ℝ} {x z : Coord 3}
    (hx : proj x = proj (alongThird 0 y)) (hz : proj z = proj (alongThird t y)) :
    ∃ n : ℤ, z 2 - x 2 - t / (2 * Real.pi) = n := by
  obtain ⟨m, hm⟩ := proj_eq_proj_iff.1 hx 2
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 hz 2
  refine ⟨m - n, ?_⟩
  simp [alongThird] at hm hn
  push_cast
  linarith

/-- **The holonomy round the loops** is `1` in the lift of the circle, and `-1` in the lift with the
sign changed along the third period. -/
theorem isSpinHolonomy_alongThird {L : SpinLift bundle (univ \ (∅ ∪ dualCircle))} (ε : ℕ)
    (hL : ∀ p q x y, L.lift p q x y =
      periodSign x y ^ ε • (circleFrame q y * (circleFrame p x)⁻¹))
    {y : EuclideanSpace ℝ (Fin 2)} (p : atlas.Index × Set (Coord 3)) {x : Coord 3}
    (hx : proj x = proj (alongThird 0 y)) :
    IsSpinHolonomy L 0 (fun t => proj (alongThird t y)) p x ((-1 : ℝ) ^ ε • 1) := by
  refine ⟨fun t q z => parity (z 2 - x 2 - t / (2 * Real.pi)) ^ ε •
    (circleFrame q z * (circleFrame p x)⁻¹), ?_, ?_, ?_, ?_⟩
  · simp [mul_inv_cancel₀ (circleFrame_ne_zero p x), parity]
  · have h : parity (x 2 - x 2 - 2 * Real.pi / (2 * Real.pi)) = -1 := by
      rw [sub_self, zero_sub, div_self Real.two_pi_pos.ne']
      simpa using parity_intCast (-1)
    simp only [h, mul_inv_cancel₀ (circleFrame_ne_zero p x)]
  · intro t _ q _ o _ z _ w _ hz hw
    have hz' : proj z = proj (alongThird t y) := hz
    have hw' : proj w = proj (alongThird t y) := hw
    have hzw : ∃ n : ℤ, (w - z) 2 = n := by
      simpa using proj_eq_proj_iff.1 (hz'.trans hw'.symm) 2
    have e : w 2 - x 2 - t / (2 * Real.pi) = (w - z) 2 + (z 2 - x 2 - t / (2 * Real.pi)) := by
      simp
      ring
    show parity _ ^ ε • _ = L.lift q o z w * _
    rw [hL, e, parity_add hzw (exists_int_third hx hz'), mul_pow, smul_mul_smul_comm, mul_assoc,
      inv_mul_cancel_left₀ (circleFrame_ne_zero _ _)]
    rfl
  · intro a b q γ _ _ _ hγ h
    have hγ' := fun t ht => (h t ht).2
    have key (t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b) : ∀ᶠ t in 𝓝[Icc a b] t₀,
        parity (γ t 2 - x 2 - t / (2 * Real.pi)) ^ ε •
            (circleFrame q (γ t) * (circleFrame p x)⁻¹) =
          parity (γ t₀ 2 - x 2 - t₀ / (2 * Real.pi)) ^ ε •
            (circleFrame q (γ t₀) * (circleFrame p x)⁻¹) := by
      filter_upwards [eventually_lift_sub_eq hγ.continuousOn hγ' ht₀] with t ht
      have hk (k : Fin 3) := congrArg (fun z : Coord 3 => z k) ht
      have h0 := hk 0
      have h1 := hk 1
      have h2 := hk 2
      simp [alongThird] at h0 h1 h2
      rw [circleFrame_congr q h0 h1, show γ t 2 - x 2 - t / (2 * Real.pi) =
        γ t₀ 2 - x 2 - t₀ / (2 * Real.pi) by linarith]
    refine ⟨fun t ht => (continuousWithinAt_const.congr_of_eventuallyEq (key t ht) rfl),
      fun t ht => ?_⟩
    have hn : Icc a b ∈ 𝓝 t := mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
    have h0 := (hasDerivAt_const t (parity (γ t 2 - x 2 - t / (2 * Real.pi)) ^ ε •
      (circleFrame q (γ t) * (circleFrame p x)⁻¹))).congr_of_eventuallyEq
        (nhdsWithin_eq_nhds.2 hn ▸ key t (Ioo_subset_Icc_self ht))
    simpa [spinValue_zero_end] using h0

/-- The perturbation by this cylinder function. -/
def circleLoops : Perturbation atlas univ dualCircle := [((1 : ℝ), circleDatum)]

/-- Its value at the flat connection with a lift of constant holonomy round the loops. -/
theorem eval_circleLoops {L : SpinLift bundle (univ \ (∅ ∪ dualCircle))} (ε : ℕ)
    (hL : ∀ p q x y, L.lift p q x y =
      periodSign x y ^ ε • (circleFrame q y * (circleFrame p x)⁻¹)) :
    circleLoops.eval L 0 = (-1 : ℝ) ^ ε := by
  have hv (y : EuclideanSpace ℝ (Fin 2)) :
      circleDatum.value L 0 y * circleDatum.μ y = (-1 : ℝ) ^ ε * circleDatum.μ y := by
    by_cases hy : ‖y‖ ≤ 1
    · obtain ⟨p, hp, x, hx, hpx⟩ := L.exists_piece _ (marked_mem circleDatum (k := (0 : Fin 1))
        rfl hy 0)
      obtain ⟨R, hR⟩ := exists_isHolonomy circleDatum isConnection_zero (0 : Fin 1) hy
        ((L.isOpen_piece p hp).2 x hx).1 hpx
      rw [value_eq_of_isValue circleDatum L isConnection_zero hy (v := (-1 : ℝ) ^ ε)
        ⟨p, x, fun _ => (-1 : ℝ) ^ ε • 1, fun _ => R, ((L.isOpen_piece p hp).2 x hx).1,
          fun _ => ⟨hp, hx⟩, fun k => ?_, ?_⟩]
      · show _ = ((-1 : ℝ) ^ ε • (1 : ℍ[ℝ])).re
        simp
      · exact ⟨hpx, hR, fun _ => isSpinHolonomy_alongThird ε hL p hpx, nofun⟩
    · obtain ⟨r, hr, h⟩ := circleDatum.support_μ
      rw [h y (hr.le.trans (not_le.1 hy).le), mul_zero, mul_zero]
  show (List.map _ [((1 : ℝ), circleDatum)]).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
    CylinderDatum.eval, hv, integral_const_mul, circleDatum.integral_μ, mul_one]

/-- **It does not descend** to the quotient by the dual of the torus across: that identifies the
flat connection with the one in the lift with the sign changed. -/
theorem not_isInvariant_circleLoops :
    ¬ IsInvariantPerturbation (dualClasses thirdTorus) circleLoops := fun h => by
  have h1 : circleLoops.eval circleConnection.spin circleConnection.form = (-1 : ℝ) ^ 0 :=
    eval_circleLoops 0 fun p q x y => by
      rw [pow_zero, one_smul]
      rfl
  have h2 : circleLoops.eval flippedConnection.spin flippedConnection.form = (-1 : ℝ) ^ 1 :=
    eval_circleLoops 1 fun p q x y => by
      rw [pow_one]
      rfl
  have h3 := (h1.symm.trans (h _ _ _ isTwistedIso_flipped)).trans h2
  norm_num at h3

end GaugeAnalysis.TwistedTorus

end
