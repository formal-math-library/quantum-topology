/-
The parity of the slopes of a spanning surface.
-/
import Canon.Lemmas.GordonLitherland.ComplementSide
import Canon.Lemmas.GordonLitherland.SlopeRoots
import Canon.Lemmas.Knot.GordonLitherland.PushIn

/-!
# The parity of slopes

A closed curve off a spanning surface links the whole link evenly, because the solid angle of the
link has a continuous half there.  The transfer number of two components is twice the linking
number of the first with a push-off of the second into the surface, which may be tilted off the
surface; so the transfer numbers of every column add up to a multiple of four.

## Main results

* `Knot.GordonLitherland.even_sum_curveLinkingNumber`,
  `Knot.GordonLitherland.four_dvd_sum_transfer`.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

local instance : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩

namespace Knot.GordonLitherland

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3}

/-- A closed curve off a spanning surface links the whole link evenly. -/
theorem even_sum_curveLinkingNumber (hF : L.IsSpanningSurface F) {z : ℝ → E3}
    (hz : IsLoopIn Fᶜ z) : Even (∑ i, curveLinkingNumber (L i) z) := by
  obtain ⟨ψ, hψc, hψ2⟩ := exists_halfAngle hF
  have hzL : ∀ t, z t ∉ curveSupport fun i => L i := fun t h =>
    hz.mem t (carrier_subset hF h)
  have hc : ContinuousOn (fun t => ψ (z t)) univ :=
    hψc.comp hz.contDiff.continuous.continuousOn fun t _ => hz.mem t
  obtain ⟨ξ, hξ, hξe⟩ := AddCircle.exists_continuousOn_lift_convex convex_univ univ_nonempty hc
  have h1 := AddCircle.liftIncrease_eq
    (Φ := fun t => angleSum (fun _ : Fin n => (1 : ℤ)) (fun i => L i) (z t)) (c := 0)
    (θ := fun t => ξ t + ξ t) ((hξ.add hξ).mono (subset_univ (uIcc 0 (2 * Real.pi))))
    fun t _ => by
      rw [AddCircle.coe_add, hξe t (mem_univ t), add_zero]
      exact hψ2 _ (hz.mem t)
  have h2 := liftIncrease_angleSum_eq_mul (w := fun _ : Fin n => (1 : ℤ)) (a := fun i => L i)
    (fun i => (L.contDiff i).of_le ENat.LEInfty.out) L.periodic
    (hz.contDiff.of_le ENat.LEInfty.out) hz.periodic hzL
  have hends : ((ξ (2 * Real.pi) - ξ 0 : ℝ) : AddCircle (4 * Real.pi)) = 0 := by
    rw [AddCircle.coe_sub, hξe _ (mem_univ _), hξe _ (mem_univ _), hz.periodic.eq, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).1 hends
  rw [zsmul_eq_mul] at hk
  refine ⟨k, ?_⟩
  simp only [Int.cast_one, one_mul] at h2
  rw [h1] at h2
  have h3 : ((∑ i, curveLinkingNumber (L i) z : ℤ) : ℝ) = ((k + k : ℤ) : ℝ) := by
    push_cast
    nlinarith [Real.pi_pos]
  exact_mod_cast h3

/-- Beside a component some loop off the surface has as linking numbers with the components half
the transfer numbers of the column. -/
theorem exists_loop_transfer_eq (hF : L.IsSpanningSurface F) {m : Fin n → Fin n → ℤ}
    (hm : ∀ i j, IsTransferLinkingNumber F (L i) (L j) (m i j)) (k : Fin n) :
    ∃ z, IsLoopIn Fᶜ z ∧ ∀ i, m i k = 2 * curveLinkingNumber (L i) z := by
  obtain ⟨v, hv, hin⟩ := hF.exists_inwardField
  obtain ⟨μ, hμn, hμper, hμ⟩ := hF.exists_periodic_isNormalAlong k (hv k).1 (hv k).2 (hin k)
  set N : ℝ → E3 := fun t => v k t + μ t with hN
  have hNs : ContDiff ℝ ∞ N := (hv k).1.add hμn.1
  have hNp : Function.Periodic N (2 * Real.pi) := fun t => by
    simp only [hN, (hv k).2 t, hμper t]
  have hμN : ∀ t, ⟪μ t, N t⟫ = 1 := fun t => by
    rw [hN, inner_add_right, (hμ t).2.1, real_inner_self_eq_norm_sq, (hμn.2 t).1]
    norm_num
  have hoff := eventually_forall_add_smul_notMem_of_inner_ne_zero
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) hF.2.2.1 hF.2.2.2
    (L.contDiff k).continuous (hF.apply_mem k) hNs.continuous (ν := μ)
    (fun t _ => hμn.2 t) fun t _ => (hμN t).symm ▸ one_ne_zero
  -- tilting
  set w : ℝ → Fin n → ℝ → E3 :=
    fun u l t => if l = k then v l t + u • μ t else v l t with hw
  have hwk : ∀ u t, w u k t = v k t + u • μ t := fun u t => if_pos rfl
  have hwsm : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => w p.1 l p.2 := fun l => by
    simp only [hw]
    split_ifs with h
    · exact ((hv l).1.comp contDiff_snd).add (contDiff_fst.smul (hμn.1.comp contDiff_snd))
    · exact (hv l).1.comp contDiff_snd
  obtain ⟨δ, hδ, hband⟩ := NormalBand.exists_pos_band_family (c := fun _ l => L l) (v := w)
    Real.two_pi_pos (fun l => ((L.contDiff l).comp contDiff_snd).of_le ENat.LEInfty.out)
    (fun l => (hwsm l).of_le ENat.LEInfty.out) (fun _ => L.periodic)
    (fun u l t => by
      simp only [hw]
      split_ifs with h
      · rw [(hv l).2 t, hμper t]
      · rw [(hv l).2 t])
    (fun _ _ _ _ _ _ h => L.injective h)
    (fun u _ l t => (LinearIndependent.pair_iff' (L.deriv_ne_zero l t)).2 fun c h => by
      by_cases hl : l = k
      · subst hl
        rw [hwk] at h
        have h0 := congrArg (fun x => ⟪μ t, x⟫) h
        simp only [real_inner_smul_right, (hμ t).1, mul_zero, inner_add_right, (hμ t).2.1,
          real_inner_self_eq_norm_sq, (hμn.2 t).1, one_pow, mul_one, zero_add] at h0
        exact (hin l t).2 c (by simpa [← h0] using h.symm)
      · exact (hin l t).2 c (by simpa [hw, hl] using h.symm))
  have hpush : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ i, m i k = 2 * curveLinkingNumber (L i) (fun t => L k t + ε • v k t) :=
    eventually_all.2 fun i => hF.eventually_transferLinkingNumber_eq (hm i k) hv hin
  obtain ⟨ε, hε, hεoff, hεp⟩ :=
    ((eventually_mem_set.2 (Ioo_mem_nhdsGT hδ)).and (hoff.and hpush)).exists
  have hNper : Function.Periodic (fun t => L k t + ε • N t) (2 * Real.pi) := fun t => by
    simp only [L.periodic k t, hNp t]
  refine ⟨fun t => L k t + ε • N t,
    ⟨(L.contDiff k).add (hNs.const_smul ε), hNper, fun t => ?_⟩, fun i => ?_⟩
  · obtain ⟨t', ht', e⟩ := hNper.exists_mem_Ico₀ Real.two_pi_pos t
    rw [e]
    exact hεoff t' (Ico_subset_Icc_self ht')
  · rw [hεp i, curveLinkingNumber, curveLinkingNumber]
    congr 3
    have hne : ∀ u s t, L i s ≠ L k t + ε • w (Real.smoothTransition u) k t := fun u s t h => by
      have := ((hband _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩).1 i k s t
        0 ε (by simpa using hδ.le) (abs_le.2 ⟨by linarith [hε.1], hε.2.le⟩)
        (by simpa using h)).2.1
      linarith [hε.1]
    have hfam := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => L i s)
      (g₂ := fun u t => L k t + ε • w (Real.smoothTransition u) k t)
      (((L.contDiff i).comp contDiff_snd).of_le ENat.LEInfty.out)
      ((((L.contDiff k).comp contDiff_snd).add (((hwsm k).comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)).const_smul
          ε)).of_le ENat.LEInfty.out)
      (fun _ => L.periodic i) (fun u t => by
        simp only [hwk, (hv k).2 t, hμper t, L.periodic k t]) hne 0 1
    simpa only [hwk, hN, Real.smoothTransition.zero, Real.smoothTransition.one, zero_smul,
      add_zero, one_smul] using hfam

/-- **The parity of slopes**: every column sum of the transfer numbers is a multiple of four. -/
theorem four_dvd_sum_transfer (hF : L.IsSpanningSurface F) {m : Fin n → Fin n → ℤ}
    (hm : ∀ i j, IsTransferLinkingNumber F (L i) (L j) (m i j)) (k : Fin n) :
    (4 : ℤ) ∣ ∑ i, m i k := by
  obtain ⟨z, hz, hzm⟩ := exists_loop_transfer_eq hF hm k
  obtain ⟨l, hl⟩ := even_sum_curveLinkingNumber hF hz
  refine ⟨l, ?_⟩
  simp only [hzm, ← Finset.mul_sum, hl]
  ring

end Knot.GordonLitherland
