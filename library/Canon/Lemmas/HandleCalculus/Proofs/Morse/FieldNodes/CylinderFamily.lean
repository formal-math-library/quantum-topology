/-
Families of maps of the cylinder near the zero section.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Families of periodic maps which embed the zero section

A family of maps of the cylinder which commute with the period and, for each parameter of the
unit interval, carry the zero section to itself injectively modulo the period with injective
differential there, embeds a cylinder of one radius for all these parameters.

## Main results

* `HandleCalculus.Cerf.exists_radius_embedding`: the radius.
-/

noncomputable section

open Set Filter Function Metric
open scoped ContDiff Topology Real

namespace HandleCalculus.Cerf

variable {G : ℝ × ℝ × ℂ → ℝ × ℂ}

/-- Whole periods come out of a map commuting with the period. -/
theorem apply_add_int_period (hper : ∀ u s a, G (u, s + 2 * π, a) = G (u, s, a) + (2 * π, 0))
    (u s : ℝ) (a : ℂ) (k : ℤ) :
    G (u, s + k * (2 * π), a) = G (u, s, a) + (k * (2 * π), 0) := by
  have h : Periodic (fun t => G (u, t, a) - (t, 0)) (2 * π) := fun t => by
    simp only [hper]; ext <;> simp
  have e := (h.int_mul k) s
  simp only [sub_eq_iff_eq_add] at e
  rw [e]
  ext <;> simp
  ring

/-- The translation by whole periods. -/
private theorem comp_shift (hper : ∀ u s a, G (u, s + 2 * π, a) = G (u, s, a) + (2 * π, 0))
    (k : ℤ) (z : ℝ × ℝ × ℂ) :
    G z = G (z + (0, ((k : ℝ) * (2 * π), (0 : ℂ)))) - ((k : ℝ) * (2 * π), 0) := by
  obtain ⟨u, s, a⟩ := z
  simp only [Prod.mk_add_mk, add_zero, apply_add_int_period hper, add_sub_cancel_right]

/-- For all parameters in the unit interval one radius of the cylinder is embedded. -/
theorem exists_radius_embedding (hper : ∀ u s a, G (u, s + 2 * π, a) = G (u, s, a) + (2 * π, 0))
    (hsm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, ∀ᶠ z in 𝓝 ((u, s, 0) : ℝ × ℝ × ℂ), ContDiffAt ℝ ∞ G z)
    (hzero : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, (G (u, s, 0)).2 = 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t : ℝ, ∀ k : ℤ,
      (G (u, s, 0)).1 - (G (u, t, 0)).1 = k * (2 * π) → s - t = k * (2 * π))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
      Injective ((fderiv ℝ G (u, s, 0)).comp (.inr ℝ ℝ (ℝ × ℂ)))) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ s a, ‖a‖ < δ → ContDiffAt ℝ ∞ G (u, s, a) ∧ ‖(G (u, s, a)).2‖ < 1 ∧
        Injective ((fderiv ℝ G (u, s, a)).comp (.inr ℝ ℝ (ℝ × ℂ)))) ∧
      ∀ s t a b, ‖a‖ < δ → ‖b‖ < δ → (G (u, s, a)).2 = (G (u, t, b)).2 → ∀ k : ℤ,
        (G (u, s, a)).1 - (G (u, t, b)).1 = k * (2 * π) →
          a = b ∧ ∃ m : ℤ, s - t = m * (2 * π) := by
  -- representatives of all angles
  have hrep : ∀ s : ℝ, ∃ k : ℤ, s - k * (2 * π) ∈ Icc 0 (2 * π) := fun s => by
    have h : 0 < 2 * π := by positivity
    refine ⟨⌊s / (2 * π)⌋, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right (Int.floor_le (s / (2 * π))) h.le
      rw [div_mul_cancel₀ _ h.ne'] at this
      linarith
    · have := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (s / (2 * π))).le h.le
      rw [div_mul_cancel₀ _ h.ne', add_mul, one_mul] at this
      linarith
  let ι : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ := .inr ℝ ℝ (ℝ × ℂ)
  have h1 : ∀ᶠ a in 𝓝 (0 : ℂ), ∀ us ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * π),
      ContDiffAt ℝ ∞ G (us.1, us.2, a) ∧ ‖(G (us.1, us.2, a)).2‖ < 1 ∧
        Injective ((fderiv ℝ G (us.1, us.2, a)).comp ι) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun a us => ContDiffAt ℝ ∞ G (us.1, us.2, a) ∧ ‖(G (us.1, us.2, a)).2‖ < 1 ∧
        Injective ((fderiv ℝ G (us.1, us.2, a)).comp ι)) fun us hus => ?_
    set j : ℂ × ℝ × ℝ → ℝ × ℝ × ℂ := fun q => (q.2.1, q.2.2, q.1)
    have hj : Tendsto j (𝓝 (0, us)) (𝓝 (us.1, us.2, 0)) :=
      (show Continuous j by fun_prop).tendsto (0, us)
    have hat := (hsm us.1 hus.1 us.2).self_of_nhds
    have hn : ∀ᶠ z in 𝓝 ((us.1, us.2, 0) : ℝ × ℝ × ℂ), ‖(G z).2‖ < 1 :=
      hat.continuousAt.snd.norm.eventually (eventually_lt_nhds (show ‖(G (us.1, us.2, 0)).2‖ < 1 by
        rw [hzero us.1 hus.1 us.2, norm_zero]; exact one_pos))
    have hcd : ContinuousAt (fun z => (fderiv ℝ G z).comp ι) (us.1, us.2, 0) :=
      (hat.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
    exact hj.eventually ((hsm us.1 hus.1 us.2).and (hn.and
      (hcd.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds (hd us.1 hus.1 us.2)))))
  have h2 : ∀ᶠ ab in 𝓝 (0 : ℂ × ℂ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * π) ×ˢ Icc 0 (2 * π),
      (G (q.1, q.2.1, ab.1)).2 = (G (q.1, q.2.2, ab.2)).2 →
        ∀ k : ℤ, (G (q.1, q.2.1, ab.1)).1 - (G (q.1, q.2.2, ab.2)).1 = k * (2 * π) →
          ab.1 = ab.2 ∧ ∃ m : ℤ, q.2.1 - q.2.2 = m * (2 * π) := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      |>.eventually_forall_of_forall_eventually
      (P := fun (ab : ℂ × ℂ) (q : ℝ × ℝ × ℝ) => (G (q.1, q.2.1, ab.1)).2 = (G (q.1, q.2.2, ab.2)).2 →
        ∀ k : ℤ, (G (q.1, q.2.1, ab.1)).1 - (G (q.1, q.2.2, ab.2)).1 = k * (2 * π) →
          ab.1 = ab.2 ∧ ∃ m : ℤ, q.2.1 - q.2.2 = m * (2 * π)) fun q hq => ?_
    obtain ⟨u, s, t⟩ := q
    obtain ⟨hu, -, -⟩ := hq
    set l := 𝓝 ((0 : ℂ × ℂ), (u, s, t))
    have ha : Tendsto (fun q : (ℂ × ℂ) × ℝ × ℝ × ℝ => ((q.2.1, q.2.2.1, q.1.1) : ℝ × ℝ × ℂ)) l
        (𝓝 (u, s, 0)) := Continuous.tendsto' (by fun_prop) _ _ rfl
    have hb : Tendsto (fun q : (ℂ × ℂ) × ℝ × ℝ × ℝ => ((q.2.1, q.2.2.2, q.1.2) : ℝ × ℝ × ℂ)) l
        (𝓝 (u, t, 0)) := Continuous.tendsto' (by fun_prop) _ _ rfl
    have hGa := ((hsm u hu s).self_of_nhds.continuousAt).fst.tendsto.comp ha
    have hGb := ((hsm u hu t).self_of_nhds.continuousAt).fst.tendsto.comp hb
    by_cases he : Circle.exp (G (u, s, 0)).1 = Circle.exp (G (u, t, 0)).1
    swap
    · -- far apart on the circle
      obtain ⟨U, V, hU, hV, hsU, htV, hUV⟩ := t2_separation he
      filter_upwards [((map_continuous Circle.exp).continuousAt.tendsto.comp hGa).eventually
          (hU.mem_nhds hsU),
        ((map_continuous Circle.exp).continuousAt.tendsto.comp hGb).eventually (hV.mem_nhds htV)]
        with q h1 h2 _ k hk
      refine absurd h2 (disjoint_left.1 hUV ?_)
      simp only [comp_apply] at h1 ⊢
      have heq : Circle.exp (G (q.2.1, q.2.2.1, q.1.1)).1 =
          Circle.exp (G (q.2.1, q.2.2.2, q.1.2)).1 := Circle.exp_eq_exp.2 ⟨k, by linarith⟩
      rw [← heq]
      exact h1
    · -- the same point of the circle: a local inverse
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      have hst : s - t = m * (2 * π) := hinj u hu s t m (by linarith)
      set Φ : ℝ × ℝ × ℂ → ℝ × ℝ × ℂ := fun z => (z.1, G z)
      have hGs := ((hsm u hu s).self_of_nhds.hasStrictFDerivAt (by simp))
      have hΦ := hasStrictFDerivAt_fst.prodMk hGs
      set D := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod (fderiv ℝ G (u, s, 0))
      have hDi : Injective D := (injective_iff_map_eq_zero D).2 fun z hz => by
        obtain ⟨z1, z2⟩ := z
        simp only [D, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          Prod.mk_eq_zero] at hz
        obtain ⟨rfl, hz2⟩ := hz
        have : z2 = 0 := hd u hu s (show fderiv ℝ G (u, s, 0) (0, z2) = fderiv ℝ G (u, s, 0) (0, 0)
          by rw [hz2, Prod.mk_zero_zero, map_zero])
        rw [this]; rfl
      let e : (ℝ × ℝ × ℂ) ≃L[ℝ] ℝ × ℝ × ℂ :=
        (LinearEquiv.ofInjectiveEndo D.toLinearMap hDi).toContinuousLinearEquiv
      have hΦe : HasStrictFDerivAt Φ (e : (ℝ × ℝ × ℂ) →L[ℝ] _) (u, s, 0) := by
        refine hΦ.congr_fderiv (ContinuousLinearMap.ext fun z => rfl)
      have hW := (hΦe.toOpenPartialHomeomorph Φ).open_source.mem_nhds
        hΦe.mem_toOpenPartialHomeomorph_source
      have hWi := (hΦe.toOpenPartialHomeomorph Φ).injOn
      have hb' : Tendsto (fun q : (ℂ × ℂ) × ℝ × ℝ × ℝ =>
          ((q.2.1, q.2.2.2 + m * (2 * π), q.1.2) : ℝ × ℝ × ℂ)) l (𝓝 (u, s, 0)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by
          show ((u, t + m * (2 * π), (0 : ℂ)) : ℝ × ℝ × ℂ) = (u, s, 0)
          rw [show t + m * (2 * π) = s by linarith])
      have hdiff : ∀ᶠ q in l, |(G (q.2.1, q.2.2.1, q.1.1)).1 -
          (G (q.2.1, q.2.2.2, q.1.2)).1 - m * (2 * π)| < 2 * π := by
        have := ((hGa.sub hGb).sub_const ((m : ℝ) * (2 * π))).abs
        refine this.eventually (eventually_lt_nhds ?_)
        rw [show (G (u, s, 0)).1 - (G (u, t, 0)).1 - m * (2 * π) = 0 by linarith, abs_zero]
        positivity
      filter_upwards [ha.eventually hW, hb'.eventually hW, hdiff] with q h1 h2 h3 hsnd k hk
      rw [hk, ← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h3
      have hkm : k = m := by
        have h4 : |((k - m : ℤ) : ℝ)| < 1 := by
          push_cast
          exact lt_of_mul_lt_mul_right (by linarith) (by positivity : (0 : ℝ) ≤ 2 * π)
        rw [← Int.cast_abs] at h4
        have : |k - m| < 1 := by exact_mod_cast h4
        rw [Int.abs_lt_one_iff] at this
        omega
      have e1 := hWi h1 h2 (show ((q.2.1, G (q.2.1, q.2.2.1, q.1.1)) : ℝ × ℝ × ℂ) =
          (q.2.1, G (q.2.1, q.2.2.2 + m * (2 * π), q.1.2)) by
        rw [apply_add_int_period hper]
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · simp only [Prod.fst_add]; rw [← hkm]; linarith
        · simp only [Prod.snd_add, add_zero]; exact hsnd)
      simp only [Prod.mk.injEq, true_and] at e1
      exact ⟨e1.2, m, by linarith [e1.1]⟩
  obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨δ₂, hδ₂, hb2⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu => ⟨fun s a ha => ?_, fun s t a b ha hb hsnd k hk => ?_⟩⟩
  · obtain ⟨k, hk⟩ := hrep s
    obtain ⟨g1, g2, g3⟩ := hb1 (by rw [dist_zero_right]; exact ha.trans_le (min_le_left _ _))
      (u, s - k * (2 * π)) ⟨hu, hk⟩
    set c : ℝ × ℝ × ℂ := (0, (((-k : ℤ) : ℝ) * (2 * π), (0 : ℂ)))
    have eG : G = fun z => G (z + c) - (((-k : ℤ) : ℝ) * (2 * π), (0 : ℂ)) :=
      funext fun z => comp_shift hper (-k) z
    have ez : ((u, s, a) : ℝ × ℝ × ℂ) + c = (u, s - k * (2 * π), a) := by
      simp [c, sub_eq_add_neg]
    refine ⟨?_, ?_, ?_⟩
    · rw [eG]
      exact ((ez ▸ g1).comp ((u, s, a) : ℝ × ℝ × ℂ) (contDiffAt_id.add contDiffAt_const)).sub
        contDiffAt_const
    · rw [comp_shift hper (-k) (u, s, a), Prod.snd_sub]
      simpa [ez, c, sub_eq_add_neg] using g2
    · have ed : fderiv ℝ G (u, s, a) = fderiv ℝ G (u, s - k * (2 * π), a) := by
        conv_lhs => rw [eG]
        rw [fderiv_sub_const, fderiv_comp_add_right, ez]
      rw [ed]
      exact g3
  · obtain ⟨ks, hks⟩ := hrep s
    obtain ⟨kt, hkt⟩ := hrep t
    have hab : dist ((a, b) : ℂ × ℂ) 0 < δ₂ := by
      rw [dist_zero_right, Prod.norm_def]
      exact (max_lt ha hb).trans_le (min_le_right _ _)
    set s' := s - ks * (2 * π) with hs'
    set t' := t - kt * (2 * π) with ht'
    have es : G (u, s, a) = G (u, s', a) + (ks * (2 * π), 0) := by
      rw [← apply_add_int_period hper, hs', sub_add_cancel]
    have et : G (u, t, b) = G (u, t', b) + (kt * (2 * π), 0) := by
      rw [← apply_add_int_period hper, ht', sub_add_cancel]
    rw [es, et] at hsnd hk
    simp only [Prod.snd_add, add_zero, Prod.fst_add] at hsnd hk
    obtain ⟨e, m, hm⟩ := hb2 hab (u, s', t') ⟨hu, hks, hkt⟩ hsnd (k - ks + kt) (by
      push_cast; linarith)
    exact ⟨e, m + ks - kt, by push_cast; simp only [hs', ht'] at hm; linarith⟩

end HandleCalculus.Cerf

end
