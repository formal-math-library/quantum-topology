/-
Charts of space with the same curves in the third direction.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.Lift

/-!
# Charts with the same curves in the third direction

Two charts of space with the same curves in the third direction differ by the third coordinate.  It
grows when both have the same orientation, and such functions are continued from two sides of a
rectangle to the whole rectangle.

## Main results

* `FurtherNotions.KirbyCable.exists_third`: the third coordinate.
* `FurtherNotions.KirbyCable.exists_grown`: the continuation.
-/

open Set Function Filter Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbyCable

/-- The derivative in the third direction. -/
theorem hasDerivAt_third {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (y x : ℝ) :
    HasDerivAt (fun x => f (0, y, x)) (fderiv ℝ f (0, y, x) (0, 0, 1)) x :=
  (hf.differentiable (by simp) (0, y, x)).hasFDerivAt.comp_hasDerivAt
    (f := fun x : ℝ => ((0 : ℝ), y, x)) x
    ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))

/-- Two functions that grow in the third direction near two sides of a rectangle are continued to
one function that grows in the rectangle. -/
theorem exists_grown {P : Bool → ℝ × ℝ × ℝ → ℝ} (hP : ∀ e, ContDiff ℝ ∞ (P e)) {z : Bool → ℝ}
    (hz : z false < z true)
    (hlt : ∀ y ∈ Icc (0 : ℝ) 1, P false (0, y, z false) < P true (0, y, z true))
    (h : ∀ e, ∀ y ∈ Icc (0 : ℝ) 1, 0 < fderiv ℝ (P e) (0, y, z e) (0, 0, 1)) :
    ∃ L : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ L ∧ (∃ η > 0, ∀ q : ℝ × ℝ × ℝ,
      (q.2.2 < z false + η → L q = P false q) ∧ (z true - η < q.2.2 → L q = P true q)) ∧
      ∀ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (z false) (z true), 0 < fderiv ℝ L (0, y, x) (0, 0, 1) := by
  have hc : ∀ e, Continuous fun q => fderiv ℝ (P e) q (0, 0, 1) := fun e =>
    ((hP e).continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1
    (isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (K := Icc (0 : ℝ) 1)
      (P := fun x y => (0 < fderiv ℝ (P false) (0, y, z false + x) (0, 0, 1) ∧
        0 < fderiv ℝ (P true) (0, y, z true - x) (0, 0, 1)) ∧
        P false (0, y, z false + x) < P true (0, y, z true - x) ∧ z false + x < z true - x)
      fun y hy => by
        have key : ∀ {u v : ℝ × ℝ → ℝ}, Continuous u → Continuous v → u (0, y) < v (0, y) →
            ∀ᶠ p in 𝓝 ((0 : ℝ), y), u p < v p := fun hu hv h =>
          hu.continuousAt.eventually_lt hv.continuousAt h
        refine ((key continuous_const ((hc false).comp (f := fun p : ℝ × ℝ =>
          ((0 : ℝ), p.2, z false + p.1)) (by fun_prop)) ?_).and (key continuous_const
            ((hc true).comp (f := fun p : ℝ × ℝ => ((0 : ℝ), p.2, z true - p.1)) (by fun_prop))
              ?_)).and ((key ((hP false).continuous.comp (f := fun p : ℝ × ℝ =>
          ((0 : ℝ), p.2, z false + p.1)) (by fun_prop)) ((hP true).continuous.comp
            (f := fun p : ℝ × ℝ => ((0 : ℝ), p.2, z true - p.1)) (by fun_prop)) ?_).and
              (key (u := fun p => z false + p.1) (v := fun p => z true - p.1) (by fun_prop)
                (by fun_prop) ?_))
        · simpa using h false y hy
        · simpa using h true y hy
        · simpa using hlt y hy
        · simpa using hz)
  set c := z false
  set d := z true
  have H' : ∀ x ∈ Icc 0 (ε / 2), ∀ y ∈ Icc (0 : ℝ) 1, _ := fun x hx =>
    H (y := x) (by rw [Real.dist_0_eq_abs, abs_of_nonneg hx.1]; linarith [hx.2])
  have hη : 0 < ε / 2 := half_pos hε
  generalize ε / 2 = η at H' hη
  have hcd : c + η < d - η := (H' η ⟨hη.le, le_rfl⟩ 0 (by norm_num)).2.2
  let A : ℝ → ℝ := fun y => P false (0, y, c + η)
  let B : ℝ → ℝ := fun y => P true (0, y, d - η)
  have hA : ContDiff ℝ ∞ A := (hP false).comp (by fun_prop)
  have hB : ContDiff ℝ ∞ B := (hP true).comp (by fun_prop)
  let m : ℝ → ℝ := fun y => (B y - A y) / (d - c)
  have hm : ContDiff ℝ ∞ m := (hB.sub hA).div_const _
  let σ : Bool → ℝ → ℝ := fun e =>
    if e then smoothStep (d - η) (d - η / 2) else smoothStep (c + η / 2) (c + η)
  have hσ : ∀ e, ContDiff ℝ ∞ (σ e) := fun e => by cases e <;> exact contDiff_smoothStep _ _
  let M : ℝ × ℝ × ℝ → ℝ := fun q => A q.2.1 + (q.2.2 - c) * m q.2.1
  have hM : ContDiff ℝ ∞ M := (hA.comp contDiff_snd.fst).add
    ((contDiff_snd.snd.sub contDiff_const).mul (hm.comp contDiff_snd.fst))
  let L : ℝ × ℝ × ℝ → ℝ := fun q =>
    P false q + σ false q.2.2 * (M q - P false q) + σ true q.2.2 * (P true q - M q)
  have hL : ContDiff ℝ ∞ L := ((hP false).add (((hσ false).comp contDiff_snd.snd).mul
    (hM.sub (hP false)))).add (((hσ true).comp contDiff_snd.snd).mul ((hP true).sub hM))
  have h0 : ∀ x, x ≤ c + η / 2 → σ false x = 0 := fun x hx => smoothStep_of_le (by linarith) hx
  have h0' : ∀ x, c + η ≤ x → σ false x = 1 := fun x hx => smoothStep_of_ge (by linarith) hx
  have h1 : ∀ x, x ≤ d - η → σ true x = 0 := fun x hx => smoothStep_of_le (by linarith) hx
  have h1' : ∀ x, d - η / 2 ≤ x → σ true x = 1 := fun x hx => smoothStep_of_ge (by linarith) hx
  refine ⟨L, hL, ⟨η / 2, half_pos hη, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩, fun y hy x hx => ?_⟩
  · simp only [L, h0 _ hq.le, h1 q.2.2 (by linarith)]
    ring
  · simp only [L, h0' q.2.2 (by linarith), h1' _ hq.le]
    ring
  have hs : ∀ e, 0 ≤ σ e x ∧ σ e x ≤ 1 := fun e => by
    cases e <;> exact ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hs' : ∀ e, 0 ≤ deriv (σ e) x := fun e => by
    cases e <;> exact deriv_smoothStep_nonneg (by linarith) x
  have hσx : ∀ e, HasDerivAt (σ e) (deriv (σ e) x) x := fun e =>
    ((hσ e).differentiable (by simp) x).hasDerivAt
  have hAB : A y < B y := (H' η ⟨hη.le, le_rfl⟩ y hy).2.1
  have hm0 : 0 < m y := div_pos (sub_pos.2 hAB) (by linarith)
  have hMx : HasDerivAt (fun x => M (0, y, x)) (m y) x :=
    ((((hasDerivAt_id x).sub_const c).mul_const (m y)).const_add (A y)).congr_deriv (one_mul _)
  have hP' := fun e => hasDerivAt_third (hP e) y
  have hLx := ((hP' false x).add ((hσx false).mul (hMx.sub (hP' false x)))).add
    ((hσx true).mul ((hP' true x).sub hMx))
  rw [(hasDerivAt_third hL y x).unique hLx]
  have hM0 : A y ≤ M (0, y, x) := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hx.1) hm0.le)
  have hM1 : M (0, y, x) ≤ B y := by
    have h2 : (x - c) * m y ≤ (d - c) * m y :=
      mul_le_mul_of_nonneg_right (by linarith [hx.2]) hm0.le
    rw [show (d - c) * m y = B y - A y from mul_div_cancel₀ _ (by linarith)] at h2
    show A y + (x - c) * m y ≤ B y
    linarith
  have hmono : ∀ e, ∀ {a b : ℝ}, (∀ x ∈ Icc a b, 0 < fderiv ℝ (P e) (0, y, x) (0, 0, 1)) →
      MonotoneOn (fun x => P e (0, y, x)) (Icc a b) := fun e a b h2 =>
    (strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (hP' e x).continuousAt.continuousWithinAt) fun x hx => by
        rw [(hP' e x).deriv]
        exact h2 x (interior_subset hx)).monotoneOn
  have hD0 : ∀ x ∈ Icc c (c + η), 0 < fderiv ℝ (P false) (0, y, x) (0, 0, 1) := fun x hx => by
    simpa using (H' (x - c) ⟨by linarith [hx.1], by linarith [hx.2]⟩ y hy).1.1
  have hD1 : ∀ x ∈ Icc (d - η) d, 0 < fderiv ℝ (P true) (0, y, x) (0, 0, 1) := fun x hx => by
    simpa using (H' (d - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ y hy).1.2
  simp only [Pi.sub_apply]
  rcases lt_or_ge x (d - η) with h2 | h2
  · have h3 : deriv (σ true) x = 0 := deriv_smoothStep_of_lt (by linarith) h2
    rw [h3, h1 x h2.le]
    rcases le_or_gt x (c + η) with h4 | h4
    · have h5 := hD0 x ⟨hx.1, h4⟩
      have h6 : P false (0, y, x) ≤ A y :=
        hmono false hD0 ⟨hx.1, h4⟩ ⟨by linarith, le_rfl⟩ h4
      have h7 := mul_nonneg (hs' false) (sub_nonneg.2 (h6.trans hM0))
      have h8 := (convex_Ioi (0 : ℝ)).add_smul_sub_mem h5 hm0 (hs false)
      rw [smul_eq_mul, mem_Ioi] at h8
      linarith
    · have h5 : deriv (σ false) x = 0 := deriv_smoothStep_of_gt (by linarith) h4
      rw [h5, h0' x h4.le]
      linarith
  · have h3 : deriv (σ false) x = 0 := deriv_smoothStep_of_gt (by linarith) (by linarith)
    rw [h3, h0' x (by linarith)]
    have h5 := hD1 x ⟨h2, hx.2⟩
    have h6 : B y ≤ P true (0, y, x) :=
      hmono true hD1 ⟨le_rfl, by linarith⟩ ⟨h2, hx.2⟩ h2
    have h7 := mul_nonneg (hs' true) (sub_nonneg.2 (hM1.trans h6))
    have h8 := (convex_Ioi (0 : ℝ)).add_smul_sub_mem hm0 h5 (hs true)
    rw [smul_eq_mul, mem_Ioi] at h8
    linarith

/-- **Curves in the third direction.**  When the chart `C` and the chart `F` have the same curves in
the third direction, `C` is `F` with another third coordinate, which grows. -/
theorem exists_third {F C : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {O K : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) (hinj : InjOn F O) (hdet : ∀ q ∈ O, 0 < det3 (fderiv ℝ F q (1, 0, 0))
      (fderiv ℝ F q (0, 1, 0)) (fderiv ℝ F q (0, 0, 1))) (hC : ContDiff ℝ ∞ C)
    (hdet' : ∀ q, 0 < det3 (fderiv ℝ C q (1, 0, 0)) (fderiv ℝ C q (0, 1, 0))
      (fderiv ℝ C q (0, 0, 1))) (hK : IsClosed K)
    (h : ∀ᶠ q in 𝓝ˢ K, ∃ p, (q.1, q.2.1, p) ∈ O ∧ F (q.1, q.2.1, p) = C q) :
    ∃ P : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ P ∧ ∀ᶠ q in 𝓝ˢ K, (q.1, q.2.1, P q) ∈ O ∧
      F (q.1, q.2.1, P q) = C q ∧ 0 < fderiv ℝ P q (0, 0, 1) := by
  obtain ⟨hFO, hG⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hO hF hinj fun x hx => by
    have h1 := injective_of_det3_pos _ (hdet x hx)
    exact ⟨h1, LinearMap.injective_iff_surjective.1 h1⟩
  obtain ⟨U, hU, hKU, hUW⟩ := mem_nhdsSet_iff_exists.1 h
  have key : ∀ q ∈ U, C q ∈ F '' O ∧ (q.1, q.2.1, (invFunOn F O (C q)).2.2) ∈ O ∧
      F (q.1, q.2.1, (invFunOn F O (C q)).2.2) = C q := fun q hq => by
    obtain ⟨p, hp, hpq⟩ := hUW hq
    have h1 : invFunOn F O (C q) = (q.1, q.2.1, p) := by
      rw [← hpq]
      exact hinj.leftInvOn_invFunOn hp
    rw [h1]
    exact ⟨⟨_, hp, hpq⟩, hp, hpq⟩
  have hP₀ : ContDiffOn ℝ ∞ (fun q => (invFunOn F O (C q)).2.2) U :=
    contDiff_snd.snd.comp_contDiffOn (hG.comp hC.contDiffOn fun q hq => (key q hq).1)
  obtain ⟨P, hP, hPe⟩ := FieldTheoryResults.Orbifold.Rigidity.exists_contDiff_eventuallyEq hK hU hKU hP₀
  refine ⟨P, hP, eventually_nhdsSet_iff_forall.2 fun x hx => ?_⟩
  have h2 : ∀ᶠ q in 𝓝 x, (q.1, q.2.1, P q) ∈ O ∧ F (q.1, q.2.1, P q) = C q := by
    filter_upwards [hPe x hx, hU.mem_nhds (hKU hx)] with q h1 h2
    rw [h1]
    exact (key q h2).2
  filter_upwards [eventually_eventually_nhds.2 h2] with q hq
  obtain ⟨h3, h4⟩ := hq.self_of_nhds
  refine ⟨h3, h4, ?_⟩
  let A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, q.2.1, P q)
  have hA : HasFDerivAt A ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (fderiv ℝ P q))) q :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fst.prodMk (hP.differentiable (by simp) q).hasFDerivAt)
  have hFq : HasFDerivAt F (fderiv ℝ F (A q)) (A q) :=
    ((hF.contDiffAt (hO.mem_nhds h3)).differentiableAt (by simp)).hasFDerivAt
  have h5 := (hFq.comp q hA).congr_of_eventuallyEq (hq.mono fun q hq => hq.2.symm)
  have h6 := hdet' q
  rw [h5.fderiv] at h6
  simp only [ContinuousLinearMap.comp_apply] at h6
  rw [det3_map] at h6
  have h7 := (pos_iff_pos_of_mul_pos h6).1 (hdet _ h3)
  simpa [det3] using h7

end FurtherNotions.KirbyCable

end
