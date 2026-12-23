/-
The saddles between the links of a cube are surfaces.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.PlaneSaddle
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddleGrowth
import Canon.Lemmas.FurtherProofs.SingularCube.TotalSurface

/-!
# The saddles of a cube as surfaces

Two links of a cube which show different pictures in one ball and the same ones elsewhere are joined
by a surface, which is a saddle in this ball and stands still elsewhere.

## Main results

* `FurtherProofs.SingularCube.exists_saddleChart`: in a chart of the ball the saddle lies over the
  zeros of a function on the plane, which increases with the time.
* `FurtherProofs.SingularCube.IsSaddleCube.exists_isSurface`
-/

open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

private theorem monotone_chartLevel (p : ℝ × ℝ) : Monotone fun s => chartLevel s p := by
  intro s s' h
  have h1 := mul_le_mul_of_nonneg_right h (bend_nonneg (2 - 3 * (p.1 ^ 2 + p.2 ^ 2)))
  simp only [chartLevel]
  linarith

/-- **The saddle in a chart** lies over the zeros of a function on the plane. -/
theorem exists_saddleChart : ∃ (κ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)) (F : ℝ × ℂ → ℝ),
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ ∧ Injective κ ∧ (∀ p, ‖κ p‖ ≤ 2) ∧
      (∀ t p, turnEquation 1 (t, κ p) = 0 ↔ F (t, p.1) = 0 ∧ p.2 = 0) ∧
      (∀ t q, ‖q‖ ≤ 1 → turnEquation 1 (t, q) = 0 → q ∈ range κ) ∧ ContDiff ℝ ∞ F ∧
      (∀ t z, F (t, z) = 0 → fderiv ℝ F (t, z) ≠ 0) ∧ (∀ z, Monotone fun t => F (t, z)) ∧
      ∀ᶠ z in cocompact ℂ, ∀ t s, F (t, z) = F (s, z) := by
  have hr : (0 : ℝ) < 5 / 4 := by norm_num
  have hs := OpenPartialHomeomorph.univBall_source (0 : ℂ) (5 / 4)
  have ht := OpenPartialHomeomorph.univBall_target (0 : ℂ) hr
  have hc := OpenPartialHomeomorph.contDiff_univBall (n := ⊤) (c := (0 : ℂ)) (r := 5 / 4)
  have hc' := OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤) (c := (0 : ℂ)) (r := 5 / 4)
  set e := OpenPartialHomeomorph.univBall (0 : ℂ) (5 / 4)
  have he (z) : Bijective (fderiv ℝ e z) := by
    rw [← mfderiv_eq_fderiv]
    exact (isLocalDiffeomorphAt_of_symm_contMDiffOn e hc.contMDiff.contMDiffOn
      (ht ▸ hc'.contMDiffOn) (hs ▸ mem_univ z)).bijective_mfderiv (n := ∞) (by simp)
  have hed (z) := (hc.differentiable (by simp) z).hasFDerivAt
  have hei : Injective e := injOn_univ.1 (hs ▸ e.injOn)
  have hen (z) : ‖e z‖ < 5 / 4 := mem_ball_zero_iff.1 (ht ▸ e.map_source (hs ▸ mem_univ z))
  let H (x : EuclideanSpace ℝ (Fin 2)) : ℝ := chartHeight (x 0, x 1)
  have hH : ContDiff ℝ ∞ H := contDiff_chartHeight.comp (by fun_prop)
  let R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)
  let κ (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) := R (slab H (1 / 10) (e p.1, p.2))
  have hκ (p) : κ p = !₂[chartHeight ((e p.1).re, (e p.1).im) + 1 / 10 * Real.arctan p.2,
      (e p.1).re, (e p.1).im] := by
    ext i
    fin_cases i <;> rfl
  let F (x : ℝ × ℂ) : ℝ := chartLevel (saddleTime x.1) ((e x.2).re, (e x.2).im)
  have hF : ContDiff ℝ ∞ F := by
    have h1 : ContDiff ℝ ∞ fun x : ℝ × ℂ => (e x.2).re :=
      Complex.reCLM.contDiff.comp (hc.comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun x : ℝ × ℂ => (e x.2).im :=
      Complex.imCLM.contDiff.comp (hc.comp contDiff_snd)
    have h3 : ContDiff ℝ ∞ fun x : ℝ × ℂ => saddleTime x.1 := contDiff_saddleTime.comp contDiff_fst
    exact (((h2.pow 2).const_smul (3 : ℝ)).sub ((h1.pow 2).const_smul (3 : ℝ))).add
      (h3.mul (contDiff_bend.comp (contDiff_const.sub
        (((h1.pow 2).add (h2.pow 2)).const_smul (3 : ℝ)))))
  refine ⟨κ, F, fun p => ?_, ?_, fun p => ?_, fun t p => ?_, fun t q hq h => ?_, hF,
    fun t z h h0 => ?_, fun z => ?_, ?_⟩
  · have h1 : HasFDerivAt (fun p : ℂ × ℝ => (e p.1, p.2))
        ((fderiv ℝ e p.1).prodMap (.id ℝ ℝ)) p := (hed p.1).prodMap p (hasFDerivAt_id p.2)
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (fun p : ℂ × ℝ => (e p.1, p.2)) p :=
      Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
        (.of_forall fun _ => ((hc.comp contDiff_fst).prodMk contDiff_snd).contDiffAt) h1
        ((he p.1).prodMap bijective_id)
    exact (h2.comp _ _ (isLocalDiffeomorph_slab hH (by norm_num) _)).comp _ _
      (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)
  · exact R.injective.comp ((injective_slab (by norm_num)).comp fun p q h =>
      Prod.ext (hei (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)
  · have h1 := chartHeight_sq_le ((e p.1).re, (e p.1).im)
    have h2 : (e p.1).re ^ 2 + (e p.1).im ^ 2 < 25 / 16 := by
      have h3 := Complex.sq_norm_sub_sq_re (e p.1)
      nlinarith [hen p.1, norm_nonneg (e p.1)]
    have h3 : Real.arctan p.2 ^ 2 ≤ 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sq_le_sq, abs_two, abs_le]
      constructor
      · linarith [Real.neg_pi_div_two_lt_arctan p.2, Real.pi_le_four]
      · linarith [Real.arctan_lt_pi_div_two p.2, Real.pi_le_four]
    rw [hκ, ← abs_norm, ← abs_two, ← sq_le_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    show (chartHeight ((e p.1).re, (e p.1).im) + 1 / 10 * Real.arctan p.2) ^ 2 + (e p.1).re ^ 2 +
      (e p.1).im ^ 2 ≤ 2 ^ 2
    simp only at h1
    nlinarith [sq_nonneg (chartHeight ((e p.1).re, (e p.1).im) - 1 / 10 * Real.arctan p.2)]
  · rw [turnEquation_one_eq_zero_iff, hκ, and_comm]
    simp [F]
  · have h1 := ((turnEquation_one_eq_zero_iff t q).1 h).1
    have h2 : e (e.symm ⟨q 1, q 2⟩) = ⟨q 1, q 2⟩ := by
      refine e.right_inv (ht ▸ mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ (by norm_num : (1 : ℝ) < _)))
      have h2 : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      rw [← abs_norm, ← sq_le_one_iff_abs_le_one, Complex.sq_norm, Complex.normSq_mk]
      nlinarith [norm_nonneg q, sq_nonneg (q 0)]
    refine ⟨(e.symm ⟨q 1, q 2⟩, 0), (hκ _).trans ?_⟩
    simp only [h2, ← h1]
    ext i
    fin_cases i <;> simp
  · have h1 : HasFDerivAt F (0 : ℝ × ℂ →L[ℝ] ℝ) (t, z) :=
      h0 ▸ (hF.differentiable (by simp) (t, z)).hasFDerivAt
    have h : chartLevel (saddleTime t) ((e z).re, (e z).im) = 0 := h
    by_cases hz : ((e z).re, (e z).im) = (0 : ℝ × ℝ)
    · obtain ⟨h2, h3⟩ := Prod.mk.inj hz
      have h4 (s : ℝ) : F (s, z) = saddleTime s * 2 := by
        simp [F, chartLevel, h2, h3, bend_of_ge (show (1 / 2 : ℝ) ≤ 2 by norm_num)]
      have h5 := h1.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
      have h6 := (contDiff_saddleTime.differentiable (by simp) t).hasDerivAt.mul_const 2
      have h7 : deriv saddleTime t * 2 = 0 := h6.unique
        (h5.congr_of_eventuallyEq (.of_forall fun s => (h4 s).symm))
      have h8 : saddleTime t * 2 = 0 := (h4 t).symm.trans h
      rcases saddleTime_eq_neg_one_or_one (by linarith : deriv saddleTime t = 0) with h9 | h9 <;>
        linarith
    · have h2 := h1.comp z (hasFDerivAt_prodMk_right t z)
      have h3 := ((contDiff_chartLevel (saddleTime t)).differentiable (by simp)
        ((e z).re, (e z).im)).hasFDerivAt.comp z
          ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt.comp z (hed z))
      have h4 (v) : fderiv ℝ (chartLevel (saddleTime t)) ((e z).re, (e z).im) v = 0 := by
        obtain ⟨w, hw⟩ := (he z).2 (Complex.equivRealProdCLM.symm v)
        have h5 := congrArg (fun L : ℂ →L[ℝ] ℝ => L w) (h3.unique h2)
        simpa [hw] using h5
      have h5 := chartHeight_det_pos hz h
      simp [h4] at h5
  · exact fun s t hst => monotone_chartLevel _ (monotone_saddleTime hst)
  · refine mem_cocompact.2 ⟨e.symm '' closedBall 0 1, ?_, fun z hz t s => ?_⟩
    · refine (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (e.symm.continuousOn.mono ?_)
      rw [e.symm_source, ht]
      exact closedBall_subset_ball (by norm_num)
    · have h1 : 1 < ‖e z‖ := not_le.1 fun h => hz ⟨e z, mem_closedBall_zero_iff.2 h,
        e.left_inv (hs ▸ mem_univ z)⟩
      have h2 : bend (2 - 3 * ((e z).re ^ 2 + (e z).im ^ 2)) = 0 := bend_of_le (by
        have h3 := Complex.sq_norm_sub_sq_re (e z)
        nlinarith)
      simp only [F, chartLevel, h2, mul_zero]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  {N : ℕ} {L : (Fin N → Fin 3) → Set Y} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y}

/-- **The saddle in a ball** is a surface between two links of a cube. -/
theorem IsSaddleCube.exists_isSurface (h : IsSaddleCube L φ) {v w : Fin N → Fin 3} {i : Fin N}
    {j : ZMod 3} (hv : (v i : ZMod 3) = j) (hw : (w i : ZMod 3) = (j - 1 : ZMod 3))
    (hvw : ∀ k ≠ i, v k = w k) {U L₀ : Set Y}
    (hU : Disjoint (φ i '' closedBall 0 2) U) (hL₀ : ∀ y ∈ U, y ∈ L w ↔ y ∈ L₀) {a b : ℝ}
    (ha : a < 1 / 8) (hb : 7 / 8 < b) :
    ∃ D, IsSurface U L₀ D a b (L v) (L w) ∧
      (∀ t, ∀ y ∉ φ i '' closedBall 0 1, (t, y) ∈ D ↔ y ∈ L w) ∧
      ∀ t q, ‖q‖ ≤ 1 → ((t, φ i q) ∈ D ↔ turnEquation j (t, q) = 0) := by
  obtain ⟨κ, F, hκ, hκi, hκn, hκF, hκr, hF, hF', hFm, hFc⟩ := exists_saddleChart
  have hinj {p q} (hp : ‖p‖ ≤ 2) (hq : ‖q‖ ≤ 2) (hpq : φ i p = φ i q) : p = q :=
    h.injOn i (mem_closedBall_zero_iff.2 hp) (mem_closedBall_zero_iff.2 hq) hpq
  have hLv {q} (hq : ‖q‖ ≤ 2) : φ i q ∈ L v ↔ turnEquation j (0, q) = 0 := by
    rw [← hv]
    exact h.mem_iff v i hq
  have hLw {q} (hq : ‖q‖ ≤ 2) : φ i q ∈ L w ↔ turnEquation (j - 1) (0, q) = 0 := by
    rw [← hw]
    exact h.mem_iff w i hq
  -- off the ball the links are the same
  have hoff {y} (hy : y ∉ φ i '' closedBall 0 1) : y ∈ L v ↔ y ∈ L w := by
    by_cases hk : y ∈ ⋃ k, φ k '' closedBall 0 1
    · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hk
      have hq := (mem_closedBall_zero_iff.1 hq).trans one_le_two
      have hki : k ≠ i := by
        rintro rfl
        exact hy ⟨q, ‹_›, rfl⟩
      rw [h.mem_iff v k hq, h.mem_iff w k hq, hvw k hki]
    · exact h.mem_iff_of_notMem v w hk
  set D : Set (ℝ × Y) := {p | p.2 ∉ φ i '' closedBall 0 1 ∧ p.2 ∈ L w ∨
    ∃ q, ‖q‖ ≤ 1 ∧ φ i q = p.2 ∧ turnEquation j (p.1, q) = 0}
  have hD (t : ℝ) (y) (hy : y ∉ φ i '' closedBall 0 1) : (t, y) ∈ D ↔ y ∈ L w := by
    refine ⟨fun h1 => ?_, fun h1 => .inl ⟨hy, h1⟩⟩
    rcases h1 with h1 | ⟨q, hq, rfl, -⟩
    · exact h1.2
    · exact (hy ⟨q, mem_closedBall_zero_iff.2 hq, rfl⟩).elim
  have hD' (t : ℝ) (q) (hq : ‖q‖ ≤ 1) : (t, φ i q) ∈ D ↔ turnEquation j (t, q) = 0 := by
    refine ⟨fun h1 => ?_, fun h1 => .inr ⟨q, hq, rfl, h1⟩⟩
    rcases h1 with h1 | ⟨p, hp, hpq, h1⟩
    · exact (h1.1 ⟨q, mem_closedBall_zero_iff.2 hq, rfl⟩).elim
    · rwa [hinj (hp.trans one_le_two) (hq.trans one_le_two) hpq] at h1
  have hD₂ (t : ℝ) (q) (hq : ‖q‖ ≤ 2) : (t, φ i q) ∈ D ↔ turnEquation j (t, q) = 0 := by
    rcases le_or_gt ‖q‖ 1 with h1 | h1
    · exact hD' t q h1
    · rw [hD t _ ?_, hLw hq]
      · exact turnEquation_eq_zero_congr h1.le _ _ _ _
      · rintro ⟨p, hp, hpq⟩
        have hp := mem_closedBall_zero_iff.1 hp
        rw [← hinj (hp.trans one_le_two) hq hpq] at h1
        exact h1.not_ge hp
  have hDv {t : ℝ} (ht : t ≤ 1 / 8) (y) : (t, y) ∈ D ↔ y ∈ L v := by
    by_cases hy : y ∈ φ i '' closedBall 0 1
    · obtain ⟨q, hq, rfl⟩ := hy
      have hq := mem_closedBall_zero_iff.1 hq
      rw [hD' t q hq, hLv (hq.trans one_le_two), turnEquation_of_le _ ht]
    · exact (hD t y hy).trans (hoff hy).symm
  have hDw {t : ℝ} (ht : 7 / 8 ≤ t) (y) : (t, y) ∈ D ↔ y ∈ L w := by
    by_cases hy : y ∈ φ i '' closedBall 0 1
    · obtain ⟨q, hq, rfl⟩ := hy
      have hq := mem_closedBall_zero_iff.1 hq
      rw [hD' t q hq, hLw (hq.trans one_le_two), turnEquation_of_ge _ ht]
    · exact hD t y hy
  refine ⟨D, ?_, hD, hD'⟩
  -- the saddle in the chart
  let R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Knot.saddleTurn 1).symm.trans (Knot.saddleTurn j)
  have hR (t : ℝ) (q) : turnEquation j (t, R q) = turnEquation 1 (t, q) := by
    simp [turnEquation, R]
  have hRn (p) : ‖R (κ p)‖ ≤ 2 := (R.norm_map _).trans_le (hκn p)
  have hDκ (t : ℝ) (p) : (t, φ i (R (κ p))) ∈ D ↔ F (t, p.1) = 0 ∧ p.2 = 0 := by
    rw [hD₂ t _ (hRn p), hR, hκF]
  have hκ' : IsChartOff U fun p => φ i (R (κ p)) :=
    ⟨fun p => (((hκ p).comp _ _ (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)).comp
      _ _ (h.isLocalDiffeomorph i _)), fun p q hpq => hκi (R.injective (hinj (hRn p) (hRn q) hpq)),
      hU.mono_left (range_subset_iff.2 fun p =>
        mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hRn p)))⟩
  have h0 (t : ℝ) (z : ℂ) : F (t, z) = 0 ↔ (t, φ i (R (κ (z, 0)))) ∈ D := by
    rw [hDκ]
    simp
  have hr (t : ℝ) {y} (hy : y ∉ range fun p => φ i (R (κ p))) : (t, y) ∈ D ↔ y ∈ L v := by
    by_cases hb : y ∈ φ i '' closedBall 0 1
    · obtain ⟨q, hq, rfl⟩ := hb
      have hq := mem_closedBall_zero_iff.1 hq
      have h1 (s : ℝ) : (s, φ i q) ∉ D := fun h1 => by
        rw [hD' s q hq, ← R.apply_symm_apply q, hR] at h1
        obtain ⟨p, hp⟩ := hκr s _ ((R.symm.norm_map q).trans_le hq) h1
        exact hy ⟨p, by simp only [hp, R.apply_symm_apply]⟩
      exact iff_of_false (h1 t) fun h2 => h1 0 ((hDv (by norm_num) _).2 h2)
    · exact (hD t y hb).trans (hoff hb).symm
  refine hκ'.isSurface hF (ha.trans (by linarith)) (fun t _ => hF' t) (.inl hFm)
    (hFc.mono fun z hz t => by rw [hz t a]) ?_ ?_ hDκ (fun p => ?_) (fun p => ?_)
    (fun t y hy => hr t hy) (fun y hy => ?_) ?_ fun y hy => ?_
  · filter_upwards [Iio_mem_nhds ha] with t ht z
    rw [h0, h0, hDv (le_of_lt ht), hDv ha.le]
  · filter_upwards [Ioi_mem_nhds hb] with t ht z
    rw [h0, h0, hDw (le_of_lt ht), hDw hb.le]
  · rw [← hDv ha.le, hDκ]
  · rw [← hDw hb.le, hDκ]
  · rw [← hr b hy, hDw hb.le]
  · obtain ⟨f, hf⟩ := h.exists_isEquation v
    exact fun y => ⟨f, .of_forall fun x => ⟨hf.contMDiff.contMDiffAt, (hf.eq_zero_iff x).symm⟩,
      hf.surjective y⟩
  · exact (hoff fun h1 => hU.le_bot ⟨image_mono (closedBall_subset_closedBall one_le_two) h1,
      hy⟩).trans (hL₀ y hy)

end FurtherProofs.SingularCube
