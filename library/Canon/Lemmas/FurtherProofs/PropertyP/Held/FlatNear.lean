/-
The Chern-Simons function near a flat connection whose harmonic forms commute.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.PeriodMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AnnihilatorUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.Preglue
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Harmonic

/-!
# The Chern-Simons function near a flat connection

If the harmonic forms at a flat connection of a twisted bundle commute at every point, then the flat
connections near it make a manifold with these forms as tangent space, and the difference of the
values of the Chern-Simons function is bounded by the square mean of the curvature.

## Main results

* `FurtherProofs.PropertyP.exists_abs_chernSimons_sub_le`: the bound in the slice.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module FarTopology.InstantonClosed
open FarTopology.InstantonClosed.Casson (starCovCurl_add_smul)
open InstantonFloer.Closed (Form OrientedFrame l2Inner covAdjoint starCovCurl starCurvature
  chernSimons continuous_starCurvature)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The square mean of a form which is bounded by two others. -/
theorem l2Inner_le_of_norm_le {f g h : Form M} (hf : ∀ i, Continuous (f i))
    (hg : ∀ i, Continuous (g i)) (hh : ∀ i, Continuous (h i)) {k : ℝ}
    (H : ∀ i x, ‖f i x‖ ≤ ‖g i x‖ + k * (‖h (i + 1) x‖ + ‖h (i + 2) x‖)) :
    l2Inner e f f ≤ 2 * l2Inner e g g + 8 * k ^ 2 * l2Inner e h h := by
  have hi : ∀ {u : Form M}, (∀ i, Continuous (u i)) →
      Integrable (fun x => ∑ i, ⟪u i x, u i x⟫) (frameVolume e.toFun) := fun hu =>
    integrable_inner_forms e hu hu
  simp only [l2Inner]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi hg).const_mul _)
    ((hi hh).const_mul _)]
  refine integral_mono (hi hf) (((hi hg).const_mul _).add ((hi hh).const_mul _)) fun x => ?_
  simp only [real_inner_self_eq_norm_sq]
  have h1 : ∀ i, ‖f i x‖ ^ 2 ≤ 2 * ‖g i x‖ ^ 2 + 4 * k ^ 2 * ‖h (i + 1) x‖ ^ 2 +
      4 * k ^ 2 * ‖h (i + 2) x‖ ^ 2 := fun i => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (H i x) 2).trans ?_
    nlinarith [sq_nonneg (‖g i x‖ - k * (‖h (i + 1) x‖ + ‖h (i + 2) x‖)),
      mul_nonneg (sq_nonneg k) (sq_nonneg (‖h (i + 1) x‖ - ‖h (i + 2) x‖))]
  have h2 : ∀ m : Fin 3, ∑ i, ‖h (i + m) x‖ ^ 2 = ∑ i, ‖h i x‖ ^ 2 := fun m =>
    Equiv.sum_comp (Equiv.addRight m) fun i => ‖h i x‖ ^ 2
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h2, h2]
  ring

/-- The inner product of two forms is at most the sum of the squares. -/
theorem abs_l2Inner_le_add {f g : Form M} (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    |l2Inner e f g| ≤ l2Inner e f f + l2Inner e g g := by
  have hi : ∀ {u : Form M}, (∀ i, Continuous (u i)) →
      Integrable (fun x => ∑ i, ⟪u i x, u i x⟫) (frameVolume e.toFun) := fun hu =>
    integrable_inner_forms e hu hu
  simp only [l2Inner]
  rw [← integral_add (hi hf) (hi hg), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hi hf).add (hi hg)) (.of_forall fun x => ?_)
  rw [← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h1 := norm_inner_le_norm (𝕜 := ℝ) (f i x) (g i x)
  nlinarith [sq_nonneg (‖f i x‖ - ‖g i x‖), sq_nonneg ‖f i x‖, sq_nonneg ‖g i x‖]

variable [T2Space M]

/-- The Chern-Simons function along a segment. -/
theorem abs_chernSimons_add_sub_le {B b : Form M} (hB : InstantonFloer.Closed.IsConnection B)
    (hb : InstantonFloer.Closed.IsConnection b) {K : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, |l2Inner e (starCurvature e (B + s • b)) b| ≤ K) :
    |chernSimons e (B + b) - chernSimons e B| ≤ K := by
  have hp : IsSmoothPath fun s : ℝ => B + s • b := fun a => by
    show ContMDiff _ _ _ fun p : ℝ × M => B a p.2 + p.1 • b a p.2
    exact ((hB a).1.comp contMDiff_snd).add (contMDiff_fst.smul ((hb a).1.comp contMDiff_snd))
  have hv : ∀ s, formVelocity (fun s : ℝ => B + s • b) s = b := fun s => by
    funext a x
    exact (((hasDerivAt_id s).smul_const (b a x)).const_add (B a x)).deriv.trans (one_smul ℝ _)
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hasDerivAt_chernSimons e hp (fun s => hB.add (hb.smul s)) s).hasDerivWithinAt)
    (C := K) (fun s hs => ?_) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · simpa using h
  · rw [hv, norm_mul, Real.norm_eq_abs (l2Inner _ _ _), norm_neg,
      Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).2 ?_)).trans
      (hK s hs)
    nlinarith [Real.pi_gt_three]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The curvature in the sum of a flat connection and a form. -/
theorem starCurvature_add_of_flat {γ c : Form M} (hγ : InstantonFloer.Closed.IsConnection γ)
    (hγ0 : starCurvature e γ = 0) (hc : InstantonFloer.Closed.IsConnection c) (i : Fin 3) (x : M) :
    starCurvature e (γ + c) i x = starCovCurl e γ c i x + ⁅c (i + 1) x, c (i + 2) x⁆ := by
  have h := starCurvature_add_sub (e := e) hγ hc i x
  rw [hγ0, Pi.zero_apply, Pi.zero_apply, sub_zero] at h
  rw [h, starCovCurl]
  simp only [Ring.lie_def]
  abel

/-- **The Chern-Simons function near a flat connection** whose harmonic forms commute. -/
theorem exists_abs_chernSimons_sub_le {G : Type*} [Group G] [MulAction G M] [Finite G]
    {q : G → ℍ[ℝ]} (ht : IsTwist e.toFun q) {γ : Form M}
    (hγ : InstantonFloer.Closed.IsConnection γ) (hγ0 : starCurvature e γ = 0)
    (hab : ∀ b, IsConnection (𝓡 3) q b → covAdjoint e γ b = 0 → starCovCurl e γ b = 0 →
      ∀ i j x, ⁅b i x, b j x⁆ = 0) :
    ∃ r > 0, ∃ C > 0, ∀ c, IsConnection (𝓡 3) q c → covAdjoint e γ c = 0 → (∀ i x, ‖c i x‖ ≤ r) →
      |chernSimons e (γ + c) - chernSimons e γ| ≤
        C * l2Inner e (starCurvature e (γ + c)) (starCurvature e (γ + c)) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  obtain ⟨C, hC, hnear⟩ := exists_harmonic_near ht hγ
  set V := (frameVolume e.toFun).real univ
  set κ := √(3 * C * V)
  have hκ : 0 ≤ κ := Real.sqrt_nonneg _
  set r := 1 / (8 * (1 + κ) * (1 + C))
  have hr : 0 < r := by positivity
  refine ⟨r, hr, 10 + 4 * C, by positivity, fun c hc hco hcr => ?_⟩
  obtain ⟨a, ha, hao, had, has, hca⟩ := hnear c hc hco
  set v := c - a
  set k := 2 * (1 + κ) * r
  have hv : IsConnection (𝓡 3) q v := fun i => ⟨(hc i).1.sub (ha i).1, fun y => by
    simp [v, (hc i).2.1 y, (ha i).2.1 y], (hc i).2.2.sub (ha i).2.2⟩
  have hac : a + v = c := add_sub_cancel a c
  have hcl : ∀ i, Continuous (v i) := fun i => (hv i).1.continuous
  have har : ∀ i x, ‖a i x‖ ≤ κ * r := fun i x => by
    refine le_of_sq_le_sq ((has i x).trans ?_) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_right_comm, mul_comm 3 C, mul_assoc C, mul_assoc C]
    refine mul_le_mul_of_nonneg_left (((le_abs_self _).trans
      (abs_l2Inner_le hr.le hcr hcr)).trans_eq ?_) hC.le
    ring
  have hbr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i x, ‖⁅(a + s • v) (i + 1) x, (a + s • v) (i + 2) x⁆‖ ≤
      k * (‖v (i + 1) x‖ + ‖v (i + 2) x‖) := fun s hs i x => by
    have h1 : ⁅(a + s • v) (i + 1) x, (a + s • v) (i + 2) x⁆ = s • ⁅a (i + 1) x, v (i + 2) x⁆ +
        s • ⁅v (i + 1) x, (a + s • v) (i + 2) x⁆ := by
      have h2 := hab a ha hao had (i + 1) (i + 2) x
      simp only [Pi.add_apply, Pi.smul_apply, Ring.lie_def, mul_add, add_mul, smul_mul_assoc,
        mul_smul_comm, smul_sub, smul_add] at h2 ⊢
      linear_combination (norm := abel) h2
    have h2 : ‖(a + s • v) (i + 2) x‖ ≤ (1 + κ) * r := by
      have h3 : (a + s • v) (i + 2) x = (1 - s) • a (i + 2) x + s • c (i + 2) x := by
        simp only [v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_sub, sub_smul, one_smul]
        abel
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs.2), Real.norm_of_nonneg hs.1]
      nlinarith [har (i + 2) x, hcr (i + 2) x, norm_nonneg (a (i + 2) x), norm_nonneg (c (i + 2) x),
        hs.1, hs.2]
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1]
    have h4 : ‖⁅a (i + 1) x, v (i + 2) x⁆‖ ≤ k * ‖v (i + 2) x‖ := by
      refine (norm_lie_le _ _).trans ?_
      have := mul_le_mul_of_nonneg_right (har (i + 1) x) (norm_nonneg (v (i + 2) x))
      have := mul_nonneg hr.le (norm_nonneg (v (i + 2) x))
      simp only [k]
      nlinarith
    have h5 : ‖⁅v (i + 1) x, (a + s • v) (i + 2) x⁆‖ ≤ k * ‖v (i + 1) x‖ := by
      refine (norm_lie_le _ _).trans ?_
      have := mul_le_mul_of_nonneg_left h2 (norm_nonneg (v (i + 1) x))
      simp only [k]
      nlinarith
    rw [mul_add, add_comm]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans h5)
      ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans h4)
  have hF : ∀ s : ℝ, ∀ i x, starCurvature e (γ + a + s • v) i x =
      s • starCovCurl e γ v i x + ⁅(a + s • v) (i + 1) x, (a + s • v) (i + 2) x⁆ := fun s i x => by
    rw [add_assoc, starCurvature_add_of_flat hγ hγ0 (ha.closed.add (hv.closed.smul s)),
      starCovCurl_add_smul ha.closed hv.closed, had]
    simp
  have hD : starCovCurl e γ c = starCovCurl e γ v := funext fun i => funext fun x => by
    have h1 := starCovCurl_add_smul (e := e) (A := γ) ha.closed hv.closed 1 i x
    rwa [one_smul, hac, had, Pi.zero_apply, Pi.zero_apply, zero_add, one_smul] at h1
  rw [hD] at hca
  set Q := l2Inner e (starCurvature e (γ + c)) (starCurvature e (γ + c))
  have hDc : ∀ i, Continuous (starCovCurl e γ v i) := fun i => by
    have h1 : starCovCurl e γ v i = fun x => starCurvature e (γ + v) i x - ⁅v (i + 1) x, v (i + 2) x⁆ :=
      funext fun x => by rw [starCurvature_add_of_flat hγ hγ0 hv.closed, add_sub_cancel_right]
    rw [h1]
    have h2 := continuous_starCurvature e (hγ.add hv.closed) i
    simp only [Ring.lie_def]
    fun_prop
  have hk : 8 * k ^ 2 * C ≤ 1 / 2 := by
    have h1 : k = 1 / (4 * (1 + C)) := by
      simp only [k, r]
      field_simp
      ring
    rw [h1, div_pow, one_pow, mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [sq_nonneg C]
  have hQ : l2Inner e (starCovCurl e γ v) (starCovCurl e γ v) ≤ 4 * Q := by
    have h1 := l2Inner_le_of_norm_le (e := e) (k := k) hDc
      (continuous_starCurvature e (hγ.add hc.closed)) hcl fun i x => by
        have h2 := hF 1 i x
        have h3 := hbr 1 ⟨zero_le_one, le_rfl⟩ i x
        rw [one_smul, one_smul, add_assoc, hac] at h2
        rw [one_smul, hac] at h3
        rw [h2]
        have h4 := norm_sub_le (starCovCurl e γ v i x + ⁅c (i + 1) x, c (i + 2) x⁆)
          ⁅c (i + 1) x, c (i + 2) x⁆
        rw [add_sub_cancel_right] at h4
        linarith
    have h2 : 0 ≤ l2Inner e (starCovCurl e γ v) (starCovCurl e γ v) := l2Inner_self_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hca (show 0 ≤ 8 * k ^ 2 by positivity)]
  have h1 := abs_chernSimons_add_sub_le (e := e) (hγ.add ha.closed) hv.closed
    (K := (10 + 4 * C) * Q) fun s hs => by
      refine (abs_l2Inner_le_add (continuous_starCurvature e ((hγ.add ha.closed).add
        (hv.closed.smul s))) hcl).trans ?_
      have h2 := l2Inner_le_of_norm_le (e := e) (k := k) (continuous_starCurvature e
        ((hγ.add ha.closed).add (hv.closed.smul s))) hDc hcl fun i x => by
          rw [hF]
          refine (norm_add_le _ _).trans (add_le_add ?_ (hbr s hs i x))
          rw [norm_smul, Real.norm_of_nonneg hs.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hs.2
      have h3 : 0 ≤ l2Inner e (starCovCurl e γ v) (starCovCurl e γ v) := l2Inner_self_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hca (show 0 ≤ 8 * k ^ 2 by positivity)]
  have h2 := abs_chernSimons_add_sub_le (e := e) hγ ha.closed (K := 0) fun s hs => by
    have h3 : starCurvature e (γ + s • a) = 0 := funext fun i => funext fun x => by
      rw [starCurvature_add_of_flat hγ hγ0 (ha.closed.smul s), starCovCurl_smul_right _ ha.closed,
        had]
      have h4 := hab a ha hao had (i + 1) (i + 2) x
      rw [Ring.lie_def] at h4 ⊢
      simp [smul_smul, ← smul_sub, h4]
    rw [h3]
    simp [l2Inner]
  rw [← hac, ← add_assoc]
  have h3 := abs_sub_le (chernSimons e (γ + a + v)) (chernSimons e (γ + a)) (chernSimons e γ)
  linarith

end FurtherProofs.PropertyP
