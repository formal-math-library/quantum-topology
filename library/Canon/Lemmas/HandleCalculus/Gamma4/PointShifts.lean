/-
Finitely many points of space are shifted vertically, each by its own small amount, by
diffeomorphisms depending smoothly on the amounts.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.SignFlow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Complex.Basic

/-!
# Shifts at finitely many points

The flow of a sum of vertical fields, each constant near one of the points, moves small balls
about the points rigidly by the given amounts and nothing outside slightly larger balls.

## Main result

* `HandleCalculus.Gamma4.exists_pointShifts`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff NNReal

namespace HandleCalculus.Gamma4

/-- **Vertical shifts at finitely many points.** For amounts of norm at most `r` the maps `V s`
translate the ball of radius `r` about the `i`-th point by `s i`; they keep vertical lines, are
the identity off the given neighbourhood of the points, and `V 0` is the identity. -/
theorem exists_pointShifts (T : Finset (ℂ × ℝ)) {N : Set (ℂ × ℝ)} (hN : IsOpen N)
    (hTN : (T : Set (ℂ × ℝ)) ⊆ N) :
    ∃ (r : ℝ) (V Vi : (T → ℝ) → ℂ × ℝ → ℂ × ℝ), 0 < r ∧
      ContDiff ℝ ∞ (fun q : (T → ℝ) × (ℂ × ℝ) => V q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : (T → ℝ) × (ℂ × ℝ) => Vi q.1 q.2) ∧
      (∀ s p, Vi s (V s p) = p) ∧ (∀ s p, V s (Vi s p) = p) ∧ (∀ p, V 0 p = p) ∧
      (∀ s p, (V s p).1 = p.1) ∧ (∀ s, ∀ p ∉ N, V s p = p) ∧
      (∃ C, IsCompact C ∧ ∀ s, ∀ p ∉ C, V s p = p) ∧
      ∀ s : T → ℝ, ‖s‖ ≤ r → ∀ i : T, ∀ p, dist p (i : ℂ × ℝ) ≤ r →
        V s p = (p.1, p.2 + s i) := by
  classical
  -- separated radii
  obtain ⟨R, hR, hRN, hsep⟩ : ∃ R > 0, (∀ i ∈ T, Metric.closedBall i R ⊆ N) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * R < dist i j := by
    have h0 : ∀ᶠ R in 𝓝[>] (0 : ℝ), (∀ i ∈ T, Metric.closedBall i R ⊆ N) ∧
        ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * R < dist i j := by
      refine (T.eventually_all.2 fun i hi => ?_).and
        (T.eventually_all.2 fun i _ => T.eventually_all.2 fun j _ => ?_)
      · obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hN i (hTN hi)
        filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds he)] with R hR
        exact (Metric.closedBall_subset_ball hR).trans hball
      · by_cases hij : i = j
        · exact .of_forall fun _ h => absurd hij h
        · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (half_pos (dist_pos.2 hij)))]
            with R hR _
          linarith
    obtain ⟨R, hR, hR0⟩ := (h0.and self_mem_nhdsWithin).exists
    exact ⟨R, hR0, hR⟩
  let f : T → ContDiffBump (0 : ℂ × ℝ) := fun _ => ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let χ : T → ℂ × ℝ → ℝ := fun i p => f i (p - i)
  have hχ : ∀ i, ContDiff ℝ ∞ (χ i) := fun i => (f i).contDiff.comp (contDiff_id.sub contDiff_const)
  have hχ1 : ∀ (i : T) p, dist p (i : ℂ × ℝ) ≤ R / 2 → χ i p = 1 := fun i p h =>
    (f i).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, ← dist_add_right _ _ (i : ℂ × ℝ)]
      simpa using h)
  have hχ0 : ∀ (i : T) p, R ≤ dist p (i : ℂ × ℝ) → χ i p = 0 := fun i p h => by
    by_contra hne
    have hmem : p - (i : ℂ × ℝ) ∈ Metric.ball (0 : ℂ × ℝ) R := by
      rw [← (f i).support_eq]; exact hne
    rw [Metric.mem_ball, ← dist_add_right _ _ (i : ℂ × ℝ)] at hmem
    simp at hmem
    linarith
  let cut : ContDiffBump (0 : T → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let w : ℝ × ((T → ℝ) × (ℂ × ℝ)) → (T → ℝ) × (ℂ × ℝ) := fun q =>
    (0, (0, cut q.2.1 * ∑ i, q.2.1 i * χ i q.2.2))
  -- cut off in time as well
  let τ : ContDiffBump (0 : ℝ) := ⟨4, 5, by norm_num, by norm_num⟩
  let w' : ℝ × ((T → ℝ) × (ℂ × ℝ)) → (T → ℝ) × (ℂ × ℝ) := fun q => τ q.1 • w q
  have hw : ContDiff ℝ ∞ w' := (τ.contDiff.comp contDiff_fst).smul
    (contDiff_const.prodMk (contDiff_const.prodMk ((cut.contDiff.comp
      (contDiff_fst.comp contDiff_snd)).mul (ContDiff.sum fun i _ =>
        ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)).mul
          ((hχ i).comp (contDiff_snd.comp contDiff_snd))))))
  set C : Set (ℂ × ℝ) := ⋃ i : T, Metric.closedBall (i : ℂ × ℝ) R
  have hC : IsCompact C := isCompact_iUnion fun i => isCompact_closedBall _ _
  have hsum0 : ∀ (s : T → ℝ) (p : ℂ × ℝ), p ∉ C → ∑ i, s i * χ i p = 0 := fun s p hp =>
    Finset.sum_eq_zero fun i _ => by
      rw [hχ0 i p, mul_zero]
      by_contra hlt
      exact hp (mem_iUnion.2 ⟨i, Metric.mem_closedBall.2 (le_of_not_ge hlt)⟩)
  have hwc : HasCompactSupport w' := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : ℝ) 5).prod
      ((isCompact_closedBall (0 : T → ℝ) 2).prod hC)) fun q hq => ?_
    simp only [mem_prod, not_and_or] at hq
    rcases hq with h | h | h
    · simp [w', τ.zero_of_le_dist (le_of_lt (not_le.1 h))]
    · simp [w', w, cut.zero_of_le_dist (le_of_lt (not_le.1 h))]
    · show τ q.1 • w q = 0
      simp only [w, hsum0 _ _ h, mul_zero]
      simp
  obtain ⟨θ, θi, hθ, hθi, hl, hr, h0, hvel, hlin, hfix, -⟩ := exists_isotopy_keeping_sign hw hwc
  have hfst : ∀ u q, (θ u q).1 = q.1 ∧ (θ u q).2.1 = q.2.1 := by
    intro u q
    have h1 : ∀ i, (θ u q).1 i = q.1 i := fun i =>
      hlin ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (T → ℝ) (ℂ × ℝ)))
        (fun q => by simp [w', w]) u q
    have h2 := hlin (Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
      (ContinuousLinearMap.snd ℝ (T → ℝ) (ℂ × ℝ)))) (fun q => by simp [w', w]) u q
    have h3 := hlin (Complex.imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
      (ContinuousLinearMap.snd ℝ (T → ℝ) (ℂ × ℝ)))) (fun q => by simp [w', w]) u q
    exact ⟨funext h1, Complex.ext h2 h3⟩
  have hi1 : ∀ u q, (θi u q).1 = q.1 := fun u q => by
    rw [← (hfst u (θi u q)).1, hr]
  have hout : ∀ s p, p ∉ C → ∀ u, θ u (s, p) = (s, p) := fun s p hp =>
    hfix (s, p) fun u => by simp only [w', w, hsum0 s p hp, mul_zero]; simp
  have hCN : C ⊆ N := iUnion_subset fun i => hRN i i.2
  refine ⟨min (R / 8) 1, fun s p => (θ 1 (s, p)).2, fun s p => (θi 1 (s, p)).2,
    lt_min (by positivity) one_pos, contDiff_snd.comp (hθ.comp (contDiff_const.prodMk contDiff_id)),
    contDiff_snd.comp (hθi.comp (contDiff_const.prodMk contDiff_id)), fun s p => ?_,
    fun s p => ?_, fun p => ?_, fun s p => (hfst 1 (s, p)).2,
    fun s p hp => congrArg Prod.snd (hout s p (fun h => hp (hCN h)) 1),
    ⟨C, hC, fun s p hp => congrArg Prod.snd (hout s p hp 1)⟩, fun s hs i p hp => ?_⟩
  · show (θi 1 (s, (θ 1 (s, p)).2)).2 = p
    rw [show ((s, (θ 1 (s, p)).2) : (T → ℝ) × (ℂ × ℝ)) = θ 1 (s, p) from
      Prod.ext (hfst 1 (s, p)).1.symm rfl, hl]
  · show (θ 1 (s, (θi 1 (s, p)).2)).2 = p
    rw [show ((s, (θi 1 (s, p)).2) : (T → ℝ) × (ℂ × ℝ)) = θi 1 (s, p) from
      Prod.ext (hi1 1 (s, p)).symm rfl, hr]
  · exact congrArg Prod.snd (hfix (0, p) (fun u => by simp [w', w]) 1)
  · -- the straight line solves the equation
    have hs1 : ‖s‖ ≤ 1 := hs.trans (min_le_right _ _)
    have hsi : |s i| ≤ R / 8 :=
      ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm s i)).trans (hs.trans (min_le_left _ _))
    obtain ⟨K, hK⟩ := hw.lipschitzWith_of_hasCompactSupport hwc (by simp)
    have hline : ∀ u ∈ Ioo (-1 : ℝ) 2, w' (u, (s, (p.1, p.2 + u * s i))) = (0, (0, s i)) := by
      intro u hu
      have hd : dist ((p.1, p.2 + u * s i) : ℂ × ℝ) i ≤ R / 2 := by
        refine (dist_triangle _ p _).trans ?_
        have : dist ((p.1, p.2 + u * s i) : ℂ × ℝ) p ≤ R / 4 := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, add_sub_cancel_left,
            abs_mul]
          have h2 : |u| ≤ 2 := abs_le.2 ⟨by linarith [hu.1], hu.2.le⟩
          calc |u| * |s i| ≤ 2 * (R / 8) := mul_le_mul h2 hsi (abs_nonneg _) zero_le_two
            _ = R / 4 := by ring
        linarith [hp.trans (min_le_left _ _)]
      have hj : ∀ j, j ≠ i → χ j (p.1, p.2 + u * s i) = 0 := fun j hj => hχ0 j _ <| by
        have h1 := hsep i i.2 j j.2 fun h => hj (Subtype.ext h.symm)
        have h2 := dist_triangle_left (i : ℂ × ℝ) (j : ℂ × ℝ) ((p.1, p.2 + u * s i) : ℂ × ℝ)
        linarith
      simp only [w', w]
      rw [τ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
          exact abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩),
        cut.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hs1),
        Finset.sum_eq_single i (fun j _ h => by rw [hj j h, mul_zero]) (by simp),
        hχ1 i _ hd, one_smul, mul_one, one_mul]
    have heq := ODE_solution_unique_of_mem_Ioo (v := fun u q => w' (u, q)) (K := K)
      (s := fun _ => univ) (f := fun u => θ u (s, p))
      (g := fun u => ((s, (p.1, p.2 + u * s i)) : (T → ℝ) × (ℂ × ℝ))) (a := -1) (b := 2)
      (t₀ := 0)
      (fun u _ => (hK.comp (LipschitzWith.prodMk_left u)).lipschitzOnWith.weaken (by simp))
      ⟨by norm_num, by norm_num⟩ (fun u _ => ⟨hvel u _, mem_univ _⟩)
      (fun u hu => ⟨?_, mem_univ _⟩) (by simp [h0])
    · exact congrArg Prod.snd ((heq ⟨by norm_num, by norm_num⟩).trans (by simp) :
        θ 1 (s, p) = (s, (p.1, p.2 + s i)))
    · rw [hline u hu]
      exact (hasDerivAt_const u s).prodMk ((hasDerivAt_const u p.1).prodMk
        (by simpa using ((hasDerivAt_id u).mul_const (s i)).const_add p.2))

end HandleCalculus.Gamma4

end
