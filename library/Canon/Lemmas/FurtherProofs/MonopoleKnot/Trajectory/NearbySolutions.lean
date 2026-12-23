/-
Solutions of semilinear equations near a path that converges exponentially.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Persistence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.BoundedSolutions

/-!
# Solutions near a path

Let the linear equation `v' = T v - K(p t) v` along a path that converges exponentially have no
obstructions. If linear conditions determine its decaying solutions, then for small terms `R` the
equation `v' = T v - K(p t) v - R t v` has a small solution which satisfies these conditions.

## Main result

* `FurtherProofs.MonopoleKnot.IsExponentialPath.exists_nearby`
-/

open Filter Function Metric Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot (HasSmoothCore SolvesPath weightedPaths)
open SpectralFlow (SolvableOperator)
open SemilinearFlow (IsScaleField)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

universe v

variable {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} (hc : HasSmoothCore hT)

include hc

/-- Solutions of semilinear equations in the second order are smooth. -/
private theorem exists_contDiff_of_isSolution {ι : Type*} {b : HilbertBasis ι ℝ (Completion S)}
    {lam : ι → ℝ} (hb : ∀ k, ∃ v : S, b k = v ∧ T v = -lam k • v) {R : ℝ → S → S}
    {N : ℕ → ℝ × Completion S → Completion S} (hN : ∀ n, ContDiff ℝ ∞ (N n))
    (hNR : ∀ n t v, N n (t, hT.embed (n + 2) v) = hT.embed (n + 2) (R t v))
    {z : ℝ →ᵇ Completion S} (hz : IsSolution b lam (fun t => -N 0 (t, z t)) z) :
    ∃ v : ℝ → S, (∀ t, hT.embed 2 (v t) = z t) ∧ (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (v t)) ∧
      ∀ n t, HasDerivAt (fun t => hT.embed n (v t)) (hT.embed n (T (v t) - R t (v t))) t := by
  have h1 (t : ℝ) : IsScaleField hT b lam univ fun n x => N n (t, x) := by
    refine ⟨hb, isOpen_univ, fun x => by simp, fun n =>
      ((hN n).comp (contDiff_prodMk_right t)).contDiffOn, fun n x _ => ?_⟩
    refine congrFun ((hT.denseRange_embed (n + 1 + 2)).equalizer
      (hT.inclusion.continuous.comp ((hN (n + 1)).continuous.comp (.prodMk_right t)))
      ((hN n).continuous.comp ((Continuous.prodMk_right t).comp hT.inclusion.continuous))
        (funext fun v => ?_)) x
    simp only [comp_apply]
    rw [hNR, show n + 1 + 2 = n + 2 + 1 by rfl, hT.inclusion_embed, hT.inclusion_embed, hNR]
  obtain ⟨v, hv, hvs⟩ := SemilinearFlow.exists_section (N := fun n t x => N n (t, x)) h1
    (fun n => (hN n).contDiffOn) hc isOpen_univ z.continuous.continuousOn (fun k t _ => hz k t)
      (fun _ _ => trivial) 2
  have hvs' (n : ℕ) : ContDiff ℝ ∞ fun t => hT.embed n (v t) := contDiffOn_univ.1 (hvs n)
  have hv' (t : ℝ) : hT.embed 2 (v t) = z t := hv t trivial
  obtain ⟨q, hq⟩ := InstantonKnot.exists_derivative_of_contDiff hc hvs'
  refine ⟨v, hv', hvs', fun n t => ?_⟩
  suffices h : q t = T (v t) - R t (v t) from h ▸ hq n t
  have h2 : hT.embed 2 (q t - T (v t)) = -hT.embed 2 (R t (v t)) :=
    InstantonKnot.eq_of_forall_inner_basis (b := b) fun k => by
      have h3 := hz k t
      simp only [← hv', hNR 0] at h3
      exact sub_left_injective ((SemilinearFlow.isSolution_embed hb (hq 2) k t).unique h3)
  rw [← map_neg] at h2
  have h3 := congrArg (fun x => (hT.inclusion ^ 2) x) h2
  beta_reduce at h3
  rw [inclusion_pow_embed_self, inclusion_pow_embed_self] at h3
  exact (sub_eq_iff_eq_add'.1 (Completion.coe_injective S h3)).trans (sub_eq_add_neg _ _).symm

variable {x y : S} {p : ℝ → S} (h : IsExponentialPath hT x y p) {K : S → End ℝ S}
  (hK : IsSmoothTerm hT K) (hx : Injective (T - K x)) (hy : Injective (T - K y))
  (h0 : ∀ r > 0, ∀ g ∈ weightedPaths hT (-r) r, SolvesPath T (fun t => K (p (-t))) 0 g → g = 0)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {ℓ : (ℝ →ᵇ Completion S) →L[ℝ] V}
  (h1 : ∀ c, ∃ r > 0, ∃ v ∈ weightedPaths hT (-r) r, SolvesPath T (fun t => K (p t)) 0 v ∧
    ∀ w : ℝ →ᵇ Completion S, (∀ t, w t = hT.embed 2 (v t)) → ℓ w = c)
  (h2 : ∀ r > 0, ∀ v ∈ weightedPaths hT (-r) r, SolvesPath T (fun t => K (p t)) 0 v →
    ∀ w : ℝ →ᵇ Completion S, (∀ t, w t = hT.embed 2 (v t)) → ℓ w = 0 → v = 0)

include h hK hx hy h0 h1 h2

/-- **Solutions near a path**, for small terms `R` of the equation. -/
theorem IsExponentialPath.exists_nearby {ι' : Type*} {l : Filter ι'} [l.NeBot]
    {R : ι' → ℝ → S → S} {N : ι' → ℕ → ℝ × Completion S → Completion S}
    (hN : ∀ i n, ContDiff ℝ ∞ (N i n))
    (hNR : ∀ i n t v, N i n (t, hT.embed (n + 2) v) = hT.embed (n + 2) (R i t v))
    (hR : ∀ η > 0, ∃ r > 0, ∀ᶠ i in l, ∀ t, ‖N i 0 (t, 0)‖ ≤ η ∧ ∀ x ∈ closedBall 0 r,
      ∀ x' ∈ closedBall 0 r, ‖N i 0 (t, x) - N i 0 (t, x')‖ ≤ η * ‖x - x'‖) :
    ∃ v : ι' → ℝ → S, (∀ r > 0, ∀ᶠ i in l, ∀ t, ‖hT.embed 2 (v i t)‖ ≤ r) ∧
      ∀ᶠ i in l, (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (v i t)) ∧
        (∀ n t, HasDerivAt (fun t => hT.embed n (v i t))
          (hT.embed n (T (v i t) - K (p t) (v i t) - R i t (v i t))) t) ∧
        ∀ w : ℝ →ᵇ Completion S, (∀ t, w t = hT.embed 2 (v i t)) → ℓ w = 0 := by
  obtain ⟨ι, b, ev, μ, hev, heig, hfin⟩ := exists_eigenBasis hT.toRegularOperator
  have hb (k : ι) : ∃ v : S, b k = v ∧ T v = -(-μ) k • v :=
    ⟨ev k, (hev k).symm, by rw [heig, Pi.neg_apply, neg_neg]⟩
  have hfin' (r : ℝ) : ∃ F : Finset ι, ∀ k ∉ F, r ≤ |(-μ) k| := by
    simpa only [Pi.neg_apply, abs_neg] using hfin r
  generalize -μ = lam at hb hfin'
  choose Λ hΛ hΛK using fun n => hK.exists_lift (n + 2) (Nat.le_add_left 2 n)
  have hp (n : ℕ) : ContDiff ℝ ∞ fun t => hT.embed n (p t) :=
    contDiff_of_forall_isBddSmooth (h.isBddFieldPath n)
  obtain ⟨L, hL⟩ : ∃ L : ℝ →ᵇ (Completion S →L[ℝ] Completion S),
      ∀ t, L t = Λ 0 (hT.embed 2 (p t)) := by
    obtain ⟨A, hA, hpA⟩ := h.exists_isCompact 2
    obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn (hΛ 0).continuous.continuousOn
    exact ⟨.ofNormedAddCommGroup _ ((hΛ 0).continuous.comp (hp 2).continuous) C fun t =>
      hC _ (hpA t), fun t => rfl⟩
  have hlin := h.existsUnique_isSolution hb hc hfin' hK hx hy h0 (m := 2) (L := L)
    (fun t u => by rw [hL]; exact hΛK 0 _ _) h1 h2
  -- the equation as a map of bounded paths
  obtain ⟨r₀, hr₀, hR₀⟩ := hR 1 one_pos
  have hM (i : ι') : ∃ M : (ℝ →ᵇ Completion S) → (ℝ →ᵇ Completion S),
      (∀ t, ‖N i 0 (t, 0)‖ ≤ 1 ∧ ∀ x ∈ closedBall 0 r₀, ∀ x' ∈ closedBall 0 r₀,
        ‖N i 0 (t, x) - N i 0 (t, x')‖ ≤ 1 * ‖x - x'‖) →
      ∀ z ∈ closedBall 0 r₀, ∀ t, M z t = L t (z t) + N i 0 (t, z t) := by
    by_cases hi : ∀ t, ‖N i 0 (t, 0)‖ ≤ 1 ∧ ∀ x ∈ closedBall 0 r₀, ∀ x' ∈ closedBall 0 r₀,
        ‖N i 0 (t, x) - N i 0 (t, x')‖ ≤ 1 * ‖x - x'‖
    · have h3 (z : ℝ →ᵇ Completion S) : ∃ w : ℝ →ᵇ Completion S, z ∈ closedBall 0 r₀ →
          ∀ t, w t = L t (z t) + N i 0 (t, z t) := by
        by_cases hz : z ∈ closedBall 0 r₀
        · refine ⟨mulOp L z + .ofNormedAddCommGroup (fun t => N i 0 (t, z t))
            ((hN i 0).continuous.comp (continuous_id.prodMk z.continuous)) (1 + r₀) fun t => ?_,
              fun _ t => rfl⟩
          have h4 := (z.norm_coe_le_norm t).trans (mem_closedBall_zero_iff.1 hz)
          have h5 := (hi t).2 (z t) (mem_closedBall_zero_iff.2 h4) 0 (mem_closedBall_self hr₀.le)
          rw [one_mul, sub_zero] at h5
          linarith [norm_sub_norm_le (N i 0 (t, z t)) (N i 0 (t, 0)), (hi t).1]
        · exact ⟨0, fun h => (hz h).elim⟩
      choose M hM using h3
      exact ⟨M, fun _ => hM⟩
    · exact ⟨id, fun h => (hi h).elim⟩
  choose M hM using hM
  have hM0 : Tendsto (fun i => M i 0) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    obtain ⟨_, _, h3⟩ := hR (η / 2) (half_pos hη)
    filter_upwards [hR₀, h3] with i h4 h5
    rw [dist_zero_right]
    refine ((BoundedContinuousFunction.norm_le (half_pos hη).le).2 fun t => ?_).trans_lt
      (half_lt_self hη)
    rw [hM i h4 0 (mem_closedBall_self hr₀.le), BoundedContinuousFunction.coe_zero, Pi.zero_apply,
      map_zero, zero_add]
    exact (h5 t).1
  have hMη (η : ℝ) (hη : 0 < η) : ∃ r > 0, ∀ᶠ i in l, ∀ z ∈ closedBall 0 r, ∀ z' ∈ closedBall 0 r,
      ‖M i z - M i z' - mulOp L (z - z')‖ ≤ η * ‖z - z'‖ ∧
        ‖ℓ z - ℓ z' - ℓ (z - z')‖ ≤ η * ‖z - z'‖ := by
    obtain ⟨r, hr, h3⟩ := hR η hη
    refine ⟨min r r₀, lt_min hr hr₀, ?_⟩
    filter_upwards [hR₀, h3] with i h4 h5 z hz z' hz'
    refine ⟨(BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_, by
      rw [map_sub, sub_self, norm_zero]; positivity⟩
    have h6 {z : ℝ →ᵇ Completion S} (hz : z ∈ closedBall 0 (min r r₀)) : z t ∈ closedBall 0 r :=
      mem_closedBall_zero_iff.2 ((z.norm_coe_le_norm t).trans
        ((mem_closedBall_zero_iff.1 hz).trans (min_le_left _ _)))
    have h7 := hM i h4 z (closedBall_subset_closedBall (min_le_right _ _) hz) t
    have h8 := hM i h4 z' (closedBall_subset_closedBall (min_le_right _ _) hz') t
    have h9 : (M i z - M i z' - mulOp L (z - z')) t = N i 0 (t, z t) - N i 0 (t, z' t) := by
      simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, mulOp_apply, h7, h8, map_sub]
      abel
    rw [h9]
    exact ((h5 t).2 _ (h6 hz) _ (h6 hz')).trans
      (mul_le_mul_of_nonneg_left ((z - z').norm_coe_le_norm t) hη.le)
  obtain ⟨r₁, hr₁, h3⟩ := SemilinearFlow.exists_forall_eventually_existsUnique hfin' hlin
    (l := l) (M := M) (κ := fun _ => ℓ) (y := 0) (g := 0) (fun k t => by
      simpa using hasDerivAt_const t (0 : ℝ)) hM0 (by simp) hMη
  -- the solutions are smooth
  have hr₂ := lt_min hr₁ hr₀
  have key : ∀ᶠ i in l, ∃ v : ℝ → S, (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (v t)) ∧
      (∀ n t, HasDerivAt (fun t => hT.embed n (v t))
        (hT.embed n (T (v t) - K (p t) (v t) - R i t (v t))) t) ∧
      (∀ w : ℝ →ᵇ Completion S, (∀ t, w t = hT.embed 2 (v t)) → ℓ w = 0) ∧
      ∀ s ≤ min r₁ r₀, ∀ z ∈ closedBall 0 s, IsSolution b lam (-M i z) z → ℓ z = 0 →
        ∀ t, ‖hT.embed 2 (v t)‖ ≤ s := by
    filter_upwards [hR₀, h3 _ hr₂ (min_le_left _ _)] with i h4 h5
    obtain ⟨z, ⟨hz, hzs, hzℓ⟩, hu⟩ := h5
    obtain ⟨v, hv, hvs, hvd⟩ := exists_contDiff_of_isSolution hc hb
      (R := fun t v => K (p t) v + R i t v)
      (N := fun n q => Λ n (hT.embed (n + 2) (p q.1)) q.2 + N i n q)
      (fun n => (((hΛ n).comp ((hp (n + 2)).comp contDiff_fst)).clm_apply contDiff_snd).add
        (hN i n))
      (fun n t v => by rw [hΛK, hNR, map_add]) (z := z) (by
        convert hzs using 1
        funext t
        rw [Pi.neg_apply, hM i h4 z (closedBall_subset_closedBall (min_le_right _ _) hz), hL])
    refine ⟨v, hvs, fun n t => ?_, fun w hw => ?_, fun s hs z' hz' hzs' hzℓ' t => ?_⟩
    · rw [sub_sub]
      exact hvd n t
    · rw [← hzℓ]
      exact congrArg ℓ (BoundedContinuousFunction.ext fun t => (hw t).trans (hv t))
    · rw [hv, ← hu z' ⟨closedBall_subset_closedBall hs hz', hzs', hzℓ'⟩]
      exact (z'.norm_coe_le_norm t).trans (mem_closedBall_zero_iff.1 hz')
  obtain ⟨v, hv⟩ := key.choice
  refine ⟨v, fun r hr => ?_, hv.mono fun i h => ⟨h.1, h.2.1, h.2.2.1⟩⟩
  filter_upwards [hv, h3 (min r (min r₁ r₀)) (lt_min hr hr₂) ((min_le_right _ _).trans
    (min_le_left _ _))] with i h4 h5 t
  obtain ⟨z, ⟨hz, hzs, hzℓ⟩, -⟩ := h5
  exact (h4.2.2.2 _ (min_le_right _ _) z hz hzs hzℓ t).trans (min_le_left _ _)

end FurtherProofs.MonopoleKnot
