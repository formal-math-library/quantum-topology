/-
Making closed transversals of continuously differentiable foliations injective.
-/
import Canon.Lemmas.FurtherNotions.Taut.Join
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Closed transversals without double points

In dimension at least three a closed transversal can be moved along the leaves until it has no
double points.  Pieces of it that are close to each other have none, since the transverse coordinate
is monotone along them; distant pieces become disjoint after a generic push in a chart, because the
pushes that fail to separate them form a set of dimension at most one.

* `FurtherNotions.exists_push_disjoint`: an arbitrarily small push separates two pieces.
* `FurtherNotions.exists_injOn`: each point of the curve moves within its leaf, and the new curve is
  injective on a period.
-/

namespace FurtherNotions

open Set Filter Topology.Pseudogroup Metric
open scoped _root_.Manifold _root_.Topology ContDiff

section Dimension

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The derivative of a continuously differentiable function of one variable is continuous. -/
theorem continuousAt_deriv_of_contDiffAt {f : ℝ → X} {t : ℝ} (hf : ContDiffAt ℝ 1 f t) :
    ContinuousAt (deriv f) t := by
  have h := (hf.continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := (1 : ℝ)))
  exact h.congr (Eventually.of_forall fun s => fderiv_apply_one_eq_deriv)

/-- Let `(x, y)` be a curve on a compact interval, with the derivative of `y` nowhere zero, and
take the points of a second piece of it that lie on one level of `y` with a point of the first.
The differences of their coordinates `x` form a set of dimension at most one. -/
theorem dimH_differences_le {x : ℝ → X} {y : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}
    (hx : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 x t) (hy : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 y t)
    (hy0 : ∀ t ∈ Icc a b, deriv y t ≠ 0) (hxS : ∀ s ∈ S, ContDiffAt ℝ 1 x s)
    (hyS : ∀ s ∈ S, ContDiffAt ℝ 1 y s) :
    dimH {v | ∃ s ∈ S, ∃ t ∈ Icc a b, y s = y t ∧ v = x s - x t} ≤ 1 := by
  classical
  -- on the interval, `y` is bounded below by a multiple of the distance and `x` is Lipschitz
  obtain ⟨c, hc, hyc⟩ : ∃ c > 0, ∀ t ∈ Icc a b, c ≤ |deriv y t| := by
    rcases (Icc a b).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun t ht => absurd ht (he ▸ notMem_empty t)⟩
    obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn hne (f := fun t => |deriv y t|)
      fun t ht => ((continuousAt_deriv_of_contDiffAt (hy t ht)).abs).continuousWithinAt
    exact ⟨_, abs_pos.2 (hy0 t ht), hmin⟩
  obtain ⟨K, hK0, hK⟩ : ∃ K ≥ 0, ∀ t ∈ Icc a b, ‖deriv x t‖ ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := deriv x) (s := Icc a b)
      fun t ht => (continuousAt_deriv_of_contDiffAt (hx t ht)).continuousWithinAt
    exact ⟨max K 0, le_max_right _ _, fun t ht => (hK t ht).trans (le_max_left _ _)⟩
  have hxL : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, ‖x u - x t‖ ≤ K * |u - t| := fun t ht u hu =>
    (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (hx s hs).differentiableAt one_ne_zero) hK ht hu
  have hyA : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, t < u → c * |u - t| ≤ |y u - y t| := by
    intro t ht u hu htu
    have hsub : Icc t u ⊆ Icc a b := Icc_subset_Icc ht.1 hu.2
    obtain ⟨ξ, hξ, he⟩ := exists_deriv_eq_slope y htu
      (fun s hs => (hy s (hsub hs)).continuousAt.continuousWithinAt)
      fun s hs => ((hy s (hsub (Ioo_subset_Icc_self hs))).differentiableAt
        one_ne_zero).differentiableWithinAt
    have h1 := hyc ξ (hsub (Ioo_subset_Icc_self hξ))
    rw [he, abs_div, le_div_iff₀ (abs_pos.2 (sub_ne_zero.2 htu.ne'))] at h1
    exact h1
  have hyA' : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, |u - t| ≤ c⁻¹ * |y u - y t| := fun t ht u hu => by
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    rcases lt_trichotomy t u with h | rfl | h
    · exact hyA t ht u hu h
    · simp
    · rw [abs_sub_comm, abs_sub_comm (y u)]
      exact hyA u hu t ht h
  -- the parameter in the interval on the level of a parameter `s`
  let A : Set ℝ := {s | s ∈ S ∧ ∃ t ∈ Icc a b, y s = y t}
  let τ : ℝ → ℝ := fun s => if h : ∃ t ∈ Icc a b, y s = y t then h.choose else 0
  have hτ : ∀ s ∈ A, τ s ∈ Icc a b ∧ y s = y (τ s) := fun s hs => by
    simp only [τ, dif_pos hs.2]
    exact hs.2.choose_spec
  have himage : {v | ∃ s ∈ S, ∃ t ∈ Icc a b, y s = y t ∧ v = x s - x t} ⊆
      (fun s => x s - x (τ s)) '' A := by
    rintro _ ⟨s, hs, t, ht, he, rfl⟩
    have hsA : s ∈ A := ⟨hs, t, ht, he⟩
    refine ⟨s, hsA, ?_⟩
    have h1 := hyA' t ht (τ s) (hτ s hsA).1
    rw [← (hτ s hsA).2, he, sub_self, abs_zero, mul_zero] at h1
    simp only [sub_eq_zero.1 (abs_nonpos_iff.1 h1)]
  refine (dimH_mono himage).trans ((dimH_image_le_of_locally_lipschitzOn fun s hs => ?_).trans
    ((dimH_mono (subset_univ A)).trans Real.dimH_univ.le))
  obtain ⟨K₁, U, hU, h₁⟩ := (hxS s hs.1).exists_lipschitzOnWith
  obtain ⟨K₂, W, hW, h₂⟩ := (hyS s hs.1).exists_lipschitzOnWith
  refine ⟨K₁ + K.toNNReal * (c⁻¹.toNNReal * K₂), A ∩ (U ∩ W),
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (inter_mem hU hW)),
    LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_⟩
  have h3 := h₁.dist_le_mul u hu.2.1 v hv.2.1
  have h4 := h₂.dist_le_mul u hu.2.2 v hv.2.2
  have h5 := hxL _ (hτ v hv.1).1 _ (hτ u hu.1).1
  have h6 := hyA' _ (hτ v hv.1).1 _ (hτ u hu.1).1
  rw [← (hτ u hu.1).2, ← (hτ v hv.1).2, ← Real.dist_eq] at h6
  rw [dist_eq_norm] at h3 ⊢
  have h7 : ‖x (τ u) - x (τ v)‖ ≤ K * (c⁻¹ * (K₂ * dist u v)) :=
    h5.trans (mul_le_mul_of_nonneg_left (h6.trans
      (mul_le_mul_of_nonneg_left h4 (inv_pos.2 hc).le)) hK0)
  calc ‖x u - x (τ u) - (x v - x (τ v))‖ = ‖(x u - x v) - (x (τ u) - x (τ v))‖ := by
        congr 1; abel
    _ ≤ K₁ * dist u v + K * (c⁻¹ * (K₂ * dist u v)) := (norm_sub_le _ _).trans (add_le_add h3 h7)
    _ = _ := by
        push_cast
        rw [Real.coe_toNNReal _ hK0, Real.coe_toNNReal _ (inv_pos.2 hc).le]
        ring

end Dimension

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {V H : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [ChartedSpace H M]
  {F : CodimensionFoliation n 1 M}
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))}
  {γ : ℝ → M} {t : ℝ}

/-- In dimension at least three, a closed transversal can be pushed along the leaves by an
arbitrarily small amount so that two pieces of it become disjoint. -/
theorem exists_push_disjoint (hn : 3 ≤ n) {ρ : C(ℝ, M)} (hper : Function.Periodic ρ 1)
    (hρ : ∀ t, CrossesAt I F ρ t) (hφ : IsC1Chart I F φ) {s₀ t₀ r : ℝ} (hr : 0 < r)
    (hr' : 2 * r < 1 / 2) (hsrc : ∀ t ∈ closedBall t₀ (2 * r), ρ t ∈ φ.source)
    (hsep : ∀ s ∈ closedBall s₀ r, ∀ k : ℤ, 2 * r < |s - t₀ - k|) {𝒰 : Set C(ℝ, M)}
    (h𝒰 : 𝒰 ∈ 𝓝 ρ) :
    ∃ ρ' ∈ 𝒰, Function.Periodic ρ' 1 ∧ (∀ t, CrossesAt I F ρ' t) ∧
      (∀ t, ρ' t ∈ leaf F (ρ t)) ∧ Disjoint (ρ' '' closedBall s₀ r) (ρ' '' closedBall t₀ r) := by
  classical
  obtain ⟨w, hwc, hwp, hw01, hw1, hwsupp⟩ := exists_periodic_plateau t₀ hr.le
    (show r < 2 * r by linarith) hr'
  have hshift : ∀ s ∈ closure {s | w s ≠ 0}, ∃ u ∈ closedBall t₀ (2 * r), ρ u = ρ s := by
    intro s hs
    obtain ⟨k, hk⟩ := hwsupp s hs
    refine ⟨s - k, ?_, by simpa using hper.sub_int_mul_eq k (x := s)⟩
    rwa [mem_closedBall, Real.dist_eq, sub_right_comm]
  set m : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)) :=
    fun v s => w s • v with hm
  have hmw : ∀ v, {s | m v s ≠ 0} ⊆ {s | w s ≠ 0} := fun v s hs h0 => hs (by
    show w s • v = 0
    rw [h0, zero_smul])
  -- small pushes stay in the chart
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0, ∀ v : EuclideanSpace ℝ (Fin (n - 1)), ‖v‖ < δ →
      ∀ t ∈ closedBall t₀ (2 * r), ((φ (ρ t)).1 + v, (φ (ρ t)).2) ∈ φ.target := by
    have h1 := (isCompact_closedBall t₀ (2 * r)).eventually_forall_of_forall_eventually
      (x₀ := (0 : EuclideanSpace ℝ (Fin (n - 1))))
      (P := fun v t => ((φ (ρ t)).1 + v, (φ (ρ t)).2) ∈ φ.target) fun t ht => by
        have hc : ContinuousAt (fun t => φ (ρ t)) t :=
          ContinuousAt.comp (φ.continuousAt (hsrc t ht)) ρ.continuous.continuousAt
        have h2 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin (n - 1)) × ℝ =>
            ((φ (ρ z.2)).1 + z.1, (φ (ρ z.2)).2)) (0, t) :=
          ((ContinuousAt.comp (g := fun t => (φ (ρ t)).1) hc.fst continuousAt_snd).add
            continuousAt_fst).prodMk
              (ContinuousAt.comp (g := fun t => (φ (ρ t)).2) hc.snd continuousAt_snd)
        refine h2.eventually (φ.open_target.mem_nhds ?_)
        simpa using φ.map_source (hsrc t ht)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨δ, hδ, fun v hv => h2 (by simpa using hv)⟩
  have hpush : ∀ v, ‖v‖ < δ → IsPushable φ (m v) ρ := fun v hv => by
    refine ⟨hwc.smul contDiff_const, fun s hs => ?_, fun s hs a ha => ?_⟩
    · obtain ⟨u, hu, he⟩ := hshift s (closure_mono (hmw v) hs)
      exact he ▸ hsrc u hu
    · by_cases h0 : w s = 0
      · simpa [hm, h0] using φ.map_source hs
      · obtain ⟨u, hu, he⟩ := hshift s (subset_closure h0)
        rw [← he]
        refine hδt _ ?_ u hu
        simp only [hm, smul_smul, norm_smul, Real.norm_eq_abs]
        refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ?_) hv
        rw [abs_of_nonneg (mul_nonneg ha.1 (hw01 s).1)]
        exact mul_le_one₀ ha.2 (hw01 s).1 (hw01 s).2
  have hcont : ∀ v, ‖v‖ < δ → Continuous (push φ (m v) ρ) := fun v hv =>
    continuous_iff_continuousAt.2 fun t => ((hpush v hv).crossesAt hφ hρ t).1
  let G : EuclideanSpace ℝ (Fin (n - 1)) → C(ℝ, M) := fun v =>
    if h : Continuous (push φ (m v) ρ) then ⟨_, h⟩ else ρ
  have hG : ∀ v, ‖v‖ < δ → ⇑(G v) = push φ (m v) ρ := fun v hv => by
    simp only [G, dif_pos (hcont v hv), ContinuousMap.coe_mk]
  have hlim : Tendsto G (𝓝 0) (𝓝 ρ) := by
    refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK U hU hKU => ?_
    have h1 := hK.eventually_forall_of_forall_eventually
      (x₀ := (0 : EuclideanSpace ℝ (Fin (n - 1)))) (P := fun v t => push φ (m v) ρ t ∈ U)
      fun t ht => by
        by_cases hts : ρ t ∈ φ.source
        · have hc : ContinuousAt (fun t => φ (ρ t)) t :=
            ContinuousAt.comp (φ.continuousAt hts) ρ.continuous.continuousAt
          have h2 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin (n - 1)) × ℝ =>
              ((φ (ρ z.2)).1 + w z.2 • z.1, (φ (ρ z.2)).2)) (0, t) :=
            ((ContinuousAt.comp (g := fun t => (φ (ρ t)).1) hc.fst continuousAt_snd).add
              ((hwc.continuous.comp continuous_snd).continuousAt.smul continuousAt_fst)).prodMk
                (ContinuousAt.comp (g := fun t => (φ (ρ t)).2) hc.snd continuousAt_snd)
          have h0 : ((φ (ρ t)).1 + w t • (0 : EuclideanSpace ℝ (Fin (n - 1))), (φ (ρ t)).2) =
              φ (ρ t) := by simp
          have h3 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin (n - 1)) × ℝ =>
              φ.symm ((φ (ρ z.2)).1 + w z.2 • z.1, (φ (ρ z.2)).2)) (0, t) :=
            ContinuousAt.comp (g := φ.symm) (by
              simpa only [h0] using φ.continuousAt_symm (φ.map_source hts)) h2
          have h4 : ∀ᶠ z : EuclideanSpace ℝ (Fin (n - 1)) × ℝ in 𝓝 (0, t), ρ z.2 ∈ φ.source :=
            (ρ.continuous.comp continuous_snd).continuousAt.eventually (φ.open_source.mem_nhds hts)
          filter_upwards [h4, h3.eventually (hU.mem_nhds (by
            simpa only [h0, φ.left_inv hts] using hKU ht))] with z hz hz'
          rwa [push_of_mem hz]
        · have h2 : ∀ᶠ s in 𝓝 t, w s = 0 := by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h' => hts (by
              obtain ⟨u, hu, he⟩ := hshift t h'
              exact he ▸ hsrc u hu)] with s hs
            exact by_contra fun h0 => hs (subset_closure h0)
          filter_upwards [continuousAt_snd.eventually h2,
            (ρ.continuous.comp continuous_snd).continuousAt.eventually (hU.mem_nhds (hKU ht))]
            with z hz hz'
          rw [push_of_eq_zero (by simp only [hm, hz, zero_smul])]
          exact hz'
    filter_upwards [h1, Metric.ball_mem_nhds 0 hδ] with v hv hv' t ht
    rw [hG v (by simpa using hv')]
    exact hv t ht
  -- a generic push separates the two pieces
  have hIcc : Icc (t₀ - r) (t₀ + r) = closedBall t₀ r := Real.closedBall_eq_Icc.symm
  have hsrc' : ∀ t ∈ closedBall t₀ r, ρ t ∈ φ.source := fun t ht =>
    hsrc t (closedBall_subset_closedBall (by linarith) ht)
  have hcoord : ContDiff ℝ 1 fun y : EuclideanSpace ℝ (Fin 1) => y 0 :=
    (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hdim := dimH_differences_le (x := fun s => (φ (ρ s)).1) (y := fun s => (φ (ρ s)).2 0)
    (a := t₀ - r) (b := t₀ + r) (S := {s | ρ s ∈ φ.source})
    (fun t ht => ((hρ t).deriv_ne_zero hφ (hsrc' t (hIcc ▸ ht))).1.fst)
    (fun t ht => hcoord.contDiffAt.comp t
      ((hρ t).deriv_ne_zero hφ (hsrc' t (hIcc ▸ ht))).1.snd)
    (fun t ht => ((hρ t).deriv_ne_zero hφ (hsrc' t (hIcc ▸ ht))).2)
    (fun t ht => ((hρ t).deriv_ne_zero hφ ht).1.fst)
    (fun t ht => hcoord.contDiffAt.comp t ((hρ t).deriv_ne_zero hφ ht).1.snd)
  set Bad : Set (EuclideanSpace ℝ (Fin (n - 1))) := {v | ∃ s ∈ {s | ρ s ∈ φ.source},
    ∃ t ∈ Icc (t₀ - r) (t₀ + r), (φ (ρ s)).2 0 = (φ (ρ t)).2 0 ∧ v = (φ (ρ s)).1 - (φ (ρ t)).1}
    with hBad
  have hdense : Dense Badᶜ := dense_compl_of_dimH_lt_finrank (hdim.trans_lt (by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n - 1)))
  obtain ⟨v, hvB, hv𝒰, hvδ⟩ := hdense.inter_nhds_nonempty
    (inter_mem (hlim h𝒰) (Metric.ball_mem_nhds 0 hδ))
  have hvδ : ‖v‖ < δ := by simpa using hvδ
  have hp := hpush v hvδ
  refine ⟨G v, hv𝒰, ?_, ?_, ?_, ?_⟩
  · rw [hG v hvδ]
    exact periodic_push hper fun s => by simp only [hm, hwp s]
  · rw [hG v hvδ]
    exact hp.crossesAt hφ hρ
  · rw [hG v hvδ]
    exact hp.push_mem_leaf hφ.mem_charts
  · rw [hG v hvδ, Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
    have hws : w s = 0 := by
      by_contra h0
      obtain ⟨k, hk⟩ := hwsupp s (subset_closure h0)
      exact (hsep s hs k).not_ge hk
    rw [push_of_eq_zero (by simp only [hm, hws, zero_smul] : m v s = 0)] at he
    have h1 := hp.map_push (hsrc' t ht)
    rw [he] at h1
    have hss : ρ s ∈ φ.source := he ▸ hp.push_mem_source (hsrc' t ht)
    refine hvB ⟨s, hss, t, hIcc ▸ ht, by rw [h1], ?_⟩
    rw [h1]
    simp only [hm, hw1 t (by simpa [Real.dist_eq] using ht), one_smul, add_sub_cancel_left]

/-- In dimension at least three, a closed transversal can be moved along the leaves to one without
double points. -/
theorem exists_injOn (hF : ∀ x, ∃ φ, IsC1Chart I F φ ∧ x ∈ φ.source) (hn : 3 ≤ n)
    (hper : Function.Periodic γ 1) (hγ : ∀ t, CrossesAt I F γ t) :
    ∃ ρ : ℝ → M, Function.Periodic ρ 1 ∧ (∀ t, CrossesAt I F ρ t) ∧
      (∀ t, ρ t ∈ leaf F (γ t)) ∧ InjOn ρ (Ico 0 1) := by
  have := F.t2Space
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).1
  obtain ⟨δ, hδ, hδγ⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun φ : {φ // IsC1Chart I F φ} => γ ⁻¹' φ.1.source)
    (fun φ => φ.1.open_source.preimage hcont)
    fun t _ => let ⟨φ, hφ, ht⟩ := hF (γ t); mem_iUnion.2 ⟨⟨φ, hφ⟩, ht⟩
  obtain ⟨r, hr, hrδ, hr'⟩ : ∃ r > 0, 6 * r < δ ∧ 2 * r < 1 / 2 :=
    ⟨min (δ / 12) (1 / 8), by positivity, by linarith [min_le_left (δ / 12) (1 / 8)],
      by linarith [min_le_right (δ / 12) (1 / 8)]⟩
  obtain ⟨T, hT, hTf, hcov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).finite_cover_balls hr
  obtain ⟨⟨φ₀, hφ₀⟩, -⟩ := hδγ 0 ⟨le_rfl, zero_le_one⟩
  have : Nonempty {φ // IsC1Chart I F φ} := ⟨⟨φ₀, hφ₀⟩⟩
  choose! φ hφ using hδγ
  -- make the distant pieces disjoint, one pair after another
  have key : ∀ P : Finset (ℝ × ℝ), (∀ p ∈ P, p.2 ∈ T ∧
      ∀ s ∈ closedBall p.1 r, ∀ k : ℤ, 2 * r < |s - p.2 - k|) →
      ∃ ρ : C(ℝ, M), Function.Periodic ρ 1 ∧ (∀ t, CrossesAt I F ρ t) ∧
        (∀ t, ρ t ∈ leaf F (γ t)) ∧
        (∀ c ∈ T, MapsTo ρ (closedBall c (6 * r)) (φ c).1.source) ∧
        ∀ p ∈ P, Disjoint (ρ '' closedBall p.1 r) (ρ '' closedBall p.2 r) := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨⟨γ, hcont⟩, hper, hγ, fun t => mem_leaf_self F _, fun c hc t ht =>
        hφ c (hT hc) (closedBall_subset_ball hrδ ht), by simp⟩
    | insert p P hp ih =>
      intro hP
      obtain ⟨ρ, hρp, hρ, hρl, hρT, hρP⟩ := ih fun q hq => hP q (Finset.mem_insert_of_mem hq)
      obtain ⟨hpT, hsep⟩ := hP p (Finset.mem_insert_self p P)
      have h𝒰 : ∀ᶠ f : C(ℝ, M) in 𝓝 ρ,
          (∀ c ∈ T, MapsTo f (closedBall c (6 * r)) (φ c).1.source) ∧
            ∀ q ∈ P, Disjoint (f '' closedBall q.1 r) (f '' closedBall q.2 r) := by
        refine ((eventually_all_finite hTf).2 fun c hc => ContinuousMap.eventually_mapsTo
          (isCompact_closedBall _ _) (φ c).1.open_source (hρT c hc)).and
            ((Filter.eventually_all_finset P).2 fun q hq => ?_)
        obtain ⟨U, W, hU, hW, h1, h2, hUW⟩ := SeparatedNhds.of_isCompact_isCompact
          ((isCompact_closedBall q.1 r).image ρ.continuous)
          ((isCompact_closedBall q.2 r).image ρ.continuous) (hρP q hq)
        filter_upwards [ContinuousMap.eventually_mapsTo (isCompact_closedBall _ _) hU
          (mapsTo_iff_image_subset.2 h1), ContinuousMap.eventually_mapsTo
          (isCompact_closedBall _ _) hW (mapsTo_iff_image_subset.2 h2)] with f hf hf'
        exact hUW.mono hf.image_subset hf'.image_subset
      obtain ⟨ρ', hρ', hp', h', hl', hd'⟩ := exists_push_disjoint hn hρp hρ (φ p.2).2 hr hr'
        (fun t ht => hρT p.2 hpT (closedBall_subset_closedBall (by linarith) ht)) hsep h𝒰
      exact ⟨ρ', hp', h', fun t => leaf_eq_of_mem (hρl t) ▸ hl' t, hρ'.1, fun q hq =>
        (Finset.mem_insert.1 hq).elim (fun h => h ▸ hd') (hρ'.2 q)⟩
  classical
  obtain ⟨ρ, hρp, hρ, hρl, hρT, hρP⟩ := key ((hTf.toFinset ×ˢ hTf.toFinset).filter fun p =>
    ∀ s ∈ closedBall p.1 r, ∀ k : ℤ, 2 * r < |s - p.2 - k|) fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_product, Finite.mem_toFinset] at hp
      exact ⟨hp.1.2, hp.2⟩
  -- close parameters have different images by the theorem of Rolle
  have hclose : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, |s - t| < 5 * r → ρ s = ρ t → s = t := by
    intro s hs t hst he
    obtain ⟨c, hc, hsc⟩ : ∃ c ∈ T, |s - c| < r := by simpa [Real.dist_eq] using hcov hs
    by_contra hne
    have hsrc : ∀ u ∈ uIcc s t, ρ u ∈ (φ c).1.source := fun u hu => hρT c hc (by
      have h1 := abs_sub_left_of_mem_uIcc hu
      rw [abs_sub_comm t s] at h1
      rw [mem_closedBall, Real.dist_eq]
      calc |u - c| ≤ |u - s| + |s - c| := abs_sub_le _ _ _
        _ ≤ 6 * r := by linarith)
    obtain ⟨u, hu, hu0⟩ := exists_deriv_eq_zero (f := fun u => ((φ c).1 (ρ u)).2 0)
      (min_lt_max.2 hne) (fun u hu => by
        have h1 := ((hρ u).deriv_ne_zero (φ c).2 (hsrc u hu)).2
        exact (differentiableAt_of_deriv_ne_zero h1).continuousAt.continuousWithinAt)
      (by rcases le_total s t with h | h <;> simp [h, he])
    exact ((hρ u).deriv_ne_zero (φ c).2 (hsrc u (Ioo_subset_Icc_self hu))).2 hu0
  refine ⟨ρ, hρp, hρ, hρl, fun s hs t ht he => ?_⟩
  by_cases hk : ∃ k : ℤ, |s - t - k| < 5 * r
  · obtain ⟨k, hk⟩ := hk
    have h1 := hclose s ⟨hs.1, hs.2.le⟩ (t + k) (by rwa [← sub_sub])
      (by rw [he]; simpa using ((hρp.int_mul k) t).symm)
    have h2 : k = 0 := by
      have h3 : (k : ℝ) < 1 := by linarith [hs.2, ht.1]
      have h4 : (-1 : ℝ) < k := by linarith [hs.1, ht.2]
      have h3' : k < 1 := by exact_mod_cast h3
      have h4' : -1 < k := by exact_mod_cast h4
      omega
    simpa [h2] using h1
  · push Not at hk
    obtain ⟨a, ha, hsa⟩ : ∃ c ∈ T, |s - c| < r := by
      simpa [Real.dist_eq] using hcov ⟨hs.1, hs.2.le⟩
    obtain ⟨b, hb, htb⟩ : ∃ c ∈ T, |t - c| < r := by
      simpa [Real.dist_eq] using hcov ⟨ht.1, ht.2.le⟩
    have hab : Disjoint (ρ '' closedBall a r) (ρ '' closedBall b r) := by
      refine hρP (a, b) ?_
      simp only [Finset.mem_filter, Finset.mem_product, Finite.mem_toFinset]
      refine ⟨⟨ha, hb⟩, fun u hu k => ?_⟩
      rw [mem_closedBall, Real.dist_eq] at hu
      have h1 := hk k
      have h2 : |s - t - k| ≤ |u - b - k| + |s - a| + |u - a| + |t - b| := by
        rw [show s - t - k = (u - b - k) + (s - a) - (u - a) - (t - b) by ring]
        exact (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans
          (add_le_add_left (abs_add_le _ _) _)) _)
      linarith
    exact absurd ⟨t, by simpa [Real.dist_eq] using htb.le, he.symm⟩
      (Set.disjoint_left.1 hab ⟨s, by simpa [Real.dist_eq] using hsa.le, rfl⟩)

end FurtherNotions
