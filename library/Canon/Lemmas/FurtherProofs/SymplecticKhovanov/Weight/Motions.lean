/-
Diffeomorphisms of a vector space that preserve a submanifold.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.Bordism.Torus.GraphChart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Motions of a submanifold

In a graph chart a submanifold is moved along itself by a diffeomorphism of the whole space that is
the identity off a small ball.

## Main definitions

* `SymplecticKhovanov.IsMotion V O h h'`: `h` is a diffeomorphism that preserves `V`.
* `SymplecticKhovanov.chartMove`: a motion in a chart.

## Main results

* `SymplecticKhovanov.eventually_isMotion`: small motions in a chart are diffeomorphisms.
-/

open Set Filter Function Module Topology HigherBord
open scoped ContDiff NNReal

noncomputable section

namespace SymplecticKhovanov

variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {V O O' : Set E} {h h' k k' : E → E} {d : ℕ} {x : E}

/-- The diffeomorphism `h` of the whole space, with the inverse `h'`, preserves `V` and moves only
points of a compact subset of `O`. -/
structure IsMotion (V O : Set E) (h h' : E → E) : Prop where
  contDiff : ContDiff ℝ ∞ h
  contDiff_inv : ContDiff ℝ ∞ h'
  leftInverse : LeftInverse h' h
  rightInverse : RightInverse h' h
  mapsTo : MapsTo h V V
  mapsTo_inv : MapsTo h' V V
  exists_isCompact : ∃ K ⊆ O, IsCompact K ∧ ∀ y ∉ K, h y = y

theorem isMotion_id : IsMotion V ∅ id id :=
  ⟨contDiff_id, contDiff_id, fun _ => rfl, fun _ => rfl, mapsTo_id V, mapsTo_id V, ∅, Subset.rfl,
    isCompact_empty, fun _ _ => rfl⟩

theorem IsMotion.comp (hk : IsMotion V O' k k') (hh : IsMotion V O h h') :
    IsMotion V (O' ∪ O) (k ∘ h) (h' ∘ k') := by
  obtain ⟨K, hKO, hK, hK'⟩ := hh.exists_isCompact
  obtain ⟨L, hLO, hL, hL'⟩ := hk.exists_isCompact
  refine ⟨hk.contDiff.comp hh.contDiff, hh.contDiff_inv.comp hk.contDiff_inv,
    hk.leftInverse.comp hh.leftInverse, hk.rightInverse.comp hh.rightInverse,
    hk.mapsTo.comp hh.mapsTo, hh.mapsTo_inv.comp hk.mapsTo_inv, L ∪ K, union_subset_union hLO hKO,
    hL.union hK, fun y hy => ?_⟩
  rw [comp_apply, hK' y fun h => hy (.inr h), hL' y fun h => hy (.inl h)]

theorem IsMotion.mono (hh : IsMotion V O h h') (hO : O ⊆ O') : IsMotion V O' h h' :=
  { hh with exists_isCompact := hh.exists_isCompact.imp fun _ hK => ⟨hK.1.trans hO, hK.2⟩ }

theorem IsMotion.symm (hh : IsMotion V O h h') : IsMotion V O h' h := by
  obtain ⟨K, hKO, hK, hK'⟩ := hh.exists_isCompact
  refine ⟨hh.contDiff_inv, hh.contDiff, hh.rightInverse, hh.leftInverse, hh.mapsTo_inv, hh.mapsTo,
    K, hKO, hK, fun y hy => ?_⟩
  nth_rw 1 [← hK' y hy]
  exact hh.leftInverse y

/-- A motion preserves a set outside which it does nothing. -/
theorem IsMotion.mapsTo_self (hh : IsMotion V O h h') : MapsTo h O O := by
  obtain ⟨K, hKO, -, hK⟩ := hh.exists_isCompact
  intro y hy
  by_cases hyK : h y ∈ K
  · exact hKO hyK
  · rwa [hh.leftInverse.injective (hK _ hyK)]

theorem IsMotion.iterate (hh : IsMotion V univ h h') (n : ℕ) : IsMotion V univ h^[n] h'^[n] := by
  induction n with
  | zero => exact isMotion_id.mono (empty_subset _)
  | succ n ih =>
    rw [iterate_succ, iterate_succ']
    exact (ih.comp hh).mono (subset_univ _)

/-- Small smooth families of compact support. -/
theorem eventually_exists_inverse [FiniteDimensional ℝ E] {g : Q × E → E} (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ y, g (0, y) = 0) {K : Set E} (hK : IsCompact K) (hgK : ∀ s, ∀ y ∉ K, g (s, y) = 0) :
    ∀ᶠ s in 𝓝 (0 : Q), ∃ h', ContDiff ℝ ∞ h' ∧ LeftInverse h' (fun y => y + g (s, y)) ∧
      RightInverse h' fun y => y + g (s, y) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 : ∀ s y, HasFDerivAt (fun y => g (s, y))
      ((fderiv ℝ g (s, y)).comp (ContinuousLinearMap.inr ℝ Q E)) y := fun s y =>
    (hg.differentiable (by simp) (s, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)
  have h2 : Continuous fun z : Q × E =>
      ‖(fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ Q E)‖₊ :=
    ((hg.continuous_fderiv (by simp)).clm_comp continuous_const).nnnorm
  have h3 : ∀ᶠ s in 𝓝 (0 : Q), ∀ y ∈ K,
      ‖(fderiv ℝ g (s, y)).comp (ContinuousLinearMap.inr ℝ Q E)‖₊ < 1 / 2 := by
    refine hK.eventually_forall_of_forall_eventually fun y _ =>
      h2.continuousAt.eventually_lt_const ?_
    have h4 : (fderiv ℝ g (0, y)).comp (ContinuousLinearMap.inr ℝ Q E) = 0 :=
      (h1 0 y).unique ((hasFDerivAt_const (0 : E) y).congr_of_eventuallyEq (.of_forall hg0))
    change ‖(fderiv ℝ g (0, y)).comp (ContinuousLinearMap.inr ℝ Q E)‖₊ < 1 / 2
    rw [h4, nnnorm_zero]
    norm_num
  filter_upwards [h3] with s hs
  have h4 : LipschitzWith (1 / 2) fun y => g (s, y) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (fun y => (h1 s y).differentiableAt) fun y => ?_
    rw [(h1 s y).fderiv]
    by_cases hy : y ∈ K
    · exact (hs y hy).le
    · have h5 : (fun y => g (s, y)) =ᶠ[𝓝 y] fun _ => 0 :=
        eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hy) fun z hz => hgK s z hz
      rw [(h1 s y).unique ((hasFDerivAt_const (0 : E) y).congr_of_eventuallyEq h5), nnnorm_zero]
      exact zero_le
  have h5 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  refine ⟨(LipschitzPerturbation.homeomorph _ h4 h5).symm,
    LipschitzPerturbation.contDiff_homeomorph_symm h4 h5 (by simp)
      (hg.comp (contDiff_const.prodMk contDiff_id)),
    (LipschitzPerturbation.homeomorph _ h4 h5).left_inv,
    (LipschitzPerturbation.homeomorph _ h4 h5).right_inv⟩

/-- The points of `V` near `x` are moved by `w` in the chart. -/
def chartMove (C : GraphChart d V x) (b : E → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (y : E) : E :=
  y + (C.param (C.proj (y - x) + b y • w (C.proj (y - x))) - C.param (C.proj (y - x)))

theorem chartMove_param (C : GraphChart d V x) (b : E → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    chartMove C b w (C.param u) = C.param (u + b (C.param u) • w u) := by
  rw [chartMove, C.proj_param, add_sub_cancel]

theorem chartMove_of_eq_zero (C : GraphChart d V x) {b : E → ℝ}
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {y : E} (hy : b y = 0) :
    chartMove C b w y = y := by
  rw [chartMove, hy, zero_smul, add_zero, sub_self, add_zero]

/-- There are bump functions in a chart. -/
theorem exists_chartBump (C : GraphChart d V x) (hO : O ∈ 𝓝 x) :
    ∃ b : ContDiffBump x, ∀ y ∈ Metric.closedBall x b.rOut,
      y ∈ O ∧ y ∈ C.nhd ∧ ‖C.proj (y - x)‖ ≤ C.radius / 2 := by
  have h1 : ∀ᶠ y in 𝓝 x, ‖C.proj (y - x)‖ < C.radius / 2 := by
    refine Tendsto.eventually_lt_const (half_pos C.radius_pos)
      (Continuous.tendsto' (by fun_prop) x 0 ?_)
    rw [sub_self, map_zero, norm_zero]
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ C.nhd := C.isOpen_nhd.mem_nhds C.mem_nhd
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (Eventually.and hO (h2.and h1))
  refine ⟨⟨r / 4, r / 2, by positivity, by linarith⟩, fun y hy => ?_⟩
  obtain ⟨h2, h3, h4⟩ := h y (Metric.closedBall_subset_ball (half_lt_self hr) hy)
  exact ⟨h2, h3, h4.le⟩

/-- **Small moves in a chart** are diffeomorphisms of the whole space that preserve `V`. -/
theorem eventually_isMotion [FiniteDimensional ℝ E] [FiniteDimensional ℝ Q] (C : GraphChart d V x)
    {b : ContDiffBump x} (hb : ∀ y ∈ Metric.closedBall x b.rOut,
      y ∈ O ∧ y ∈ C.nhd ∧ ‖C.proj (y - x)‖ ≤ C.radius / 2)
    {w : Q × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hw : ContDiff ℝ ∞ w)
    (hw0 : ∀ u, w (0, u) = 0) :
    ∀ᶠ s in 𝓝 (0 : Q), ∃ h', IsMotion V O (chartMove C b fun u => w (s, u)) h' := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let g : Q × E → E := fun z => C.param (C.proj (z.2 - x) + b z.2 • w (z.1, C.proj (z.2 - x))) -
    C.param (C.proj (z.2 - x))
  have h1 : ContDiff ℝ ∞ fun z : Q × E => C.proj (z.2 - x) :=
    C.proj.contDiff.comp (contDiff_snd.sub contDiff_const)
  have hg : ContDiff ℝ ∞ g := (C.contDiff_param.comp (h1.add ((b.contDiff.comp contDiff_snd).smul
    (hw.comp (contDiff_fst.prodMk h1))))).sub (C.contDiff_param.comp h1)
  have h2 : ∀ᶠ s in 𝓝 (0 : Q), ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) C.radius,
      ‖w (s, u)‖ < C.radius / 2 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun u _ =>
      hw.continuous.norm.continuousAt.eventually_lt_const ?_
    change ‖w (0, u)‖ < C.radius / 2
    rw [hw0, norm_zero]
    exact half_pos C.radius_pos
  filter_upwards [h2, eventually_exists_inverse hg (fun y => by simp [g, hw0])
    (isCompact_closedBall x b.rOut) fun s y hy => by
      simp [g, b.zero_of_le_dist (not_le.1 hy).le]] with s hs hs'
  obtain ⟨h', hh', hl, hr⟩ := hs'
  have e1 : (fun y => y + g (s, y)) = chartMove C b fun u => w (s, u) := rfl
  rw [e1] at hl hr
  have h3 : ∀ y ∉ Metric.closedBall x b.rOut, chartMove C b (fun u => w (s, u)) y = y :=
    fun y hy => chartMove_of_eq_zero C _ (b.zero_of_le_dist (not_le.1 hy).le)
  have h4 : ∀ y ∈ Metric.closedBall x b.rOut, C.proj (y - x) + b y • w (s, C.proj (y - x)) ∈
      Metric.ball 0 C.radius := fun y hy => by
    have h5 := (hb y hy).2.2
    rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    have h6 := hs (C.proj (y - x))
      (mem_closedBall_zero_iff.2 (h5.trans (half_le_self C.radius_pos.le)))
    have h7 : ‖b y • w (s, C.proj (y - x))‖ ≤ ‖w (s, C.proj (y - x))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
    linarith
  refine ⟨h', ⟨contDiff_id.add (hg.comp (contDiff_const.prodMk contDiff_id)), hh', hl, hr,
    fun y hy => ?_, fun z hz => ?_, Metric.closedBall x b.rOut, fun y hy => (hb y hy).1,
    isCompact_closedBall _ _, h3⟩⟩
  · by_cases hyb : y ∈ Metric.closedBall x b.rOut
    · obtain ⟨h5, h6⟩ := C.param_proj hy (hb y hyb).2.1
      have h7 := h4 y hyb
      rw [← h6, chartMove_param, h6]
      exact (C.param_mem h7).1
    · rwa [h3 y hyb]
  · have hzy := hr z
    set y := h' z with hy
    by_cases hyb : y ∈ Metric.closedBall x b.rOut
    · have hzb : z ∈ Metric.closedBall x b.rOut := by
        by_contra hzb
        have h5 := h3 z hzb
        rw [← hl z, h5, ← hy] at hzb
        exact hzb hyb
      obtain ⟨h5, h6⟩ := C.param_proj hz (hb z hzb).2.1
      have h7 : C.proj (z - x) = C.proj (y - x) + b y • w (s, C.proj (y - x)) := by
        have h8 : z - x = (y - x) + ((C.param (C.proj (y - x) + b y • w (s, C.proj (y - x))) - x) -
            (C.param (C.proj (y - x)) - x)) := by
          rw [← hzy]
          change y + _ - x = _
          abel
        rw [h8, map_add, map_sub C.proj (_ - x) (_ - x), C.proj_param, C.proj_param]
        abel
      have h8 : y = C.param (C.proj (y - x)) := by
        have h9 : y + (C.param (C.proj (y - x) + b y • w (s, C.proj (y - x))) -
            C.param (C.proj (y - x))) = z := hzy
        rw [← h7, h6] at h9
        rw [← sub_eq_zero]
        rw [← sub_eq_zero] at h9
        rw [← h9]
        abel
      rw [h8]
      exact (C.param_mem (mem_ball_zero_iff.2
        ((hb y hyb).2.2.trans_lt (half_lt_self C.radius_pos)))).1
    · rw [h3 y hyb] at hzy
      rwa [hzy]

end SymplecticKhovanov
