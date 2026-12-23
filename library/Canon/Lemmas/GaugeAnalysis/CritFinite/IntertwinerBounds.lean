/-
Bounds and limits of the averaged intertwiners of families of bundles.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.Intertwiner
import Canon.Lemmas.Gauge.Patching.SmoothConvergence

/-!
# Bounds and limits of the intertwiners

For families of pairs of bundles on patches the intertwiners are bounded to the order to which the
changes of frames are.  If the differences of the changes of frames are bounded to that order on a
scale `δ`, so is the distance of the intertwiners from one, and if the changes of frames have common
limits with all derivatives, the intertwiners tend to one.

## Main results

* `GaugeAnalysis.IsBoundedFamily.comp_left_scaled`: smooth maps keep scaled bounds.
* `GaugeAnalysis.Patch.isBoundedFamily_intertwiner`, `GaugeAnalysis.Patch.isBoundedFamily_intertwiner_sub`.
* `GaugeAnalysis.Patch.tendstoNear_intertwiner`, `GaugeAnalysis.eventually_frameChange_close`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb SmoothConvergence

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

namespace IsBoundedFamily

universe u

variable {ι : Type*} {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}
  {f : ι → E → F} {U V : Set E}

/-- A family that is zero near the other points of a larger open set is bounded there. -/
theorem of_zero_outside (hf : IsBoundedFamily k f U) (hV : IsOpen V)
    (hz : ∀ a, ∀ x ∈ V, x ∉ U → f a =ᶠ[𝓝 x] 0) : IsBoundedFamily k f V := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_bound
  refine ⟨hV, fun a x hx => ?_, C, hC0, fun a l hl x hx => ?_⟩
  · by_cases hxU : x ∈ U
    · exact (hf.contDiffAt a hxU).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hz a x hx hxU)).contDiffWithinAt
  · by_cases hxU : x ∈ U
    · exact hC a l hl x hxU
    · rw [((hz a x hx hxU).iteratedFDeriv ℝ l).eq_of_nhds,
        show (0 : E → F) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]
      simpa using hC0

/-- **Scaled bounds under smooth maps.**  If the scaled differences of the members from `y` are
bounded, so are those of their images under a map smooth near a convex compact set with the
values. -/
theorem comp_left_scaled (hf : IsBoundedFamily k f U) {W K : Set F} {Φ : F → G} (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ W) (hK : IsCompact K) (hKc : Convex ℝ K) (hKW : K ⊆ W)
    (hfK : ∀ a, MapsTo (f a) U K) {y : F} (hy : y ∈ K) {δ : ι → ℝ}
    (hd : IsBoundedFamily k (fun a x => (δ a)⁻¹ • (f a x - y)) U) :
    IsBoundedFamily k (fun a x => (δ a)⁻¹ • (Φ (f a x) - Φ y)) U := by
  have hdΦ : ∀ z ∈ K, DifferentiableAt ℝ Φ z := fun z hz =>
    (hΦ.contDiffAt (hW.mem_nhds (hKW hz))).differentiableAt (by simp)
  have hs : ∀ a, ContDiffOn ℝ ∞ (fun x => (δ a)⁻¹ • (Φ (f a x) - Φ y)) U := fun a =>
    ((hΦ.comp (hf.contDiffOn a) fun x hx => hKW (hfK a hx)).sub contDiffOn_const).const_smul
      (δ a)⁻¹
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn
    (((hΦ.fderiv_of_isOpen hW (m := ∞) (by simp)).continuousOn).mono hKW)
  obtain ⟨C, -, hC⟩ := hd.exists_norm_le
  have h0 : ∀ a, ∀ x ∈ U, ‖(δ a)⁻¹ • (Φ (f a x) - Φ y)‖ ≤ |L| * C := fun a x hx => by
    have h := hKc.norm_image_sub_le_of_norm_fderiv_le hdΦ
      (fun z hz => (hL z hz).trans (le_abs_self L)) hy (hfK a hx)
    have hc := mul_le_mul_of_nonneg_left (hC a x hx) (abs_nonneg L)
    rw [norm_smul] at hc ⊢
    refine le_trans ?_ hc
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have key : ∀ j, j ≤ k → IsBoundedFamily j (fun a x => (δ a)⁻¹ • (Φ (f a x) - Φ y)) U := by
    intro j
    induction j with
    | zero => exact fun _ => of_norm_le hf.isOpen hs h0
    | succ j _ =>
      refine fun hj => of_fderiv hf.isOpen hs h0
        ((((hf.of_le (show j ≤ k by omega)).comp_left hW (hΦ.fderiv_of_isOpen hW (by simp)) hK hKW
          hfK).bilinear (hd.of_le hj).fderiv (ContinuousLinearMap.compL ℝ E F G)).congr
            fun a x hx => ?_)
      have hfd : DifferentiableAt ℝ (f a) x := (hf.contDiffAt a hx).differentiableAt (by simp)
      have hcd : DifferentiableAt ℝ (fun z => Φ (f a z)) x := (hdΦ _ (hfK a hx)).comp x hfd
      beta_reduce
      rw [ContinuousLinearMap.compL_apply, fderiv_fun_const_smul (hcd.sub_const _),
        fderiv_fun_const_smul (hfd.sub_const _), fderiv_sub_const, fderiv_sub_const,
        show (fun z => Φ (f a z)) = Φ ∘ f a from rfl, fderiv_comp x (hdΦ _ (hfK a hx)) hfd,
        ContinuousLinearMap.comp_smul]
  exact key k le_rfl

end IsBoundedFamily

/-- The closure of a cube lies in every larger one. -/
theorem closure_cube_subset {r r' : ℝ} (h : r < r') : closure (cube 3 r) ⊆ cube 3 r' :=
  fun _ hx μ => (closure_minimal (fun _ hy => (hy μ).le)
    (isClosed_le (EuclideanSpace.proj μ : Coord 3 →L[ℝ] ℝ).continuous.abs continuous_const)
      hx).trans_lt h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {A : BifoldAtlas 3 I M (∅ : Set M)} {s : Finset (Patch A)}
  {ρ : SmoothPartitionOfUnity s I M univ} {ι : Type*}
  {P Q : ι → BifoldBundle A} {u w : ι → Patch A → Coord 3 → End3}

namespace Patch

variable (hρ : ρ.IsSubordinate fun b : s => b.1.point '' cube 3 (3 / 4)) (a : Patch A) {k : ℕ}

include hρ

/-- A term of an average is zero near the points off its overlap. -/
theorem weighted_eventuallyEq_zero (b : s) (F : Coord 3 → End3) {x : Coord 3}
    (hx : x ∈ cube 3 (3 / 4)) (h : x ∉ (a.overlap b.1 (7 / 8) (by norm_num)).set) :
    (fun y => ρ b (a.point y) • F y) =ᶠ[𝓝 x] 0 := by
  have hn : a.point x ∉ tsupport (ρ b) := fun hm => h (a.mem_overlap_of_mem_tsupport hρ b hx hm)
  filter_upwards [(a.contMDiffAt_point (a.cube_subset (by norm_num) hx)).continuousAt.preimage_mem_nhds
    ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)] with y hy
  simp [image_eq_zero_of_notMem_tsupport hy]

/-- Weighted sums of bounded families on the overlaps are bounded. -/
theorem isBoundedFamily_weighted {F : s → ι → Coord 3 → End3}
    (hF : ∀ b : s, IsBoundedFamily k (F b) (a.overlap b.1 (7 / 8) (by norm_num)).set) :
    IsBoundedFamily k (fun n x => ∑ b : s, ρ b (a.point x) • F b n x) (cube 3 (3 / 4)) := by
  refine .sum Finset.univ (isOpen_cube _) fun b _ => ?_
  have hopen : IsOpen (cube 3 (3 / 4) ∩ (a.overlap b.1 (7 / 8) (by norm_num)).set) :=
    (isOpen_cube _).inter (a.overlap b.1 (7 / 8) (by norm_num)).isOpen_set
  have hρs : ContDiffOn ℝ ∞ (fun y => ρ b (a.point y)) a.source := fun y hy =>
    (contMDiffAt_iff_contDiffAt.1 ((ρ b).contMDiff.contMDiffAt.comp y
      (a.contMDiffAt_point hy))).contDiffWithinAt
  have hweight : IsBoundedFamily k (fun (_ : ι) y => ρ b (a.point y))
      (cube 3 (3 / 4) ∩ (a.overlap b.1 (7 / 8) (by norm_num)).set) :=
    .of_smooth hopen a.isOpen_source hρs (isCompact_closure_cube (3 / 4))
      (inter_subset_left.trans subset_closure)
      ((closure_cube_subset (by norm_num)).trans (a.cube_subset le_rfl))
  refine (hweight.bilinear ((hF b).mono hopen inter_subset_right)
    (ContinuousLinearMap.lsmul ℝ ℝ)).of_zero_outside (isOpen_cube _) fun n x hx hxU => ?_
  exact a.weighted_eventuallyEq_zero hρ b (F b n) hx fun h => hxU ⟨hx, h⟩

/-- **The averages are bounded to the order of the changes of frames.** -/
theorem isBoundedFamily_average
    (hP : ∀ b ∈ s, IsBoundedFamily k (fun n => a.frameChange b (P n) (u n))
      (a.overlap b (7 / 8) (by norm_num)).set)
    (hQ : ∀ b ∈ s, IsBoundedFamily k (fun n => a.frameChange b (Q n) (w n))
      (a.overlap b (7 / 8) (by norm_num)).set) :
    IsBoundedFamily k (fun n => a.average ρ (P n) (Q n) (u n) (w n)) (cube 3 (3 / 4)) :=
  a.isBoundedFamily_weighted hρ fun b =>
    ((hQ b b.2).clm ((starL' ℝ : End3 ≃L[ℝ] End3) : End3 →L[ℝ] End3)).mul (hP b b.2)

variable (ha : a ∈ s) (hw : ∀ n, IsFrameField s (w n)) {η : ℝ} (hη : η < retractionRadius)
  (hclose : ∀ n, ∀ b ∈ s, ∀ x ∈ (a.overlap b (7 / 8) (by norm_num)).set,
    ‖a.frameChange b (P n) (u n) x - a.frameChange b (Q n) (w n) x‖ ≤ η)
  (hP : ∀ b ∈ s, IsBoundedFamily k (fun n => a.frameChange b (P n) (u n))
    (a.overlap b (7 / 8) (by norm_num)).set)
  (hQ : ∀ b ∈ s, IsBoundedFamily k (fun n => a.frameChange b (Q n) (w n))
    (a.overlap b (7 / 8) (by norm_num)).set)

include ha hw hη hclose hP hQ

/-- **The intertwiners are bounded to the order of the changes of frames.** -/
theorem isBoundedFamily_intertwiner :
    IsBoundedFamily k (fun n => a.intertwiner ρ (P n) (Q n) (u n) (w n)) (cube 3 (3 / 4)) :=
  (a.isBoundedFamily_average hρ hP hQ).comp_left isOpen_ball contDiffOn_nearestRotation
    (isCompact_closedBall (1 : End3) η) (closedBall_subset_ball hη) fun n _x hx =>
      mem_closedBall_iff_norm.2 (a.norm_average_sub_one_le hρ ha (hw n) (hclose n) hx)

/-- **The intertwiners are as near one as the changes of frames are to each other**, with the
derivatives up to the order of the bounds. -/
theorem isBoundedFamily_intertwiner_sub {δ : ι → ℝ}
    (hD : ∀ b ∈ s, IsBoundedFamily k (fun n x =>
      (δ n)⁻¹ • (a.frameChange b (P n) (u n) x - a.frameChange b (Q n) (w n) x))
      (a.overlap b (7 / 8) (by norm_num)).set) :
    IsBoundedFamily k (fun n x => (δ n)⁻¹ • (a.intertwiner ρ (P n) (Q n) (u n) (w n) x - 1))
      (cube 3 (3 / 4)) := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨n₀⟩⟩
  · exact ⟨isOpen_cube _, isEmptyElim, 0, le_rfl, isEmptyElim⟩
  have hη0 : 0 ≤ η := (norm_nonneg _).trans
    (a.norm_average_sub_one_le hρ ha (hw n₀) (hclose n₀) (zero_mem_cube (by norm_num)))
  have hd : IsBoundedFamily k (fun n x => (δ n)⁻¹ • (a.average ρ (P n) (Q n) (u n) (w n) x - 1))
      (cube 3 (3 / 4)) := by
    refine (a.isBoundedFamily_weighted hρ fun b => ((hQ b b.2).clm
      ((starL' ℝ : End3 ≃L[ℝ] End3) : End3 →L[ℝ] End3)).mul (hD b b.2)).congr fun n x hx => ?_
    show (δ n)⁻¹ • (a.average ρ (P n) (Q n) (u n) (w n) x - 1) = _
    rw [a.average_sub_one hρ ha (hw n) hx, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_comm, mul_smul_comm]
    rfl
  have h := (a.isBoundedFamily_average hρ hP hQ).comp_left_scaled isOpen_ball
    contDiffOn_nearestRotation (isCompact_closedBall (1 : End3) η) (convex_closedBall _ _)
    (closedBall_subset_ball hη) (fun n _x hx => mem_closedBall_iff_norm.2
      (a.norm_average_sub_one_le hρ ha (hw n) (hclose n) hx)) (mem_closedBall_self hη0) hd
  rw [nearestRotation_one] at h
  exact h

omit hη hclose hP hQ

/-- **Common limits of the changes of frames make the intertwiners tend to one.** -/
theorem tendstoNear_intertwiner {l : Filter ι}
    (hlim : ∀ b ∈ s, ∀ y ∈ (a.overlap b (7 / 8) (by norm_num)).set, ∃ g,
      TendstoNear l (fun n => a.frameChange b (P n) (u n)) g y ∧
        TendstoNear l (fun n => a.frameChange b (Q n) (w n)) g y)
    {x : Coord 3} (hx : x ∈ cube 3 (3 / 4)) :
    TendstoNear l (fun n => a.intertwiner ρ (P n) (Q n) (u n) (w n)) (fun _ => 1) x := by
  have hzero : TendstoNear l (fun (_ : ι) (_ : Coord 3) => (0 : End3)) (fun _ => 0) x :=
    tendstoNear_const isOpen_univ (mem_univ x) contDiffOn_const
  have hterm : ∀ b : s, TendstoNear l (fun n y => ρ b (a.point y) •
      (star (a.frameChange b (Q n) (w n) y) *
        (a.frameChange b (P n) (u n) y - a.frameChange b (Q n) (w n) y))) (fun _ => 0) x := by
    intro b
    by_cases hm : x ∈ (a.overlap b.1 (7 / 8) (by norm_num)).set
    · obtain ⟨g, hgP, hgQ⟩ := hlim b b.2 x hm
      have hxs := a.cube_subset (by norm_num) hx
      have hρs : ContDiffOn ℝ ∞ (fun y => ρ b (a.point y)) a.source := fun y hy =>
        (contMDiffAt_iff_contDiffAt.1 ((ρ b).contMDiff.contMDiffAt.comp y
          (a.contMDiffAt_point hy))).contDiffWithinAt
      have h := ((tendstoNear_const (l := l) a.isOpen_source hxs hρs).prodMk
        (hgQ.prodMk hgP)).comp isOpen_univ
          (Φ := fun p : ℝ × End3 × End3 => p.1 • (star p.2.1 * (p.2.2 - p.2.1)))
          (contDiff_fst.smul
            (((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
              ((contDiff_snd.comp contDiff_snd).sub (contDiff_fst.comp contDiff_snd)))).contDiffOn
          (mem_univ _)
      exact h.congr univ_mem (Eventually.of_forall fun n _ _ => rfl) fun y _ => by simp
    · refine hzero.congr ((a.weighted_eventuallyEq_zero hρ b (fun _ => 1) hx hm).filter_mono le_rfl)
        (Eventually.of_forall fun n y hy => ?_) fun _ _ => rfl
      rcases smul_eq_zero.1 (hy : ρ b (a.point y) • (1 : End3) = 0) with h | h
      · simp [h]
      · exact absurd h one_ne_zero
  have hsum : TendstoNear l (fun n y => ∑ b : s, ρ b (a.point y) •
      (star (a.frameChange b (Q n) (w n) y) *
        (a.frameChange b (P n) (u n) y - a.frameChange b (Q n) (w n) y))) (fun _ => 0) x := by
    classical
    induction (Finset.univ : Finset s) using Finset.induction_on with
    | empty => simpa using hzero
    | insert b t hb ih =>
      exact (((hterm b).prodMk ih).comp isOpen_univ (Φ := fun p : End3 × End3 => p.1 + p.2)
        contDiff_add.contDiffOn (mem_univ _)).congr univ_mem
          (Eventually.of_forall fun n _ _ => Finset.sum_insert hb) fun y _ => by simp
  have h1 : ContDiffOn ℝ ∞ (fun Y : End3 => nearestRotation (Y + 1)) (ball 0 retractionRadius) :=
    contDiffOn_nearestRotation.comp (contDiffOn_id.add contDiffOn_const) fun Y hY => by
      simpa [mem_ball_iff_norm] using hY
  refine (hsum.comp isOpen_ball h1 (mem_ball_self retractionRadius_pos)).congr
    ((isOpen_cube _).mem_nhds hx) (Eventually.of_forall fun n y hy => ?_)
    fun y _ => by simp [nearestRotation_one]
  show nearestRotation _ = nearestRotation (_ + 1)
  beta_reduce
  rw [← a.average_sub_one hρ ha (hw n) hy, sub_add_cancel]

end Patch

/-- Common limits of the changes of frames make them eventually close on the smaller overlaps. -/
theorem eventually_frameChange_close [T2Space M] {l : Filter ι} {r : ℝ} (hr : r < 1)
    (hlim : ∀ a ∈ s, ∀ b ∈ s, ∀ x ∈ (a.overlap b 1 le_rfl).set, ∃ g,
      TendstoNear l (fun n => a.frameChange b (P n) (u n)) g x ∧
        TendstoNear l (fun n => a.frameChange b (Q n) (w n)) g x)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in l, ∀ a ∈ s, ∀ b ∈ s, ∀ x ∈ (a.overlap b r hr.le).set,
      ‖a.frameChange b (P n) (u n) x - a.frameChange b (Q n) (w n) x‖ ≤ η := by
  refine (Finset.eventually_all s).2 fun a ha => (Finset.eventually_all s).2 fun b hb => ?_
  have hc : ∀ c : Patch A, closure (cube 3 r) ⊆ c.source := fun c =>
    (closure_cube_subset hr).trans (c.cube_subset le_rfl)
  have hK : IsCompact (closure (cube 3 r) ∩ a.point ⁻¹' (b.point '' closure (cube 3 r))) :=
    (Patch.isCompact_closure_cube r).of_isClosed_subset
      ((a.continuousOn_point.mono (hc a)).preimage_isClosed_of_isClosed isClosed_closure
        ((Patch.isCompact_closure_cube r).image_of_continuousOn
          (b.continuousOn_point.mono (hc b))).isClosed)
      inter_subset_left
  have hsub : (a.overlap b r hr.le).set ⊆
      closure (cube 3 r) ∩ a.point ⁻¹' (b.point '' closure (cube 3 r)) :=
    inter_subset_inter subset_closure (preimage_mono (image_mono subset_closure))
  suffices h : ∀ᶠ n in l, ∀ x ∈ closure (cube 3 r) ∩ a.point ⁻¹' (b.point '' closure (cube 3 r)),
      ‖a.frameChange b (P n) (u n) x - a.frameChange b (Q n) (w n) x‖ ≤ η from
    h.mono fun n hn x hx => hn x (hsub hx)
  refine hK.induction_on (p := fun t => ∀ᶠ n in l, ∀ x ∈ t,
      ‖a.frameChange b (P n) (u n) x - a.frameChange b (Q n) (w n) x‖ ≤ η)
    (Eventually.of_forall fun _ _ hx => hx.elim)
    (fun _ _ hst ht => ht.mono fun n hn x hx => hn x (hst hx))
    (fun _ _ hs' ht => (hs'.and ht).mono fun n hn x hx => hx.elim (hn.1 x) (hn.2 x))
    fun x hx => ?_
  obtain ⟨g, ⟨V, hV, hxV, -, -, hP⟩, ⟨V', hV', hxV', -, -, hQ⟩⟩ := hlim a ha b hb x
    ⟨closure_cube_subset hr hx.1, image_mono (closure_cube_subset hr) hx.2⟩
  refine ⟨V ∩ V', mem_nhdsWithin_of_mem_nhds ((hV.inter hV').mem_nhds ⟨hxV, hxV'⟩), ?_⟩
  filter_upwards [(hP 0).eventually_norm_sub_lt (half_pos hη),
    (hQ 0).eventually_norm_sub_lt (half_pos hη)] with n h1 h2 y hy
  have e : a.frameChange b (P n) (u n) y - a.frameChange b (Q n) (w n) y =
      (a.frameChange b (P n) (u n) y - g y) - (a.frameChange b (Q n) (w n) y - g y) := by abel
  rw [e]
  exact (norm_sub_le _ _).trans ((add_lt_add (h1 y hy.1) (h2 y hy.2)).le.trans_eq (add_halves η))

end GaugeAnalysis

end
