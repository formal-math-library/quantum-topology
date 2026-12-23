/-
Surface charts at the two ends of a neck.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FrameChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NeckChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.NeckArrival

/-!
# Charts at the ends of a neck

Before a handle is attached in a chart the surface is the boundary of the two ends of its neck. Each
end has a surface chart whose vertical lines are the lines of the neck.

## Main definitions

* `IsEndCharts k`: the maps `k 0` and `k 1` straighten the boundaries of the two ends.

## Main results

* `exists_isEndCharts`: there are such maps.
* `IsEndCharts.isSurfaceChart`: on the manifold they are surface charts.
* `IsEndCharts.exists_ball`, `exists_neckCore_subset`: the part of the boundary near the middle disc
  is compact.
-/

open Set Filter Kuperberg Metric Manifold3.KKT Manifold
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The part of the boundary of the ends which is near the middle disc. -/
def neckRoof : Set VecThree := {q | neckCut q = 0 ∧ |q 2| ≤ 5 / 8}

/-- The maps `k 0` and `k 1` straighten the boundaries of the upper and of the lower end of the neck
and send the vertical lines near the origin to the lines of the neck. -/
structure IsEndCharts (k : Fin 2 → VecThree → VecThree) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (k i)
  injective : ∀ i, Function.Injective (k i)
  det_pos : ∀ i v, 0 < (fderiv ℝ (k i) v).det
  sign_eq : ∀ i v, SignType.sign (neckCut (k i v)) = SignType.sign (v 2)
  side : ∀ i v, 0 < neckSide i * k i v 2
  mem_box : ∀ i v, k i v ∈ neckBox
  line : ∀ i v, ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧
    fderiv ℝ (k i) v (EuclideanSpace.single 2 1) = -c • neckLine (neckSide i) (k i v)
  cover : neckRoof ⊆ ⋃ i, k i '' ball 0 1

/-- **The boundaries of the ends can be straightened.** -/
theorem exists_isEndCharts : ∃ k : Fin 2 → VecThree → VecThree, IsEndCharts k := by
  choose k h1 h2 h3 h4 _ _ h5 h6 h7 using fun i => exists_neckChart (neckSide_eq i)
  refine ⟨k, h1, h2, h3, h4, fun i v => (h5 i v).1, fun i v => ⟨(h5 i v).2.2.le, (h5 i v).2.1.le⟩,
    h6, fun q hq => ?_⟩
  have hq2 : q 2 ≠ 0 := fun h => (neckCut_pos h).ne' hq.1
  rcases lt_or_gt_of_ne hq2 with h | h
  · exact mem_iUnion.2 ⟨1, h7 1 q hq.1 (by simpa [neckSide] using h) hq.2⟩
  · exact mem_iUnion.2 ⟨0, h7 0 q hq.1 (by simpa [neckSide] using h) hq.2⟩

theorem isCompact_neckRoof : IsCompact neckRoof := by
  have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => |q 2| := by fun_prop
  refine isCompact_neckBox.of_isClosed_subset
    ((isClosed_eq contDiff_neckCut.continuous continuous_const).inter
      (isClosed_le h2 continuous_const)) fun q hq => neckCore_subset 0 ⟨?_, ?_, hq.2⟩
  · exact (neck_le_neckCut q).trans hq.1.le
  · rw [neg_zero]
    exact hq.1.ge

/-- **The points of the core in the ends are close to this part of the boundary.** -/
theorem exists_neckCore_subset {O : Set VecThree} (hO : IsOpen O) (hR : neckRoof ⊆ O) :
    ∃ s > 0, neckCore s ∩ {q | neckCut q ≤ 0} ⊆ O := by
  have h1 : IsCompact ((neckCore 1 ∩ {q | neckCut q ≤ 0}) \ O) :=
    isCompact_neckBox.of_isClosed_subset (((isClosed_neckCore 1).inter
      (isClosed_le contDiff_neckCut.continuous continuous_const)).sdiff hO)
        fun q hq => neckCore_subset 1 hq.1.1
  rcases eq_empty_or_nonempty ((neckCore 1 ∩ {q | neckCut q ≤ 0}) \ O) with h2 | h2
  · exact ⟨1, one_pos, sdiff_eq_empty.1 h2⟩
  · obtain ⟨q, hq, hmax⟩ := h1.exists_isMaxOn h2 contDiff_neckCut.continuous.continuousOn
    have h3 : neckCut q < 0 := lt_of_le_of_ne hq.1.2 fun h => hq.2 (hR ⟨h, hq.1.1.2.2⟩)
    refine ⟨min 1 (-neckCut q / 2), lt_min one_pos (by linarith), fun p hp => ?_⟩
    by_contra hpO
    have h4 := hp.1.2.1
    have h5 : p ∈ neckCore 1 := ⟨hp.1.1, by linarith [min_le_left 1 (-neckCut q / 2)], hp.1.2.2⟩
    have h6 : neckCut p ≤ neckCut q := hmax ⟨⟨h5, hp.2⟩, hpO⟩
    linarith [min_le_right 1 (-neckCut q / 2)]

namespace IsEndCharts

variable {k : Fin 2 → VecThree → VecThree} (hk : IsEndCharts k)
include hk

/-- The maps are open. -/
theorem isOpenMap (i : Fin 2) : IsOpenMap (k i) := by
  refine isOpenMap_iff_nhds_le.2 fun v => (Manifold.map_nhds_eq_of_bijective_mfderiv
    ((hk.smooth i).contMDiff.contMDiffAt.of_le (by simp)) ?_).ge
  rw [mfderiv_eq_fderiv]
  exact bijective_of_det_pos (hk.det_pos i v)

/-- A smaller ball is enough. -/
theorem exists_ball : ∃ ρ : ℝ, ρ < 1 ∧ neckRoof ⊆ ⋃ i, k i '' ball 0 ρ := by
  have h1 : neckRoof ⊆ ⋃ n : ℕ, ⋃ i, k i '' ball 0 (1 - 1 / ((n : ℝ) + 1)) := fun q hq => by
    obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 (hk.cover hq)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball_zero_iff.1 hv))
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨i, v, mem_ball_zero_iff.2 (by linarith), rfl⟩⟩
  have h2 : Directed (· ⊆ ·) fun n : ℕ => ⋃ i, k i '' ball 0 (1 - 1 / ((n : ℝ) + 1)) :=
    directed_of_isDirected_le fun m n hmn => iUnion_mono fun i => image_mono (ball_subset_ball (by
      have h3 : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by linarith)) 1))
  obtain ⟨n, hn⟩ := isCompact_neckRoof.elim_directed_cover _
    (fun n => isOpen_iUnion fun i => hk.isOpenMap i _ isOpen_ball) h1 h2
  exact ⟨_, sub_lt_self 1 (by positivity), hn⟩

end IsEndCharts

/-- The coordinates of a vector, moved on by one place. -/
def moveOn : VecThree →L[ℝ] VecThree :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[u 1, u 2, u 0]
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp }

theorem moveOn_apply (u : VecThree) : moveOn u = !₂[u 1, u 2, u 0] := rfl

theorem det_moveOn_pos : 0 < moveOn.det := by
  have h1 : (moveOn : VecThree →ₗ[ℝ] VecThree) ∘ₗ ((moveOn : VecThree →ₗ[ℝ] VecThree) ∘ₗ
      (moveOn : VecThree →ₗ[ℝ] VecThree)) = LinearMap.id := by
    refine LinearMap.ext fun u => ?_
    ext i
    fin_cases i <;> rfl
  have h2 := congrArg LinearMap.det h1
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_id] at h2
  have h3 : moveOn.det ^ 3 = 1 := by
    rw [pow_succ, pow_two, mul_assoc]
    exact h2
  exact (Odd.pow_pos_iff (by decide)).1 (h3 ▸ one_pos)

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h h' : M → ℝ}
  {φ : OpenPartialHomeomorph M VecThree} {k : Fin 2 → VecThree → VecThree}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the charts at the ends. -/
theorem IsEndCharts.mfderiv_eq (hk : IsEndCharts k) (hφ : IsNeckChart h h' φ)
    (hF : IsChartFrame φ neckBox F) (i : Fin 2) (v w : VecThree) :
    mfderiv (𝓡 3) (𝓡 3) (φ.symm ∘ k i) v w = F (φ.symm (k i v)) (moveOn (fderiv ℝ (k i) v w)) := by
  have h1 := ((((contMDiffOn_symm_of_mem_maximalAtlas hφ.mem_maximalAtlas).contMDiffAt
    (φ.open_target.mem_nhds (hφ.subset_target (hk.mem_box i v)))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp v (((hk.smooth i).differentiable
        (by simp) v).hasFDerivAt.hasMFDerivAt)).mfderiv
  have h2 : ∀ u : VecThree, u = !₂[moveOn u 2, moveOn u 0, moveOn u 1] := fun u => by
    ext j
    fin_cases j <;> rfl
  rw [h1, hF _ (hk.mem_box i v)]
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) φ.symm (k i v) : VecThree →L[ℝ] VecThree) (h2 _)

/-- **Surface charts at the ends of the neck.** -/
theorem IsEndCharts.isSurfaceChart (hk : IsEndCharts k) (hφ : IsNeckChart h h' φ)
    (hF : IsFraming o F) (hFφ : IsChartFrame φ neckBox F) (i : Fin 2) :
    IsSurfaceChart o h (φ.symm ∘ k i) := by
  refine ⟨fun v => ?_, fun v w he => hk.injective i (φ.symm.injOn
    (hφ.subset_target (hk.mem_box i v)) (hφ.subset_target (hk.mem_box i w)) he), fun v => ?_,
    fun v => ?_⟩
  · exact ((contMDiffOn_symm_of_mem_maximalAtlas hφ.mem_maximalAtlas).contMDiffAt
      (φ.open_target.mem_nhds (hφ.subset_target (hk.mem_box i v)))).comp v
        (hk.smooth i).contMDiff.contMDiffAt
  · have h1 : (moveOn.comp (fderiv ℝ (k i) v)).det = moveOn.det * (fderiv ℝ (k i) v).det :=
      LinearMap.det_comp _ _
    exact preservesAt_of_isFraming hF (A := moveOn.comp (fderiv ℝ (k i) v))
      (h1 ▸ mul_pos det_moveOn_pos (hk.det_pos i v)) fun w => hk.mfderiv_eq hφ hFφ i v w
  · exact (hφ.sign_cut _ (hk.mem_box i v)).trans (hk.sign_eq i v)

end Chart

end FurtherProofs.KuperbergFramed

end
