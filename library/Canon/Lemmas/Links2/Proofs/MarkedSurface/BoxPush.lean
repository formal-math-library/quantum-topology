/-
A push of a surface off its boundary inside a box.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.PlanePush
import Canon.Bridge.Proofs.MullerSkein.EdgeNonzero.Slide

/-!
# A push off the boundary inside a box

The push of the half plane off its boundary line, read in a box at a boundary point of a marked
surface, is a family of injective maps of the surface into itself which starts at the identity and
moves the boundary points of a neighbourhood into the interior.  It is smooth with injective
differentials off a marked centre.

## Main definitions and results

* `Published2.Links.MarkedSurface.boxPush`: the push.
* `Published2.Links.MarkedSurface.contMDiffAt_boxPush`,
  `Published2.Links.MarkedSurface.injective_mfderiv_boxPush`: it is an immersion off a marked
  centre.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {p : S.carrier} (B : BoundaryBox S p) (b : Bool)

open Classical in
/-- The **push of the surface in a box**, at the time `u`. -/
def boxPush (u : ℝ) (x : S.carrier) : S.carrier :=
  if x ∈ B.nbhd then B.point (planePush b u (B.coord x)) else x

/-- The points that the push moves at positive times, and the centre if it is marked. -/
def boxRegion : Set S.carrier := {x ∈ B.nbhd | 0 < pushCutoff b ‖B.coord x - pushCentre b‖}

variable {B b} {u : ℝ} {x : S.carrier}

/-- The region is open. -/
theorem isOpen_boxRegion : IsOpen (boxRegion B b) := by
  have hc : ContinuousOn (fun x => pushCutoff b ‖B.coord x - pushCentre b‖) B.nbhd :=
    (contDiff_pushCutoff b).continuous.comp_continuousOn
      ((B.contMDiffOn_coord.continuousOn.sub continuousOn_const).norm)
  exact hc.isOpen_inter_preimage B.isOpen_nbhd isOpen_Ioi

/-- The box is a neighbourhood of its point, which is in the region. -/
theorem mem_boxRegion : p ∈ boxRegion B b :=
  ⟨B.mem_nbhd, by rw [B.coord_self]; exact pushCutoff_norm_pushCentre b⟩

/-- The push keeps the coordinates of the box. -/
theorem planePush_coord_mem (hx : x ∈ B.nbhd) :
    planePush b u (B.coord x) ∈ B.coord '' B.nbhd := by
  have h0 := B.coord_nonneg x hx
  rcases le_total 1 ‖B.coord x - pushCentre b‖ with h | h
  · rw [planePush_of_cutoff h0 (pushCutoff_of_one_le h)]
    exact mem_image_of_mem _ hx
  · exact B.mem_image _ (planePush_apply_zero_nonneg h0) (abs_planePush_apply_le h)

/-- In the box the push is the push of the half plane. -/
theorem boxPush_mem (hx : x ∈ B.nbhd) :
    boxPush B b u x ∈ B.nbhd ∧ B.coord (boxPush B b u x) = planePush b u (B.coord x) := by
  rw [boxPush, if_pos hx]
  exact B.point_mem (planePush_coord_mem hx)

/-- Off the region nothing is moved. -/
theorem boxPush_of_notMem (hx : x ∉ boxRegion B b) : boxPush B b u x = x := by
  unfold boxPush
  split_ifs with h
  · rw [planePush_of_cutoff (B.coord_nonneg x h), B.point_coord x h]
    exact le_antisymm (not_lt.1 fun h' => hx ⟨h, h'⟩) (pushCutoff_mem b _).1
  · rfl

/-- At time zero nothing is moved. -/
theorem boxPush_time_zero : boxPush B b 0 x = x := by
  unfold boxPush
  split_ifs with h
  · rw [planePush_time_zero (B.coord_nonneg x h), B.point_coord x h]
  · rfl

/-- The push is injective. -/
theorem injective_boxPush : Function.Injective (boxPush B b u) := fun x y e => by
  have hn : ∀ {x}, x ∉ B.nbhd → boxPush B b u x = x := fun hx => if_neg hx
  by_cases hx : x ∈ B.nbhd <;> by_cases hy : y ∈ B.nbhd
  · have h := congrArg B.coord e
    rw [(boxPush_mem hx).2, (boxPush_mem hy).2] at h
    rw [← B.point_coord x hx, ← B.point_coord y hy,
      injOn_planePush (B.coord_nonneg x hx) (B.coord_nonneg y hy) h]
  · exact absurd (e ▸ (boxPush_mem hx).1) (by rwa [hn hy])
  · exact absurd (e ▸ (boxPush_mem hy).1) (by rwa [hn hx])
  · rwa [hn hx, hn hy] at e

/-- Interior points stay in the interior. -/
theorem boxPush_notMem_boundary (hx : x ∉ S.boundary) : boxPush B b u x ∉ S.boundary := by
  by_cases h : x ∈ B.nbhd
  · rw [← B.coord_zero_iff _ (boxPush_mem h).1, (boxPush_mem h).2]
    refine (planePush_apply_zero_pos_of_pos ?_).ne'
    exact lt_of_le_of_ne (B.coord_nonneg x h) fun e => hx ((B.coord_zero_iff x h).1 e.symm)
  · rwa [boxPush, if_neg h]

/-- The points of the region, except the centre, are moved into the interior. -/
theorem boxPush_notMem_boundary_of_mem (hx : x ∈ boxRegion B b) (hc : B.coord x ≠ pushCentre b)
    (hu : 0 < u) : boxPush B b u x ∉ S.boundary := by
  rw [← B.coord_zero_iff _ (boxPush_mem hx.1).1, (boxPush_mem hx.1).2]
  exact (planePush_apply_zero_pos (B.coord_nonneg x hx.1) hc hu hx.2).ne'

/-- Far from the centre, and near an unmarked centre, nothing is moved. -/
theorem eventually_boxPush_eq (h : x ∈ B.nbhd → B.coord x = pushCentre b ∧ b = false) :
    ∀ᶠ y in 𝓝 x, ∀ u, boxPush B b u y = y := by
  by_cases hx : x ∈ B.nbhd
  · obtain ⟨hc, rfl⟩ := h hx
    have hcont : ContinuousAt (fun y => ‖B.coord y - pushCentre false‖) x :=
      (((B.contMDiffOn_coord.continuousOn).continuousAt (B.isOpen_nbhd.mem_nhds hx)).sub
        continuousAt_const).norm
    have h0 : ‖B.coord x - pushCentre false‖ < 1 / 4 := by
      rw [hc, sub_self, norm_zero]; norm_num
    filter_upwards [hcont.eventually_lt_const h0] with y hy u
    exact boxPush_of_notMem fun h' => h'.2.ne' (pushCutoff_of_le hy.le)
  · set K : Set S.carrier := B.point '' (Metric.closedBall (pushCentre b) 1 ∩ {v | 0 ≤ v 0})
    have hsub : Metric.closedBall (pushCentre b) 1 ∩ {v | 0 ≤ v 0} ⊆ B.coord '' B.nbhd :=
      fun v hv => B.mem_image v hv.2 fun i => by
        have h1 : |(v - pushCentre b) i| ≤ 1 := by
          rw [← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le _ i).trans (mem_closedBall_iff_norm.1 hv.1)
        have h2 : |pushCentre b i| ≤ 1 := by
          cases b <;> fin_cases i <;> norm_num [pushCentre, abs_le]
        rw [PiLp.sub_apply] at h1
        have := abs_sub_abs_le_abs_sub (v i) (pushCentre b i)
        linarith
    have hK : IsClosed K := (((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))).image_of_continuousOn
        (B.contMDiffOn_point.continuousOn.mono hsub)).isClosed
    have hxK : x ∉ K := by
      rintro ⟨v, hv, rfl⟩
      exact hx (B.point_mem (hsub hv)).1
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy u
    refine boxPush_of_notMem fun h' => hy ⟨B.coord y, ⟨?_, B.coord_nonneg y h'.1⟩,
      B.point_coord y h'.1⟩
    rw [mem_closedBall_iff_norm]
    exact not_lt.1 fun h1 => h'.2.ne' (pushCutoff_of_one_le h1.le)

/-- The push is smooth off a marked centre. -/
theorem contMDiffAt_boxPush (h : x ∈ B.nbhd → b = true → B.coord x ≠ pushCentre b) (u : ℝ) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.carrier => boxPush B b q.1 q.2)
      (u, x) := by
  by_cases hx : x ∈ B.nbhd ∧ B.coord x ≠ pushCentre b
  · set O : Set S.carrier := {x ∈ B.nbhd | B.coord x ≠ pushCentre b}
    have hO : IsOpen O := B.contMDiffOn_coord.continuousOn.isOpen_inter_preimage B.isOpen_nbhd
      isOpen_ne
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
        (fun q : ℝ × S.carrier => (q.1, B.coord q.2)) (univ ×ˢ O) :=
      ContMDiffOn.prodMk_space contMDiff_fst.contMDiffOn
        (B.contMDiffOn_coord.comp contMDiff_snd.contMDiffOn fun q hq => hq.2.1)
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun q : ℝ × S.carrier => planePush b q.1 (B.coord q.2)) (univ ×ˢ O) :=
      ContMDiffOn.comp (I' := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)))
        (g := fun q : ℝ × EuclideanSpace ℝ (Fin 2) => planePush b q.1 q.2)
        (f := fun q : ℝ × S.carrier => (q.1, B.coord q.2))
        (contMDiffOn_iff_contDiffOn.2 contDiffOn_planePush) h1 fun q hq =>
          sub_pushCentre_mem (B.coord_nonneg _ hq.2.1) hq.2.2
    have h3 := (B.contMDiffOn_point.comp h2 fun q hq => planePush_coord_mem hq.2.1).congr
      fun q hq => (if_pos hq.2.1 : boxPush B b q.1 q.2 = _)
    exact h3.contMDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨trivial, hx⟩)
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have hev := eventually_boxPush_eq (B := B) (b := b) (x := x) fun hx' => by
      have hc : B.coord x = pushCentre b := not_not.1 fun hc => hx ⟨hx', hc⟩
      exact ⟨hc, by
        cases b
        · rfl
        · exact absurd hc (h hx' rfl)⟩
    exact (continuousAt_snd.eventually hev).mono fun q hq => hq q.1

/-- The push at one time is smooth off a marked centre. -/
theorem contMDiffAt_boxPush_apply (h : x ∈ B.nbhd → b = true → B.coord x ≠ pushCentre b) (u : ℝ) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (boxPush B b u) x :=
  (contMDiffAt_boxPush h u).comp x (contMDiffAt_const.prodMk contMDiffAt_id)

/-- The differentials of the push are injective off a marked centre. -/
theorem injective_mfderiv_boxPush (h : x ∈ B.nbhd → b = true → B.coord x ≠ pushCentre b) (u : ℝ) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (boxPush B b u) x) := by
  by_cases hx : x ∈ B.nbhd ∧ B.coord x ≠ pushCentre b
  · have hy := boxPush_mem (b := b) (u := u) hx.1
    have hD : ∀ {z}, z ∈ B.nbhd → HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) B.coord z
        (Canon.differential (𝓡∂ 2) (𝓡 2) B.coord z) := fun hz =>
      ((B.contMDiffOn_coord.contMDiffAt (B.isOpen_nbhd.mem_nhds hz)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have hf := ((contMDiffAt_boxPush_apply h u).mdifferentiableAt (by simp)).hasMFDerivAt
    have hq : DifferentiableAt ℝ (planePull b u) (B.coord (boxPush B b u x)) := by
      rw [hy.2]
      exact (contDiffOn_planePull.contDiffAt
        ((HalfPolar.isOpen_domain.preimage (continuous_id.sub continuous_const)).mem_nhds
          (planePush_sub_mem (B.coord_nonneg x hx.1) hx.2))).differentiableAt (by simp)
    have h1 := hq.hasFDerivAt.hasMFDerivAt.comp x ((hD hy.1).comp x hf)
    have he : B.coord =ᶠ[𝓝 x] planePull b u ∘ B.coord ∘ boxPush B b u := by
      filter_upwards [B.isOpen_nbhd.mem_nhds hx.1, (B.contMDiffOn_coord.continuousOn.continuousAt
        (B.isOpen_nbhd.mem_nhds hx.1)).eventually_ne hx.2] with z hz hz'
      rw [Function.comp_apply, Function.comp_apply, (boxPush_mem hz).2,
        planePull_planePush (B.coord_nonneg z hz) hz']
    have h2 := hasMFDerivAt_unique (hD hx.1) (h1.congr_of_eventuallyEq he)
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    refine B.eq_zero_of_differential_coord hx.1 ((DFunLike.congr_fun h2 w).trans ?_)
    let L := (fderiv ℝ (planePull b u) (B.coord (boxPush B b u x))).comp
      (Canon.differential (𝓡∂ 2) (𝓡 2) B.coord (boxPush B b u x))
    exact (congrArg L hw).trans (map_zero L)
  · have hev := eventually_boxPush_eq (B := B) (b := b) (x := x) fun hx' => by
      have hc : B.coord x = pushCentre b := not_not.1 fun hc => hx ⟨hx', hc⟩
      exact ⟨hc, by
        cases b
        · rfl
        · exact absurd hc (h hx' rfl)⟩
    have he : boxPush B b u =ᶠ[𝓝 x] id := hev.mono fun y hy => hy u
    rw [he.mfderiv_eq, mfderiv_id]
    exact Function.injective_id

end Published2.Links.MarkedSurface
