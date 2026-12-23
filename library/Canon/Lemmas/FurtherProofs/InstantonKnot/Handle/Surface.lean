/-
The slice of the cylinder over a three-manifold with a handle in a ball.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Level

/-!
# A slice with a handle

In the cylinder `ℝ × Y` over a closed three-manifold the slice of height zero is given a handle over
a ball in `Y`.  The result is a closed three-manifold, the connected sum of `Y` with the product of
the circle and the sphere.

## Main definitions

* `FurtherProofs.InstantonKnot.Handle.Ball`: a ball in a three-manifold.
* `FurtherProofs.InstantonKnot.Handle.Ball.height`: the function that cuts out the slice.
* `FurtherProofs.InstantonKnot.Handle.Ball.slice`: the slice with a handle.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

variable (Y) in
/-- A ball in a three-manifold, with its coordinates. -/
structure Ball extends PartialDiffeomorph (𝓡 3) (𝓡 3) Y (EuclideanSpace ℝ (Fin 3)) ∞ where
  /-- The coordinates are the points of the unit ball. -/
  target_eq : target = Metric.ball 0 1

namespace Ball

variable (e : Ball Y)

open Classical in
/-- The height, lowered in a tube over the ball. -/
def height (z : ℝ × Y) : ℝ :=
  ramp z.1 - if z.2 ∈ e.source then bump (z.1, e.toFun z.2) else 0

variable {e} {z : ℝ × Y}

theorem height_of_mem (hz : z.2 ∈ e.source) : e.height z = level (z.1, e.toFun z.2) := by
  rw [height, if_pos hz, level]

theorem height_of_notMem (hz : z.2 ∉ e.source) : e.height z = ramp z.1 := by
  rw [height, if_neg hz, sub_zero]

/-- The part of the ball under the tube. -/
def core (e : Ball Y) : Set Y := e.toPartialEquiv.symm '' Metric.closedBall 0 (3 / 4)

theorem closedBall_subset (e : Ball Y) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4) ⊆ e.target := by
  rw [e.target_eq]
  exact Metric.closedBall_subset_ball (by norm_num)

theorem core_subset (e : Ball Y) : e.core ⊆ e.source :=
  image_subset_iff.2 fun _ hx => e.map_target (e.closedBall_subset hx)

theorem isCompact_core (e : Ball Y) : IsCompact e.core :=
  (isCompact_closedBall 0 (3 / 4)).image_of_continuousOn
    (e.contMDiffOn_invFun.continuousOn.mono e.closedBall_subset)

theorem mem_core_iff {y : Y} (hy : y ∈ e.source) : y ∈ e.core ↔ ‖e.toFun y‖ ≤ 3 / 4 := by
  refine ⟨?_, fun h => ⟨_, mem_closedBall_zero_iff.2 h, e.left_inv hy⟩⟩
  rintro ⟨x, hx, rfl⟩
  rw [e.right_inv (e.closedBall_subset hx)]
  exact mem_closedBall_zero_iff.1 hx

theorem height_of_notMem_core (hz : z.2 ∉ e.core) : e.height z = ramp z.1 := by
  by_cases h : z.2 ∈ e.source
  · rw [height_of_mem h, level, sub_eq_self, bump_eq_zero_iff, ← not_lt]
    exact fun h' => hz ((mem_core_iff h).2 (norm_lt_of_spread_lt h').le)
  · exact height_of_notMem h

theorem contMDiffAt_prodMk (hz : z.2 ∈ e.source) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      (fun z : ℝ × Y => (z.1, e.toFun z.2)) z :=
  contMDiffAt_fst.prodMk_space
    ((e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hz)).comp z contMDiffAt_snd)

theorem contMDiff_height [T2Space Y] (e : Ball Y) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ e.height := fun z => by
  by_cases h : z.2 ∈ e.core
  · refine (contDiff_level.contMDiff.contMDiffAt.comp z
      (contMDiffAt_prodMk (e.core_subset h))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (e.core_subset h))] with z' hz'
    exact height_of_mem hz'
  · refine (contDiff_ramp.contMDiff.contMDiffAt.comp z contMDiffAt_fst).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (e.isCompact_core.isClosed.isOpen_compl.mem_nhds h)] with z' hz'
    exact height_of_notMem_core hz'

/-- A function is regular at a point if it is so along a map. -/
theorem exists_mfderiv_eq {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → ℝ} {g : V → M} {h : V → ℝ} {p : V}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (g p)) (hg : MDifferentiableAt 𝓘(ℝ, V) I g p)
    (hfg : f ∘ g =ᶠ[𝓝 p] h) (hp : fderiv ℝ h p ≠ 0) (r : ℝ) :
    ∃ v, mfderiv I 𝓘(ℝ, ℝ) f (g p) v = r := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hp
  have h1 : mfderiv I 𝓘(ℝ, ℝ) f (g p) (mfderiv 𝓘(ℝ, V) I g p u) = fderiv ℝ h p u := by
    rw [← hfg.fderiv_eq, ← mfderiv_eq_fderiv, mfderiv_comp p hf hg]
    rfl
  refine ⟨(r / fderiv ℝ h p u) • mfderiv 𝓘(ℝ, V) I g p u, ?_⟩
  rw [map_smul, h1]
  exact div_mul_cancel₀ r hu

theorem isRegularZeroSet [T2Space Y] [IsManifold (𝓡 3) ∞ Y] (e : Ball Y) :
    Manifold.IsRegularZeroSet (𝓘(ℝ, ℝ).prod (𝓡 3)) 3 fun _ : Fin 1 => e.height where
  contMDiff _ := e.contMDiff_height
  isInteriorPoint _ _ := BoundarylessManifold.isInteriorPoint
  finrank_eq := by simp [Module.finrank_prod, add_comm]
  surjective := by
    rintro ⟨t, y⟩ hz w
    have h0 : e.height (t, y) = 0 := hz 0
    have hf := (e.contMDiff_height (t, y)).mdifferentiableAt (by simp)
    suffices h : ∃ v, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) e.height (t, y) v = w 0 by
      obtain ⟨v, hv⟩ := h
      exact ⟨v, fun l => by rw [Subsingleton.elim l 0]; exact hv⟩
    by_cases hy : y ∈ e.source
    · let g : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ × Y := fun p => (p.1, e.toPartialEquiv.symm p.2)
      have hg : g (t, e.toFun y) = (t, y) := Prod.ext rfl (e.left_inv hy)
      have hy' := e.open_target.mem_nhds (e.map_source hy)
      rw [height_of_mem hy] at h0
      rw [← hg] at hf ⊢
      refine exists_mfderiv_eq hf ?_ (h := level) ?_ (fderiv_level_ne_zero h0) _
      · exact (contDiff_fst.contMDiff.contMDiffAt.prodMk
          ((e.contMDiffOn_invFun.contMDiffAt hy').comp (t, e.toFun y)
            contDiff_snd.contMDiff.contMDiffAt)).mdifferentiableAt (by simp)
      · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hy'] with p hp
        refine (height_of_mem (e.map_target hp)).trans (congrArg level (Prod.ext rfl ?_))
        exact e.right_inv hp
    · rw [height_of_notMem hy, ramp_eq_zero_iff] at h0
      subst h0
      refine exists_mfderiv_eq (g := fun t : ℝ => (t, y)) hf
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const) (h := ramp)
        (.of_forall fun t => height_of_notMem hy) (fun h => zero_ne_one (α := ℝ) ?_) _
      rw [← deriv_ramp_zero, ← fderiv_apply_one_eq_deriv, h, zero_apply]

/-- The slice with a handle. -/
def slice (e : Ball Y) : Set (ℝ × Y) := Manifold.zeroSet fun _ : Fin 1 => e.height

theorem mem_slice_iff : z ∈ e.slice ↔ e.height z = 0 :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- Away from the handle the slice has height zero. -/
theorem mem_slice_iff_of_notMem_core (hz : z.2 ∉ e.core) : z ∈ e.slice ↔ z.1 = 0 := by
  rw [mem_slice_iff, height_of_notMem_core hz, ramp_eq_zero_iff]

/-- The part of the slice over a set away from the handle. -/
def preimageHomeomorph {S : Set Y} (hS : ∀ y ∈ S, y ∉ e.core) :
    S ≃ₜ (fun y : e.slice => y.1.2) ⁻¹' S where
  toFun y := ⟨⟨(0, y.1), (mem_slice_iff_of_notMem_core (hS y y.2)).2 rfl⟩, y.2⟩
  invFun y := ⟨y.1.1.2, y.2⟩
  left_inv _ := rfl
  right_inv y := Subtype.ext (Subtype.ext (Prod.ext
    ((mem_slice_iff_of_notMem_core (hS _ y.2)).1 y.1.2).symm rfl))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_const.prodMk continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)

theorem isConnected_preimage {S : Set Y} (hS : ∀ y ∈ S, y ∉ e.core) (hc : IsConnected S) :
    IsConnected ((fun y : e.slice => y.1.2) ⁻¹' S) := by
  have := isConnected_iff_connectedSpace.1 hc
  exact isConnected_iff_connectedSpace.2
    ((preimageHomeomorph hS).surjective.connectedSpace (preimageHomeomorph hS).continuous)

theorem height_of_two_le (hz : 2 ≤ |z.1|) : e.height z = ramp z.1 := by
  by_cases h : z.2 ∈ e.source
  · rw [height_of_mem h, level, sub_eq_self, bump_eq_zero_iff]
    exact spread_of_two_le hz
  · exact height_of_notMem h

theorem abs_lt_two (hz : |e.height z| ≤ 1 / 2) : |z.1| < 2 := by
  by_contra! h
  rw [height_of_two_le h] at hz
  rcases le_abs'.1 h with h | h
  · rw [ramp_of_le (by linarith), abs_of_neg (by linarith)] at hz
    linarith
  · rw [ramp_of_half_le (by linarith)] at hz
    norm_num at hz

theorem isCompact_abs_height_le [T2Space Y] [CompactSpace Y] (e : Ball Y) :
    IsCompact {z | |e.height z| ≤ 1 / 2} :=
  ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod isCompact_univ).of_isClosed_subset
    (isClosed_le e.contMDiff_height.continuous.abs continuous_const)
    fun _ hz => ⟨abs_le.1 (abs_lt_two hz).le, mem_univ _⟩

theorem zero_mem_slice (e : Ball Y) : (0, e.toPartialEquiv.symm 0) ∈ e.slice := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ e.target := e.closedBall_subset (by norm_num)
  refine mem_slice_iff.2 ((height_of_mem (e.map_target h0)).trans ?_)
  rw [level, ramp_of_le (by norm_num), e.right_inv h0, zero_sub, neg_eq_zero, bump_eq_zero_iff]
  norm_num [spread]

instance (e : Ball Y) : Nonempty e.slice := ⟨⟨_, e.zero_mem_slice⟩⟩

section Manifold

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] (e)

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) e.slice := e.isRegularZeroSet.chartedSpace

instance : IsManifold (𝓡 3) ∞ e.slice := e.isRegularZeroSet.isManifold

instance [CompactSpace Y] : CompactSpace e.slice :=
  isCompact_iff_compactSpace.1 (e.isCompact_abs_height_le.of_isClosed_subset
    e.isRegularZeroSet.isClosed fun z hz => by
      rw [mem_ofPred, mem_slice_iff.1 hz, abs_zero]
      norm_num)

theorem contMDiff_val : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Subtype.val : e.slice → ℝ × Y) :=
  e.isRegularZeroSet.contMDiff_val

variable {e} in
/-- A map to the slice is smooth if it is so as a map to the cylinder. -/
theorem contMDiffOn_of_comp_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] {g : P → e.slice} {s : Set P}
    (hg : ContMDiffOn I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun p => (g p : ℝ × Y)) s) :
    ContMDiffOn I (𝓡 3) ∞ g s :=
  e.isRegularZeroSet.contMDiffOn_of_comp_val hg

end Manifold

end Ball

end FurtherProofs.InstantonKnot.Handle

end
