/-
Finitely many charts for closed orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.SmoothSection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Local

/-!
# Charts of closed orbifolds

Each point of a Riemannian orbifold has a neighbourhood which is the image of an open set of the
manifold over the orbifold, in one chart and one gauge there, on which finitely many moves act.  On
a closed orbifold finitely many of these windows, with a partition of unity, are enough.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.window`: the windows.
* `FurtherProofs.Orbifold.MetricFrame.weight`: the partition of unity.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.sum_weight`: finitely many functions add up to one.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}

variable (I) in
/-- The preferred chart at the chosen point over `c`. -/
abbrev OrbifoldSpace.chart (c : X) : PartialEquiv (Cover I X) E := extChartAt I (lift c : Cover I X)

namespace MetricFrame

variable (T : MetricFrame I X n)

private theorem exists_window (c : X) : ∃ W s, lift c ∈ W ∧ W ⊆ (chart I c).source ∩
    T.cover.source (T.cover.index (lift c)) ∧ IsUniformized W s :=
  exists_isUniformized_subset (Filter.inter_mem (extChartAt_source_mem_nhds (I := I) _)
    ((T.cover.isOpen_source _).mem_nhds (T.cover.mem_source_index _)))

/-- A neighbourhood of the chosen point over `c`, in its chart and in its gauge, on which finitely
many moves act. -/
def window (c : X) : Set (Cover I X) := (T.exists_window c).choose

/-- The moves which act on the window. -/
def windowMoves (c : X) : Finset (Move I X) := (T.exists_window c).choose_spec.choose

theorem lift_mem_window (c : X) : lift c ∈ T.window c :=
  (T.exists_window c).choose_spec.choose_spec.1

theorem window_subset_source (c : X) : T.window c ⊆ (chart I c).source :=
  fun _ hu => ((T.exists_window c).choose_spec.choose_spec.2.1 hu).1

theorem window_subset_gauge (c : X) : T.window c ⊆ T.cover.source (T.cover.index (lift c)) :=
  fun _ hu => ((T.exists_window c).choose_spec.choose_spec.2.1 hu).2

theorem isUniformized_window (c : X) : IsUniformized (T.window c) (T.windowMoves c) :=
  (T.exists_window c).choose_spec.choose_spec.2.2

/-- The window in the coordinates of the chart. -/
def windowImage (c : X) : Set E := (chart I c).target ∩ (chart I c).symm ⁻¹' T.window c

theorem image_window (c : X) : chart I c '' T.window c = T.windowImage c := by
  set φ := chart I c with hφ
  ext y
  refine ⟨?_, fun hy => ⟨φ.symm y, hy.2, φ.right_inv hy.1⟩⟩
  rintro ⟨u, hu, rfl⟩
  have h := T.window_subset_source c hu
  exact ⟨φ.map_source h, by rwa [mem_preimage, ← hφ, φ.left_inv h]⟩

variable [I.Boundaryless]

theorem isOpen_windowImage (c : X) : IsOpen (T.windowImage c) :=
  (continuousOn_extChartAt_symm _).isOpen_inter_preimage (isOpen_extChartAt_target _)
    (T.isUniformized_window c).isOpen

variable [T2Space X]

private theorem exists_weight : ∃ ρ : PartitionOfUnity X X univ,
    (∀ c, IsSmoothFunction I (ρ c)) ∧ ρ.IsSubordinate fun c => proj '' T.window c :=
  exists_smoothPartition I isClosed_univ _
    (fun c => isOpenMap_proj _ (T.isUniformized_window c).isOpen)
    fun x _ => mem_iUnion.2 ⟨x, lift x, T.lift_mem_window x, proj_lift x⟩

/-- A partition of unity by smooth functions with supports in the images of the windows. -/
def weight (c x : X) : ℝ := T.exists_weight.choose c x

theorem isSmoothFunction_weight (c : X) : IsSmoothFunction I (T.weight c) :=
  T.exists_weight.choose_spec.1 c

theorem tsupport_weight_subset (c : X) : tsupport (T.weight c) ⊆ proj '' T.window c :=
  T.exists_weight.choose_spec.2 c

theorem weight_nonneg (c x : X) : 0 ≤ T.weight c x := T.exists_weight.choose.nonneg c x

theorem weight_le_one (c x : X) : T.weight c x ≤ 1 := T.exists_weight.choose.le_one c x

/-- The part of a window over the support of its function. -/
def windowCore (c : X) : Set (Cover I X) := T.window c ∩ proj ⁻¹' tsupport (T.weight c)

/-- This part in the coordinates of the chart. -/
def coreImage (c : X) : Set E := chart I c '' T.windowCore c

theorem coreImage_subset (c : X) : T.coreImage c ⊆ T.windowImage c :=
  (image_mono inter_subset_left).trans (T.image_window c).subset

variable [CompactSpace X]

theorem isCompact_windowCore (c : X) : IsCompact (T.windowCore c) :=
  (T.isUniformized_window c).isCompact_inter_preimage (isClosed_tsupport _).isCompact
    (T.tsupport_weight_subset c)

theorem isCompact_coreImage (c : X) : IsCompact (T.coreImage c) :=
  (T.isCompact_windowCore c).image_of_continuousOn ((continuousOn_extChartAt _).mono
    (inter_subset_left.trans (T.window_subset_source c)))

/-- The points whose windows are used. -/
def chartIndex : Finset X :=
  T.exists_weight.choose.locallyFinite.finite_nonempty_of_compact.toFinset

/-- **Finitely many functions add up to one.** -/
theorem sum_weight (x : X) : ∑ c ∈ T.chartIndex, T.weight c x = 1 := by
  rw [← T.exists_weight.choose.sum_eq_one (mem_univ x)]
  refine (finsum_eq_sum_of_support_subset _ fun c hc => ?_).symm
  exact (Finite.mem_toFinset _).2 ⟨x, hc⟩

end MetricFrame

end FurtherProofs.Orbifold
