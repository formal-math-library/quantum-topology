/-
Bounds on the changes of frames between gauges on the overlaps of smaller cubes.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.Intertwiner
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameCells

/-!
# Changes of gauge on overlaps

If gauged forms are bounded of order `k` on all smaller cubes, the changes of gauge between two
patches are bounded of order `k + 1` on the whole overlap of any smaller cubes, and so are their
differences times scalars where those of the forms are.

## Main results

* `GaugeAnalysis.Patch.isBoundedFamily_change`, `GaugeAnalysis.Patch.isBoundedFamily_change_sub`.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {A : BifoldAtlas 3 I M (∅ : Set M)} {ι : Type*}
  {P : ι → BifoldBundle A} {B B' : ι → FrameOneForm A} {u u' : ι → Patch A → Coord 3 → End3}
  {s : Set (Patch A)} {k : ℕ} {r : ℝ}

/-- The closure of an overlap of smaller cubes is compact in the overlap of the unit cubes. -/
theorem Patch.closure_overlap_subset (a b : Patch A) (hr : r < 1) :
    IsCompact (closure (a.overlap b r hr.le).set) ∧
      closure (a.overlap b r hr.le).set ⊆ (a.overlap b 1 le_rfl).set := by
  have ha : closure (cube 3 r) ⊆ cube 3 1 := closure_cube_subset hr
  have hK : IsCompact (closure (cube 3 r) ∩ a.point ⁻¹' (b.point '' closure (cube 3 r))) :=
    (Patch.isCompact_closure_cube r).of_isClosed_subset
      ((a.continuousOn_point.mono (ha.trans (a.cube_subset le_rfl))).preimage_isClosed_of_isClosed
        isClosed_closure ((Patch.isCompact_closure_cube r).image_of_continuousOn
          (b.continuousOn_point.mono (ha.trans (b.cube_subset le_rfl)))).isClosed)
      inter_subset_left
  have hsub : closure (a.overlap b r hr.le).set ⊆
      closure (cube 3 r) ∩ a.point ⁻¹' (b.point '' closure (cube 3 r)) :=
    closure_minimal (fun x hx => ⟨subset_closure hx.1, image_mono subset_closure hx.2⟩) hK.isClosed
  exact ⟨hK.of_isClosed_subset isClosed_closure hsub,
    hsub.trans (inter_subset_inter ha (preimage_mono (image_mono ha)))⟩

variable (hB : ∀ n, (P n).IsConnection (B n)) (hu : ∀ n, ∀ a ∈ s, a.IsGauge (B n) (u n a))
  (hform : ∀ a ∈ s, ∀ μ, ∀ r < 1,
    IsBoundedFamily k (fun n => a.gaugedForm (B n) (u n a) μ) (cube 3 r))
  {a b : Patch A} (ha : a ∈ s) (hb : b ∈ s) (hr : r < 1)

include hB hu hform ha hb hr

/-- **The changes of gauge are bounded of one order more than the forms.** -/
theorem Patch.isBoundedFamily_change :
    IsBoundedFamily (k + 1) (fun n => a.frameChange b (P n) (u n))
      (a.overlap b r hr.le).set := by
  obtain ⟨hc, hsub⟩ := a.closure_overlap_subset b hr
  refine IsBoundedFamily.of_locally (a.overlap b r hr.le).isOpen_set hc fun x hx => ?_
  set l := a.overlap b 1 le_rfl
  obtain ⟨r₁, hr₁, hx₁⟩ := exists_lt_one_mem_cube (l.subset_cube (hsub hx))
  obtain ⟨r₂, hr₂, hx₂⟩ := exists_lt_one_mem_cube (l.mapsTo (hsub hx))
  exact l.exists_isBoundedFamily_change hB (fun n => hu n a ha) (fun n => hu n b hb) (hsub hx)
    ((isOpen_cube r₁).mem_nhds hx₁) ((isOpen_cube r₂).mem_nhds hx₂)
    (fun μ => hform a ha μ r₁ hr₁) fun μ => hform b hb μ r₂ hr₂

/-- **Differences of changes of gauge times scalars are bounded of one order more than those of
the forms.** -/
theorem Patch.isBoundedFamily_change_sub (hB' : ∀ n, (P n).IsConnection (B' n))
    (hu' : ∀ n, ∀ a ∈ s, a.IsGauge (B' n) (u' n a))
    (hform' : ∀ a ∈ s, ∀ μ, ∀ r < 1,
      IsBoundedFamily k (fun n => a.gaugedForm (B' n) (u' n a) μ) (cube 3 r))
    (c : ι → ℝ) (hdu : ∀ a ∈ s, ∀ r < 1,
      IsBoundedFamily 0 (fun n x => c n • (u' n a x - u n a x)) (cube 3 r))
    (hdform : ∀ a ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily k (fun n x =>
      c n • (a.gaugedForm (B' n) (u' n a) μ x - a.gaugedForm (B n) (u n a) μ x)) (cube 3 r)) :
    IsBoundedFamily (k + 1)
      (fun n x => c n • (a.frameChange b (P n) (u' n) x - a.frameChange b (P n) (u n) x))
      (a.overlap b r hr.le).set := by
  obtain ⟨hc, hsub⟩ := a.closure_overlap_subset b hr
  exact IsBoundedFamily.of_locally (a.overlap b r hr.le).isOpen_set hc fun x hx =>
    exists_isBoundedFamily_change_sub (a.overlap b 1 le_rfl) hB hB' hu hu' hform hform' c hdu
      hdform ha hb (hsub hx)

end GaugeAnalysis

end
