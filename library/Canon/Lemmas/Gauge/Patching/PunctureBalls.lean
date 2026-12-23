/-
Coordinate balls around finitely many points of a manifold and the exhaustion they give.
-/
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Separation.Hausdorff

/-!
# Coordinate balls around finitely many points

About each point of a finite set there is a smooth chart centred at it, and one radius for which
the coordinate balls lie in the targets and have disjoint preimages.  Off the preimages of smaller
and smaller balls a compact manifold is an increasing union of compact sets.  In Uhlenbeck's
compactness theorem this is the exhaustion of the complement of the bubble points.

## Main results

* `GaugePatching.exists_disjoint_coordinate_balls`: the charts and the radius.
* `GaugePatching.isCompact_outsideBalls`, `GaugePatching.isOpen_outsideClosedBalls`: the sets off
  the balls.
-/

open Set Metric
open scoped ContDiff Topology Manifold

noncomputable section

namespace GaugePatching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {σ : Type*}

/-- The points off the coordinate balls of radius `r`. -/
def outsideBalls (e : σ → OpenPartialHomeomorph M E) (r : ℝ) : Set M :=
  {x | ∀ s, x ∈ (e s).source → r ≤ ‖e s x‖}

/-- The points off the closed coordinate balls of radius `r`. -/
def outsideClosedBalls (e : σ → OpenPartialHomeomorph M E) (r : ℝ) : Set M :=
  {x | ∀ s, x ∈ (e s).source → r < ‖e s x‖}

omit [ChartedSpace E M] [NormedSpace ℝ E] in
/-- Off closed balls is off open ones. -/
theorem outsideClosedBalls_subset {e : σ → OpenPartialHomeomorph M E} {r : ℝ} :
    outsideClosedBalls e r ⊆ outsideBalls e r :=
  fun _ hx s hs => (hx s hs).le

omit [ChartedSpace E M] [NormedSpace ℝ E] in
/-- On a compact space the points off the open balls form a compact set. -/
theorem isCompact_outsideBalls [CompactSpace M] (e : σ → OpenPartialHomeomorph M E) (r : ℝ) :
    IsCompact (outsideBalls e r) := by
  have : outsideBalls e r = ⋂ s, ((e s).source ∩ e s ⁻¹' ball 0 r)ᶜ := by
    ext x
    simp [outsideBalls, imp_iff_not_or]
  rw [this]
  exact (isClosed_iInter fun s =>
    ((e s).isOpen_inter_preimage isOpen_ball).isClosed_compl).isCompact

omit [ChartedSpace E M] [NormedSpace ℝ E] in
/-- The points off finitely many closed balls inside the targets form an open set. -/
theorem isOpen_outsideClosedBalls [T2Space M] [ProperSpace E] [Finite σ]
    (e : σ → OpenPartialHomeomorph M E) {r : ℝ}
    (htarget : ∀ s, closedBall (0 : E) r ⊆ (e s).target) :
    IsOpen (outsideClosedBalls e r) := by
  have : outsideClosedBalls e r = (⋃ s, (e s).symm '' closedBall (0 : E) r)ᶜ := by
    ext x
    simp only [outsideClosedBalls, mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_image, not_exists,
      not_and]
    refine ⟨?_, fun h s hs => not_le.1 fun hle =>
      h s (e s x) (mem_closedBall_zero_iff.2 hle) ((e s).left_inv hs)⟩
    rintro h s z hz rfl
    have := h s ((e s).map_target (htarget s hz))
    rw [(e s).right_inv (htarget s hz)] at this
    exact this.not_ge (mem_closedBall_zero_iff.1 hz)
  rw [this]
  exact (isClosed_iUnion_of_finite fun s => ((isCompact_closedBall (0 : E) r).image_of_continuousOn
    ((e s).continuousOn_symm.mono (htarget s))).isClosed).isOpen_compl

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Disjoint coordinate balls.**  Finitely many points have smooth charts centred at them and a
radius for which the balls lie in the targets and their preimages are disjoint and contained in
given neighbourhoods. -/
theorem exists_disjoint_coordinate_balls [T2Space M] [Finite σ] {p : σ → M}
    (hp : Function.Injective p) (W : σ → Set M) (hW : ∀ s, W s ∈ 𝓝 (p s)) :
    ∃ (e : σ → OpenPartialHomeomorph M E) (R : ℝ), 0 < R ∧
      (∀ s, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e s) (e s).source ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e s).symm (e s).target) ∧
      (∀ s, p s ∈ (e s).source ∧ e s (p s) = 0 ∧ closedBall (0 : E) R ⊆ (e s).target ∧
        (e s).source ∩ e s ⁻¹' ball 0 R ⊆ W s) ∧
      Pairwise fun s t => Disjoint ((e s).source ∩ e s ⁻¹' ball 0 R)
        ((e t).source ∩ e t ⁻¹' ball 0 R) := by
  classical
  obtain ⟨V, hV, hdisj⟩ := (finite_range p).t2_separation
  let Ve : σ → OpenPartialHomeomorph M E := fun s =>
    ((chartAt E (p s)).transHomeomorph (Homeomorph.addRight (-chartAt E (p s) (p s)))).restrOpen
      (V (p s) ∩ interior (W s)) ((hV (p s)).2.inter isOpen_interior)
  have hsrc : ∀ s, (Ve s).source =
      (chartAt E (p s)).source ∩ (V (p s) ∩ interior (W s)) := fun s => rfl
  have hval : ∀ s x, Ve s x = chartAt E (p s) x + -chartAt E (p s) (p s) := fun _ _ => rfl
  have hp0 : ∀ s, p s ∈ (Ve s).source ∧ Ve s (p s) = 0 := fun s =>
    ⟨(hsrc s).symm ▸ ⟨mem_chart_source E (p s), (hV (p s)).1, mem_interior_iff_mem_nhds.2 (hW s)⟩,
      by rw [hval, add_neg_cancel]⟩
  have hR : ∀ s, ∃ R > 0, closedBall (0 : E) R ⊆ (Ve s).target := fun s =>
    nhds_basis_closedBall.mem_iff.1 ((Ve s).open_target.mem_nhds
      ((hp0 s).2 ▸ (Ve s).map_source (hp0 s).1))
  choose R hR0 hRt using hR
  obtain ⟨R₀, hR₀0, hR₀⟩ : ∃ R₀ > 0, ∀ s, R₀ ≤ R s := by
    rcases isEmpty_or_nonempty σ with h | h
    · exact ⟨1, one_pos, fun s => isEmptyElim s⟩
    · obtain ⟨s₀, hs₀⟩ := Finite.exists_min R
      exact ⟨R s₀, hR0 s₀, hs₀⟩
  refine ⟨Ve, R₀, hR₀0, fun s => ⟨?_, ?_⟩, fun s => ⟨(hp0 s).1, (hp0 s).2,
    (closedBall_subset_closedBall (hR₀ s)).trans (hRt s),
    fun x hx => interior_subset ((hsrc s).subset hx.1).2.2⟩, fun s t hst => ?_⟩
  · have h : ContDiff ℝ ∞ fun z : E => z + -chartAt E (p s) (p s) :=
      contDiff_id.add contDiff_const
    exact (h.contMDiff.comp_contMDiffOn
      ((contMDiffOn_chart (n := ∞)).mono inter_subset_left)).congr fun x _ => hval s x
  · have h : ∀ z ∈ (Ve s).target,
        z + chartAt E (p s) (p s) ∈ (chartAt E (p s)).target ∧
          (Ve s).symm z = (chartAt E (p s)).symm (z + chartAt E (p s) (p s)) := by
      intro z hz
      have hx := ((Ve s).map_target hz)
      have h1 : z + chartAt E (p s) (p s) = chartAt E (p s) ((Ve s).symm z) := by
        conv_lhs => rw [← (Ve s).right_inv hz, hval]
        abel
      rw [h1]
      exact ⟨(chartAt E (p s)).map_source ((hsrc s).subset hx).1,
        ((chartAt E (p s)).left_inv ((hsrc s).subset hx).1).symm⟩
    exact ((contMDiffOn_chart_symm (n := ∞)).comp
      (show ContDiff ℝ ∞ fun z : E => z + chartAt E (p s) (p s) from
        contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun z hz => (h z hz).1).congr
      fun z hz => (h z hz).2
  · exact (hdisj ⟨s, rfl⟩ ⟨t, rfl⟩ (hp.ne hst)).mono
      (fun x hx => ((hsrc s).subset hx.1).2.1) fun x hx => ((hsrc t).subset hx.1).2.1

end GaugePatching
