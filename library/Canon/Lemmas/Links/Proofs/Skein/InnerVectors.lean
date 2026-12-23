import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.SmoothLoopRepresentative
import Canon.Lemmas.Surface.EdgeGluingPuncture
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord
import Canon.Other.Proofs.Lemmas.Skein.Spin.GraphSign
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Paths of nonzero tangent vectors in the interior

On a manifold with boundary, of dimension at least two, any two nonzero tangent vectors at interior
points are joined by a smooth path of such vectors, as soon as the two points are joined by a path.

## Main results

* `Published.Links.InnerVectors.joinedIn_innerVectors`: a path.
* `Published.Links.InnerVectors.exists_contMDiff_innerVectors`: a smooth path.
* `Published.Links.InnerVectors.joined_opens`: an open part that contains the interior has the same
  path components.
-/

noncomputable section

open Set Bundle
open Canon.Skein
open scoped Manifold ContDiff Topology

namespace Published.Links.InnerVectors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (I M) in
/-- The nonzero tangent vectors at the interior points of a manifold. -/
def innerVectors : TopologicalSpace.Opens (TangentBundle I M) :=
  ⟨{v | v.2 ≠ 0} ∩ TotalSpace.proj ⁻¹' I.interior M,
    Canon.NonzeroTangent.isOpen_setOf_ne_zero.inter ((I.isOpen_interior (n := ∞) (by simp)).preimage
      (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)))⟩

/-- The plane has dimension at least two. -/
theorem one_lt_rank_plane : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- Nonzero tangent vectors at interior points are joined by a path of such vectors if the points
are joined by a path. -/
theorem joinedIn_innerVectors (hE : 1 < Module.rank ℝ E) {v w : TangentBundle I M}
    (hv : v ∈ innerVectors I M) (hw : w ∈ innerVectors I M) (h : Joined v.proj w.proj) :
    JoinedIn (innerVectors I M : Set (TangentBundle I M)) v w := by
  have hball : ∀ z : M, ∃ r > 0,
      Metric.ball (extChartAt I z z) r ∩ range I ⊆ (extChartAt I z).target :=
    fun z => Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin z)
  choose r hr hball using hball
  have hE' : IsPathConnected ({0}ᶜ : Set E) := isPathConnected_compl_singleton_of_one_lt_rank hE 0
  obtain ⟨e, he⟩ := hE'.nonempty
  -- near each point the vectors form a connected set
  let B : M → Set E := fun z => Metric.ball (extChartAt I z z) (r z)
  let U : M → Set M := fun z => (extChartAt I z).source ∩ extChartAt I z ⁻¹' B z
  have hUo : ∀ z, IsOpen (U z) := fun z =>
    (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      Metric.isOpen_ball
  have hU : ∀ z, z ∈ U z := fun z => ⟨mem_extChartAt_source z, Metric.mem_ball_self (hr z)⟩
  let W : M → Set (TangentBundle I M) := fun z => {u | u ∈ innerVectors I M ∧ u.proj ∈ U z}
  have hmeet : ∀ y z, y ∈ U z → (W y ∩ W z).Nonempty := fun y z hy => by
    obtain ⟨x, hx, hxi⟩ := mem_closure_iff_nhds.1 (I.dense_interior y) _
      (((hUo y).inter (hUo z)).mem_nhds ⟨hU y, hy⟩)
    exact ⟨⟨x, e⟩, ⟨⟨he, hxi⟩, hx.1⟩, ⟨he, hxi⟩, hx.2⟩
  have hW : ∀ z, IsPathConnected (W z) := fun z => by
    have h1 : W z = tangentPoint I z '' ((B z ∩ interior (range I)) ×ˢ {0}ᶜ) := by
      ext u
      constructor
      · rintro ⟨⟨h2, h3⟩, h4, h5⟩
        refine ⟨tangentCoord I z u, ⟨⟨h5, ?_⟩, fun h6 => h2 ?_⟩, tangentPoint_tangentCoord h4⟩
        · exact (isInteriorPoint_iff_extChartAt h4).1 h3
        · exact injective_mfderiv_extChartAt h4 ((h6 : _ = (0 : E)).trans (map_zero _).symm)
      · rintro ⟨q, ⟨⟨h2, h3⟩, h4⟩, rfl⟩
        have ht : q.1 ∈ (extChartAt I z).target := hball z ⟨h2, interior_subset h3⟩
        have hs := (extChartAt I z).map_target ht
        have hq := tangentCoord_tangentPoint (I := I) (q := q) ht
        refine ⟨⟨fun h5 => h4 ?_, ?_⟩, hs, ?_⟩
        · rw [← hq]
          show mfderiv I _ _ _ (tangentPoint I z q).2 = (0 : E)
          rw [h5]
          exact map_zero _
        · exact (isInteriorPoint_iff_extChartAt hs).2 (by
            rwa [(extChartAt I z).right_inv ht])
        · show extChartAt I z _ ∈ B z
          rwa [proj_tangentPoint, (extChartAt I z).right_inv ht]
    obtain ⟨q, hq, -⟩ := image_nonempty.1 (h1 ▸ (hmeet z z (hU z)).left)
    rw [h1]
    exact ((((convex_ball _ _).inter I.convex_range.interior).isPathConnected ⟨_, hq⟩).prod
      hE').image' ((contMDiffOn_tangentPoint z).continuousOn.mono fun q hq =>
        ⟨hball z ⟨hq.1.1, interior_subset hq.1.2⟩, trivial⟩)
  obtain ⟨γ⟩ := h
  refine (PreconnectedSpace.induction₂' (fun s t : unitInterval => ∀ u ∈ W (γ s), ∀ u' ∈ W (γ t),
    JoinedIn (innerVectors I M : Set (TangentBundle I M)) u u') (fun s => ?_)
      ⟨fun a b c h1 h2 u hu u' hu' => ?_⟩ 0 1) v ⟨hv, ?_⟩ w ⟨hw, ?_⟩
  · filter_upwards [γ.continuous.continuousAt.preimage_mem_nhds ((hUo (γ s)).mem_nhds (hU _))]
      with t ht
    obtain ⟨a, ha, ha'⟩ := hmeet _ _ ht
    have key : ∀ u ∈ W (γ s), ∀ u' ∈ W (γ t),
        JoinedIn (innerVectors I M : Set (TangentBundle I M)) u u' := fun u hu u' hu' =>
      (((hW _).joinedIn u hu a ha').mono fun _ h => h.1).trans
        (((hW _).joinedIn a ha u' hu').mono fun _ h => h.1)
    exact ⟨key, fun u hu u' hu' => (key u' hu' u hu).symm⟩
  · obtain ⟨a, ha⟩ := (hW (γ b)).nonempty
    exact (h1 u hu a ha).trans (h2 a ha u' hu')
  · rw [γ.source]
    exact hU _
  · rw [γ.target]
    exact hU _

/-- Two points of an open part that contains the interior of a manifold are joined there if they are
joined in the manifold. -/
theorem joined_opens [LocallyPathConnectedSpace H] (hE : 1 < Module.rank ℝ E)
    {U : TopologicalSpace.Opens M} (hU : I.interior M ⊆ U) {x y : U} (h : Joined (x : M) (y : M)) :
    Joined x y := by
  have := ChartedSpace.locallyPathConnectedSpace H U
  have key : ∀ z : U, ∃ z' : U, Joined z z' ∧ I.IsInteriorPoint (z' : M) := fun z => by
    obtain ⟨V, ⟨hV, hVc⟩, -⟩ := (path_connected_basis z).mem_iff.1 Filter.univ_mem
    obtain ⟨z', hz, hi⟩ := mem_closure_iff_nhds.1 (I.dense_interior z) V hV
    refine ⟨z', (hVc.joinedIn z (mem_of_mem_nhds hV) z' hz).joined, ?_⟩
    rw [I.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hb => (I.isInteriorPoint_iff_not_isBoundaryPoint z').1 hi
      ((Manifold.mem_boundary_opens_iff U z').2 hb)
  obtain ⟨x', hx, hx'⟩ := key x
  obtain ⟨y', hy, hy'⟩ := key y
  obtain ⟨e, he⟩ := (isPathConnected_compl_singleton_of_one_lt_rank hE (0 : E)).nonempty
  obtain ⟨γ, hγ⟩ := joinedIn_innerVectors hE (v := ⟨(x' : M), e⟩) (w := ⟨(y' : M), e⟩) ⟨he, hx'⟩
    ⟨he, hy'⟩ (((hx.map continuous_subtype_val).symm.trans h).trans (hy.map continuous_subtype_val))
  have h1 : JoinedIn (U : Set M) x' y' :=
    ⟨γ.map (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)), fun t => hU (hγ t).2⟩
  exact (hx.trans h1.joined_subtype).trans hy.symm

/-- **Smooth paths of nonzero vectors.** Nonzero tangent vectors at interior points are joined by a
smooth path of such vectors, resting near both ends, if the points are joined by a path. -/
theorem exists_contMDiff_innerVectors (hE : 1 < Module.rank ℝ E) {v w : TangentBundle I M}
    (hv : v ∈ innerVectors I M) (hw : w ∈ innerVectors I M) (h : Joined v.proj w.proj) :
    ∃ f : ℝ → TangentBundle I M, ContMDiff 𝓘(ℝ) I.tangent ∞ f ∧ (∀ t, f t ∈ innerVectors I M) ∧
      ∃ ε > (0 : ℝ), (∀ t ≤ ε, f t = v) ∧ ∀ t, 1 - ε ≤ t → f t = w := by
  obtain ⟨γ⟩ := (joinedIn_innerVectors hE hv hw h).joined_subtype
  obtain ⟨f, -, hf, ⟨ε, hε, h0, h1⟩, -⟩ := Manifold.exists_contMDiff_path_homotopic (I := I.tangent)
    (M := innerVectors I M) γ
  exact ⟨fun t => f t, contMDiff_subtype_val.comp hf, fun t => (f t).2, ε, hε,
    fun t ht => congrArg Subtype.val (h0 t ht), fun t ht => congrArg Subtype.val (h1 t ht)⟩

end Published.Links.InnerVectors
