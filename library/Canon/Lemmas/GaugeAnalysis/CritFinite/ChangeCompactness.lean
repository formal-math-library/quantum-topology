/-
Changes of gauge of connections with bounded forms on patches: bounds and convergent subsequences.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.Extraction
import Canon.Lemmas.GaugeAnalysis.CritFinite.Patch

/-!
# Compactness of changes of gauge

Connections on bundles over one atlas whose forms in axial gauges on finitely many patches have
locally bounded derivatives have changes of gauge with locally bounded derivatives, one order more,
as the changes solve `dg = g a - (χ* a') g`.  Hence a subsequence of all the changes converges
with all derivatives near every point of the links of the patches.

## Main results

* `GaugeAnalysis.PatchLink.exists_isBoundedFamily_change`: the bounds of the change.
* `GaugeAnalysis.exists_subseq_tendstoNear_changes`: one subsequence for finitely many links.
-/

open Set Filter Metric SmoothConvergence InstantonWeb
open scoped Manifold ContDiff Topology

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {S : Set M} {A : BifoldAtlas 3 I M S}

namespace PatchLink

variable {a b : Patch A} (l : PatchLink a b)

/-- **Bounds of the change of gauge.**  Where the forms of a family of connections in gauges of the
two patches are bounded of order `k`, the changes of gauge are bounded of order `k + 1`. -/
theorem exists_isBoundedFamily_change {ι : Type*} {P : ι → BifoldBundle A}
    {B : ι → FrameOneForm A} {u v : ι → Coord 3 → End3} (hB : ∀ n, (P n).IsConnection (B n))
    (hu : ∀ n, a.IsGauge (B n) (u n)) (hv : ∀ n, b.IsGauge (B n) (v n)) {x : Coord 3}
    (hx : x ∈ l.set) {k : ℕ} {V W : Set (Coord 3)} (hV : V ∈ 𝓝 x) (hW : W ∈ 𝓝 (l.map x))
    (ha : ∀ μ, IsBoundedFamily k (fun n => a.gaugedForm (B n) (u n) μ) V)
    (hb : ∀ μ, IsBoundedFamily k (fun n => b.gaugedForm (B n) (v n) μ) W) :
    ∃ O ∈ 𝓝 x, IsBoundedFamily (k + 1) (fun n => l.change (P n) (u n) (v n)) O := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem (l.isOpen_set.mem_nhds hx) hV)
      ((l.contDiffOn_map.continuousOn.continuousAt (l.isOpen_set.mem_nhds hx)).preimage_mem_nhds hW))
  have hOl : ball x r ⊆ l.set := fun y hy => (hsub (ball_subset_closedBall hy)).1.1
  have hK : IsCompact (closedBall x r) := isCompact_closedBall x r
  have hKl : closedBall x r ⊆ l.set := fun y hy => (hsub hy).1.1
  have hd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ l.map y) l.set :=
    l.contDiffOn_map.fderiv_of_isOpen l.isOpen_set le_rfl
  have hchange : ∀ n, ContDiffOn ℝ ∞ (l.change (P n) (u n) (v n)) (ball x r) := fun n =>
    (l.contDiffOn_change (hu n).1 (hv n).1).mono hOl
  refine ⟨ball x r, ball_mem_nhds x hr, IsBoundedFamily.of_gaugeChange
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (a' := fun μ n => a.gaugedForm (B n) (u n) μ)
    (a := fun μ n => l.pullBack (b.gaugedForm (B n) (v n)) μ)
    (IsBoundedFamily.of_norm_le isOpen_ball hchange (C := 1) fun n y hy => ?_) (fun μ => ?_)
    (fun μ => ?_) fun n μ y hy => ?_⟩
  · exact (CStarRing.norm_of_mem_unitary (mem_unitary_of_isRotation
      (l.isRotation_change (hu n).2.1 (hv n).2.1 (hOl hy)))).le
  · refine IsBoundedFamily.sum Finset.univ isOpen_ball fun ν _ => ?_
    refine IsBoundedFamily.bilinear (g := fun n y => b.gaugedForm (B n) (v n) ν (l.map y)) ?_
      ((hb ν).comp_right isOpen_ball l.isOpen_set l.contDiffOn_map hK ball_subset_closedBall hKl
        fun y hy => (hsub (ball_subset_closedBall hy)).2)
      (ContinuousLinearMap.lsmul ℝ ℝ (E := End3))
    exact IsBoundedFamily.of_smooth (ψ := fun y => fderiv ℝ l.map y (EuclideanSpace.single μ 1) ν)
      isOpen_ball l.isOpen_set ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn
        (hd.clm_apply contDiffOn_const)) hK ball_subset_closedBall hKl
  · exact (ha μ).mono isOpen_ball fun y hy => (hsub (ball_subset_closedBall hy)).1.2
  · rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact l.fderiv_change (hB n) (hu n) (hv n) (hOl hy) μ

end PatchLink

/-- **One subsequence for all the changes.**  For connections on bundles over one atlas with
gauges on finitely many patches in which the forms have, near each point of the open cubes of
half-width `r`, bounded derivatives of each order, one subsequence of the changes of gauge
converges with all derivatives on all links within those cubes. -/
theorem exists_subseq_tendstoNear_changes {σ : Type*} [Finite σ] {κ : Type*} {a : κ → Patch A}
    {src tgt : σ → κ} (l : ∀ e, PatchLink (a (src e)) (a (tgt e))) {r : ℝ}
    (hl : ∀ e, (l e).set ⊆ cube 3 r ∧ MapsTo (l e).map (l e).set (cube 3 r))
    {P : ℕ → BifoldBundle A} {B : ℕ → FrameOneForm A} {u : ℕ → κ → Coord 3 → End3}
    (hB : ∀ n, (P n).IsConnection (B n)) (hu : ∀ n i, (a i).IsGauge (B n) (u n i))
    (hbd : ∀ i, ∀ x ∈ cube 3 r, ∀ k μ,
      ∃ V ∈ 𝓝 x, IsBoundedFamily k (fun n => (a i).gaugedForm (B n) (u n i) μ) V) :
    ∃ (φ : ℕ → ℕ) (g : σ → Coord 3 → End3), StrictMono φ ∧ ∀ e, ∀ x ∈ (l e).set,
      TendstoNear atTop (fun n => (l e).change (P (φ n)) (u (φ n) (src e)) (u (φ n) (tgt e)))
        (g e) x := by
  refine exists_subseq_tendstoNear_finite (fun e => (l e).isOpen_set)
    (fun e n => (l e).change (P n) (u n (src e)) (u n (tgt e))) fun e x hx k => ?_
  choose V hV hVb using hbd (src e) x ((hl e).1 hx) k
  choose W hW hWb using hbd (tgt e) _ ((hl e).2 hx) k
  obtain ⟨O, hO, hOb⟩ := (l e).exists_isBoundedFamily_change hB (fun n => hu n (src e))
    (fun n => hu n (tgt e)) hx (interior_mem_nhds.2 (iInter_mem.2 hV))
    (interior_mem_nhds.2 (iInter_mem.2 hW))
    (fun μ => (hVb μ).mono isOpen_interior (interior_subset.trans (iInter_subset V μ)))
    fun μ => (hWb μ).mono isOpen_interior (interior_subset.trans (iInter_subset W μ))
  exact ⟨O, hO, hOb.of_le k.le_succ⟩

end GaugeAnalysis
