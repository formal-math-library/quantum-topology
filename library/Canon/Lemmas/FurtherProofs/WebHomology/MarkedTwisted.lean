/-
Marked bundles are twisted where the stabiliser in a chart has order two.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.HopfWeb
import Canon.Lemmas.FurtherProofs.TightWeb.Assembly
import Canon.Lemmas.FurtherProofs.WebHomology.GluedMarks
import Canon.Lemmas.FurtherProofs.WebHomology.OfficialBifold

/-!
# Marked bundles in the charts of a bifold

A Hopf link is added to a web in a ball, and a bifold has the angle `π` along both.  A bundle which
is twisted along the edges of the web and marked on the ball is twisted at all points of the charts
with a stabiliser of order two, since the stabilisers at the vertices are larger.

## Main results

* `FurtherProofs.WebHomology.IsHopfBall.vertices_subset`: the Hopf link has no vertices.
* `FurtherProofs.WebHomology.IsBifold.not_isDoubleAt`: the local groups at the vertices.
* `FurtherProofs.WebHomology.isTwistedAt_of_stabiliser`: the bundle is twisted.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric
open InstantonWeb hiding Space

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.Official Orbifold.OrbifoldSpace TightWeb

section Web

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] {K V : Set N}

/-- **A Hopf link** in a ball off a web has no vertices of the two. -/
theorem IsHopfBall.vertices_subset [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}
    {φ : OpenPartialHomeomorph N Space} (hφ : IsHopfBall o K φ)
    (h : IsWeb (K ∪ φ.symm '' hopfLink 1) V) : V ⊆ K := fun v hv => by
  by_contra hvK
  obtain ⟨u, hu, huv⟩ := (h.vertices_subset hv).resolve_left hvK
  obtain ⟨b, hb, rfl⟩ := h.exists_coneChart v hv
  have h1 {x : Space} (hx : x ∈ hopfLink 1) : x ∈ ball 0 1 :=
    mem_ball_zero_iff.2 ((norm_lt_of_mem_hopfLink hx).trans (by norm_num))
  have h2 {x : Space} (hx : x ∈ hopfLink 1) : φ (φ.symm x) = x :=
    φ.right_inv (hφ.closedBall_subset (ball_subset_closedBall (h1 hx)))
  obtain ⟨ψ, hψ, -, -, -, h3⟩ := (GaugeAnalysis.WebAtlas.hopfWeb one_pos).smooth_edge u
    ⟨hu, notMem_empty u⟩
  have h4 : b 0 ∈ φ.source ∩ φ ⁻¹' (ball 0 1 ∩ ψ.source) := by
    rw [← huv]
    refine ⟨φ.map_target (hφ.closedBall_subset (ball_subset_closedBall (h1 hu))), ?_⟩
    rw [mem_preimage, h2 hu]
    exact ⟨h1 hu, hψ⟩
  refine hb.not_eventually_line (e := φ.trans ψ) ⟨h4.1, h4.2.2⟩ ?_
  filter_upwards [(φ.isOpen_inter_preimage (isOpen_ball.inter ψ.open_source)).mem_nhds h4] with
    y hy hyS
  refine (h3 (φ y) hy.2.2).1 ?_
  obtain ⟨w, hw, rfl⟩ := hyS.resolve_left (hφ.disjoint.notMem_of_mem_left
    ⟨φ y, ball_subset_closedBall hy.2.1, φ.left_inv hy.1⟩)
  rwa [h2 hw]

/-- **The local groups at the vertices** have more than two elements. -/
theorem IsBifold.not_isDoubleAt [OrbifoldSpace (𝓡 3) N] (h : IsBifold K V) {y : Cover (𝓡 3) N}
    (hy : proj y ∈ V) : ¬ IsDoubleAt (𝓡 3) y := by
  rintro ⟨W, hW, h1⟩
  obtain ⟨f, b, rfl, hf, -, hp⟩ := h.exists_vertex hy
  obtain ⟨D, hD, hfD⟩ := hf.exists_injOn
  -- three sign changes of a point near the vertex, each of which keeps one coordinate
  let s (k l : Fin 3) : ℤˣ := if l = k then 1 else -1
  let c (k : Fin 3) (t : ℝ) : Space := signAct (s k) (WithLp.toLp 2 fun _ => t)
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k, c k t ∈ D ∧ f (c k t) ∈ W ∧
      proj (f (c k t)) = b (vertexMap (c k t)) := by
    refine eventually_all.2 fun k => ?_
    have h3 : Tendsto (c k) (𝓝 0) (𝓝 0) := by
      have h4 : Continuous (c k) := (GaugeAnalysis.continuous_signAct (s k)).comp (by fun_prop)
      convert h4.tendsto 0
      ext l
      simp [c]
    exact h3.eventually (.and hD ((hf.contMDiffAt.continuousAt.eventually hW).and hp))
  obtain ⟨t, ht, ht0⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have h3 (k : Fin 3) : vertexMap (c k t) = vertexMap (WithLp.toLp 2 fun _ => t) :=
    ((vertexMap_eq_iff _ _).2 ⟨s k, ⟨by simp, by revert k; decide⟩, rfl⟩).symm
  have h4 : (univ : Set (Fin 3)).encard ≤ (W ∩ proj ⁻¹' {proj (f (c 0 t))}).encard := by
    refine encard_le_encard_of_injOn (f := fun k => f (c k t)) (fun k _ => ⟨(ht k).2.1, ?_⟩)
      fun k _ l _ e => ?_
    · exact (ht k).2.2.trans ((congrArg b ((h3 k).trans (h3 0).symm)).trans (ht 0).2.2.symm)
    · have h5 := congrArg (fun v : Space => v k) (hfD (ht k).1 (ht l).1 e)
      by_contra hkl
      exact ht0 (by simpa [c, s, hkl, self_eq_neg] using h5)
  have h5 := h4.trans (h1 _ (ht 0).2.1)
  rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h5
  exact absurd h5 (by decide)

end Web

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space M] [T2Space M]

/-- Where only one sign change keeps a point of a chart, the local group has order at most two. -/
private theorem isDoubleAt_of_stabiliser [LindelofSpace M] {S : Set M}
    {A : BifoldAtlas 3 (𝓡 3) M S} {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)
    {s : Fin 3 → ℤˣ} (hs : ∀ s' ∈ signGroup (A.axes i), signAct s' x = x → s' = 1 ∨ s' = s)
    {y : Over A} (hy : (proj y : Bifold A) = A.chart i x) : IsDoubleAt (𝓡 3) y := by
  obtain ⟨f, rfl, hf, hp⟩ := exists_lift_over hx hy.symm
  -- near the point the coordinates which are not zero keep their signs
  have h1 : ∀ᶠ v in 𝓝 x, ∀ k, x k ≠ 0 → 0 < v k * x k := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : x k = 0
    · exact .of_forall fun v h => absurd hk h
    · have h1 : ContinuousAt (fun v : Coord 3 => v k * x k) x := by fun_prop
      exact (h1.eventually (lt_mem_nhds (mul_self_pos.2 hk))).mono fun v hv _ => hv
  refine ⟨_, hf.map_nhds_eq' ▸ image_mem_map
    (h1.and (((A.isOpen_domain i).eventually_mem hx).and hp)), ?_⟩
  rintro _ ⟨v, ⟨hv, hvd, hvp⟩, rfl⟩
  refine (encard_le_encard (t := {f v, f (signAct s v)}) ?_).trans
    ((encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num))
  rintro _ ⟨⟨w, ⟨hw, hwd, hwp⟩, rfl⟩, hvw⟩
  obtain ⟨s', hs', rfl⟩ := (A.chart_eq_iff i v hvd w hwd).1 (hvp.symm.trans (hvw.symm.trans hwp))
  obtain rfl | rfl := hs s' hs' (by
    ext k
    by_cases hk : x k = 0
    · simp [hk]
    · have h2 := hv k hk
      have h3 := hw k hk
      obtain h4 | h4 := Int.units_eq_one_or (s' k)
      · simp [h4]
      · simp [h4] at h3
        linarith)
  exacts [.inl (congrArg f (FlatModel.signAct_one v)), .inr rfl]

variable [CompactSpace M] {S K V : Set M} {A : BifoldAtlas 3 (𝓡 3) M S}
  {T : MetricFrame (𝓡 3) (Bifold A) 3} {F : QuaternionBundle T} [ChartedSpace Space (Bifold A)]
  [IsManifold (𝓡 3) ∞ (Bifold A)] {φ : OpenPartialHomeomorph (Bifold A) Space}
  {o : Manifold.Orientation (𝓡 3) (Bifold A)}

/-- **The bundle is twisted** where the stabiliser has order two.  The charts in which the bifold is
an orbifold of the web may be others than those of the bifold atlas. -/
theorem isTwistedAt_of_stabiliser (hφ : IsHopfBall o K φ) (hS : S = K ∪ φ.symm '' hopfLink 1)
    (hK : IsWeb (N := Bifold A) S V) (hB : IsBifold (N := Bifold A) S V)
    (ht : ∀ x ∈ K \ V, F.toMetricBundle.IsTwistedAt x) (hm : IsMarked (N := Bifold A) F φ)
    {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) {s : Fin 3 → ℤˣ}
    (hs : s ∈ signGroup (A.axes i)) (hs1 : s ≠ 1) (hsx : signAct s x = x)
    (hs' : ∀ s' ∈ signGroup (A.axes i), signAct s' x = x → s' = 1 ∨ s' = s) :
    F.toMetricBundle.IsTwistedAt (A.chart i x) := by
  have hp := (A.chart_mem_iff i x hx).2 fun hf => hs1 (hf s hs hsx)
  obtain hp | hp := hS.subset hp
  · refine ht _ ⟨hp, fun hpV => ?_⟩
    have hy := proj_lift (I := 𝓡 3) (X := Bifold A) (A.chart i x)
    exact hB.not_isDoubleAt (hy.symm ▸ hpV) (isDoubleAt_of_stabiliser hx hs' hy)
  · exact hm.isTwistedAt hφ (hφ.vertices_subset ((congrArg (IsWeb (N := Bifold A) · V) hS).mp hK))
      ((congrArg (IsBifold (N := Bifold A) · V) hS).mp hB) hp

end FurtherProofs.WebHomology
