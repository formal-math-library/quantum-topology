/-
The smooth part of a cone manifold with its path metric.
-/
import Canon.Hyperbolic.ConeManifold
import Canon.Lemmas.Hyperbolic.Branched.Volume
import Canon.Lemmas.Hyperbolic.LinkStructure.SmoothPart

/-!
# The smooth part as a hyperbolic manifold

With the infimum of the lengths of its paths as distance the smooth part of a cone manifold is a
hyperbolic manifold with the volume of the cone manifold.  The completion by some components of the
singular set is the cone manifold.

## Main results

* `Hyperbolic.Branched.LiftedSpace.isConeManifold`, `edist_eq_iInf`, `hausdorffVolume_eq`.
* `Hyperbolic.Branched.exists_pathMetric`.
-/

open Set Metric Filter Topology unitInterval Hyperbolic.ConeModel
open UniformSpace (Completion)
open scoped ENNReal

noncomputable section

namespace Hyperbolic.Branched

namespace LiftedSpace

variable {M Y : Type*} [TopologicalSpace M] [MetricSpace Y] {ι : M → Y} {h : IsLiftCover ι}
  (hinj : Function.Injective ι)
include hinj

/-- The inclusion is isometric near every point. -/
theorem exists_image_ball (x : LiftedSpace h) : ∃ r > 0,
    (∀ p ∈ ball x r, ∀ q ∈ ball x r, dist (base p) (base q) = dist p q) ∧
      ∀ s ≤ r, base '' ball x s = ball (base x) s := by
  obtain ⟨r, hr, hd⟩ := exists_liftEDist_eq_of_mem_range h hinj (mem_range_self x)
  obtain ⟨r', hr', hsub⟩ := Metric.isOpen_iff.1 h.isOpen_range _ (mem_range_self x)
  have hle : ∀ p q : LiftedSpace h, dist (base p) (base q) ≤ dist p q := fun p q => by
    have := lipschitz_base.dist_le_mul p q
    rwa [NNReal.coe_one, one_mul] at this
  have heq : ∀ p q : LiftedSpace h, base p ∈ ball (base x) r → base q ∈ ball (base x) r →
      dist (base p) (base q) = dist p q := fun p q hp hq => by
    rw [dist_edist, dist_edist, edist_eq]
    exact congrArg _ (hd p q hp hq).symm
  refine ⟨min r r', lt_min hr hr', fun p hp q hq => heq p q ?_ ?_, fun s hs => ?_⟩
  · exact (hle p x).trans_lt ((mem_ball.1 hp).trans_le (min_le_left _ _))
  · exact (hle q x).trans_lt ((mem_ball.1 hq).trans_le (min_le_left _ _))
  · refine Subset.antisymm (image_subset_iff.2 fun p hp => (hle p x).trans_lt hp) fun y hy => ?_
    obtain ⟨p, rfl⟩ := hsub (ball_subset_ball (hs.trans (min_le_right _ _)) hy)
    have hp : base (h := h) p ∈ ball (base x) r :=
      ball_subset_ball (hs.trans (min_le_left _ _)) hy
    exact ⟨p, (heq p x hp (mem_ball_self hr)).symm.trans_lt hy, rfl⟩

/-- The smooth part is a hyperbolic manifold. -/
theorem isConeManifold : IsConeManifold (LiftedSpace h) ∅ 0 := by
  refine ⟨fun x _ => ?_, fun x hx => hx.elim⟩
  obtain ⟨r, hr, hd, himg⟩ := exists_image_ball (h := h) hinj x
  obtain ⟨ε, hε, f, hf, hfi⟩ : HasSmoothChart Y (base x) := h.smooth x
  have hmem : ∀ p ∈ ball x (min r ε), base p ∈ ball (base x) (min r ε) := fun p hp =>
    (himg _ (min_le_left _ _)).subset (mem_image_of_mem _ hp)
  refine ⟨min r ε, lt_min hr hε, fun p => f (base p), fun p hp q hq => ?_, ?_⟩
  · rw [hf _ (ball_subset_ball (min_le_right _ _) (hmem p hp)) _
      (ball_subset_ball (min_le_right _ _) (hmem q hq))]
    exact hd p (ball_subset_ball (min_le_left _ _) hp) q (ball_subset_ball (min_le_left _ _) hq)
  · rw [← image_image f base, himg _ (min_le_left _ _)]
    refine Subset.antisymm (image_subset_iff.2 fun y hy => ?_) fun q hq => ?_
    · exact (hf _ (ball_subset_ball (min_le_right _ _) hy) _ (mem_ball_self hε)).trans_lt hy
    · obtain ⟨y, hy, rfl⟩ := hfi.superset (ball_subset_ball (min_le_right _ _) hq)
      exact ⟨y, (hf _ hy _ (mem_ball_self hε)).symm.trans_lt hq, rfl⟩

/-- The distance in the smooth part is the infimum of the lengths of its paths. -/
theorem edist_eq_iInf (x y : LiftedSpace h) :
    edist x y = ⨅ γ : Path x y, eVariationOn γ univ := by
  rw [edist_eq]
  show ⨅ γ : Path x y, eVariationOn (fun t => base (γ t)) univ = _
  refine iInf_congr fun γ => ?_
  have hU : ∀ t, ∃ U ∈ 𝓝 t, ∀ s ∈ U, ∀ s' ∈ U, edist (base (γ s)) (base (γ s')) =
      edist (γ s) (γ s') := fun t => by
    obtain ⟨r, hr, hd, -⟩ := exists_image_ball (h := h) hinj (γ t)
    refine ⟨γ ⁻¹' ball (γ t) r, γ.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr),
      fun s hs s' hs' => ?_⟩
    rw [edist_dist, edist_dist, hd _ hs _ hs']
  refine le_antisymm (eVariationOn_univ_le_of_eventually_edist_le fun t => ?_)
    (eVariationOn_univ_le_of_eventually_edist_le fun t => ?_)
  · obtain ⟨U, hU, hd⟩ := hU t
    exact ⟨U, hU, fun s hs s' hs' => (hd s hs s' hs').le⟩
  · obtain ⟨U, hU, hd⟩ := hU t
    exact ⟨U, hU, fun s hs s' hs' => (hd s hs s' hs').ge⟩

omit hinj

/-- The smooth part has the volume of the cone manifold. -/
theorem hausdorffVolume_eq [SecondCountableTopology Y] (hι : IsOpenEmbedding ι) {α : Y → ℝ}
    (hc : ∀ y ∈ (range ι)ᶜ, HasConeChart Y (range ι)ᶜ (α y) y) :
    hausdorffVolume 3 (LiftedSpace h) = hausdorffVolume 3 Y := by
  have : SecondCountableTopology (LiftedSpace h) := hι.isEmbedding.secondCountableTopology
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let _ : MeasurableSpace (LiftedSpace h) := borel _
  have : BorelSpace (LiftedSpace h) := ⟨rfl⟩
  refine le_antisymm (hausdorffVolume_le_of_injOn (U := univ) base hι.injective.injOn
    (fun x _ => ?_) (by simp)) ?_
  · obtain ⟨r, hr, hd, himg⟩ := exists_image_ball (h := h) hι.injective x
    exact ⟨r, hr, subset_univ _, hd, himg r le_rfl⟩
  · rcases isEmpty_or_nonempty M with hM | hM
    · have hS : (range ι)ᶜ = univ := by rw [range_eq_empty, compl_empty]
      have := measure_sing_eq_zero hc
      rw [hS, ← Hyperbolic.hausdorffVolume_eq] at this
      exact this.trans_le zero_le
    have : Nonempty (LiftedSpace h) := hM
    have hinj : Function.Injective (base : LiftedSpace h → Y) := hι.injective
    let g : Y → LiftedSpace h := Function.invFun base
    have hg : ∀ x : LiftedSpace h, g (base x) = x := Function.leftInverse_invFun hinj
    refine hausdorffVolume_le_of_injOn (U := range (base : LiftedSpace h → Y)) g ?_ ?_
      (measure_sing_eq_zero hc)
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
      rw [hg, hg] at e
      rw [e]
    · rintro _ ⟨x, rfl⟩
      obtain ⟨r, hr, hd, himg⟩ := exists_image_ball (h := h) hι.injective x
      refine ⟨r, hr, (himg r le_rfl).superset.trans (image_subset_range _ _), ?_, ?_⟩
      · rw [← himg r le_rfl]
        rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
        rw [hg, hg, hd p hp q hq]
      · rw [← himg r le_rfl, image_image, hg]
        simp only [hg, image_id']

end LiftedSpace

/-- **The smooth part of a cone manifold.** Let the space `N` without a part `K` of the closed set
`L` be a complete cone manifold `Y` with singular set `L \ K`.  The path metric makes `N \ L` a
hyperbolic manifold with the volume of `Y`.  It agrees with `Y` near each point of `Y`, and its
completion is `N \ K`. -/
theorem exists_pathMetric {N : Type*} [TopologicalSpace N] {L K : Set N} (hL : IsClosed L)
    (hKL : K ⊆ L) [PathConnectedSpace ↥Lᶜ] {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] (e : ↥Kᶜ ≃ₜ Y) {α : Y → ℝ}
    (hY : IsConeManifold Y (e '' {u | (u : N) ∈ L}) α) :
    ∃ m : MetricSpace ↥Lᶜ, m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
      (letI := m; IsConeManifold ↥Lᶜ ∅ 0 ∧ ∀ x y : ↥Lᶜ, edist x y =
        ⨅ γ : @Path _ m.toUniformSpace.toTopologicalSpace x y, eVariationOn γ univ) ∧
      (∃ m' : MetricSpace ↥Kᶜ, m'.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
        @CompleteSpace _ m'.toUniformSpace ∧
        ∀ (x x' : ↥Kᶜ) (h : (x : N) ∈ Lᶜ) (h' : (x' : N) ∈ Lᶜ),
          m'.dist x x' = m.dist ⟨x, h⟩ ⟨x', h'⟩) ∧
      @hausdorffVolume 3 _ m.toEMetricSpace = hausdorffVolume 3 Y ∧
      ∀ z : Y, ∃ r > 0, ∀ (x x' : ↥Lᶜ) (u u' : ↥Kᶜ), (u : N) = x → (u' : N) = x' →
        e u ∈ ball z r → e u' ∈ ball z r → m.dist x x' = dist (e u) (e u') := by
  set S := e '' {u | (u : N) ∈ L}
  set ι : ↥Lᶜ → Y := fun x => e (inclusion (compl_subset_compl.2 hKL) x)
  have hι : IsOpenEmbedding ι := e.isOpenEmbedding.comp
    (IsOpenEmbedding.inclusion _ (hL.isOpen_compl.preimage continuous_subtype_val))
  have hr : range ι = Sᶜ := by
    ext z
    obtain ⟨u, rfl⟩ := e.surjective z
    refine ⟨?_, fun hz => ⟨⟨u, fun h => hz ⟨u, h, rfl⟩⟩, rfl⟩⟩
    rintro ⟨x, hx⟩ ⟨v, hv, hvu⟩
    obtain rfl : v = inclusion _ x := e.injective (hvu.trans hx.symm)
    exact x.2 hv
  have hs : ∀ x, HasSmoothChart Y (ι x) := fun x =>
    hY.1 _ fun h => (hr.subset (mem_range_self x)) h
  have hC : ∀ y ∈ S, HasConeChart Y S (α y) y := fun y hy => (hY.2 y hy).2
  have h := isLiftCover_of_isOpenEmbedding hι hs
  have hax : ∀ y ∈ S, Nonempty (AxisChart Y S y) := fun y hy =>
    let ⟨C, _⟩ := exists_axisChart (hY.2 y hy).1 hy (hC y hy)
    ⟨C⟩
  have hloc : ∀ y : Y, ∃ r > 0, ∀ p q : ↥Lᶜ, ι p ∈ ball y r → ι q ∈ ball y r →
      liftEDist ι p q = edist (ι p) (ι q) := fun y => by
    by_cases hy : y ∈ S
    · obtain ⟨C⟩ := hax y hy
      exact ⟨C.radius, C.radius_pos, exists_liftEDist_eq_of_axisChart hι hr C⟩
    · exact exists_liftEDist_eq_of_mem_range h hι.injective (hr.superset hy)
  have hdense : DenseRange ι := fun y => by
    by_cases hy : y ∈ S
    · obtain ⟨C⟩ := hax y hy
      refine Metric.mem_closure_iff.2 fun r hr0 => ?_
      obtain ⟨x, hx, hxy⟩ := exists_mem_ball_of_axisChart C hr0
      exact ⟨x, hr.superset hx, (dist_comm _ _).trans_lt hxy⟩
    · exact subset_closure (hr.superset hy)
  let f : ↥Kᶜ ≃ₜ Completion (LiftedSpace h) :=
    e.trans (LiftedSpace.completionHomeomorph hloc hdense).symm
  refine ⟨inferInstanceAs (MetricSpace (LiftedSpace h)), rfl,
    ⟨LiftedSpace.isConeManifold (h := h) hι.injective, LiftedSpace.edist_eq_iInf hι.injective⟩,
    ⟨f.isEmbedding.comapMetricSpace f, rfl, ?_, ?_⟩, ?_, ?_⟩
  · let _ : MetricSpace ↥Kᶜ := f.isEmbedding.comapMetricSpace f
    exact (IsometryEquiv.mk f.toEquiv fun _ _ => rfl).completeSpace
  · intro x x' hx hx'
    let c : LiftedSpace h → Completion (LiftedSpace h) := (↑)
    have hf : ∀ (u : ↥Kᶜ) (hu : (u : N) ∈ Lᶜ), f u = c (⟨u, hu⟩ : ↥Lᶜ) := fun u hu =>
      (LiftedSpace.completionHomeomorph hloc hdense).symm_apply_eq.2
        (LiftedSpace.proj_coe (h := h) (⟨u, hu⟩ : ↥Lᶜ)).symm
    exact (congrArg₂ dist (hf x hx) (hf x' hx')).trans (Completion.dist_eq _ _)
  · exact LiftedSpace.hausdorffVolume_eq hι (α := α) (by rw [hr, compl_compl]; exact hC)
  · intro z
    obtain ⟨r, hr0, hd⟩ := hloc z
    refine ⟨r, hr0, fun x x' u u' hu hu' hz hz' => ?_⟩
    have hx : ι x = e u := congrArg e (Subtype.ext hu.symm)
    have hx' : ι x' = e u' := congrArg e (Subtype.ext hu'.symm)
    show (liftEDist ι x x').toReal = _
    rw [hd x x' (hx ▸ hz) (hx' ▸ hz'), hx, hx', dist_edist]

end Hyperbolic.Branched
