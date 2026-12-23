/-
Maps carried over surgeries on circles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.ExchangeComm
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyTubes
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Steps

/-!
# Maps carried over surgeries on circles

A map of a closed four-manifold is deformed in a circle tube, off its core, to one which near the
core depends only on the direction in the normal space.  The end of the deformation is a map of the
surgered manifold, which has the old values off the tube.

## Main definitions

* `HandleCalculus.Gompf.IsCoreHomotopy`: the deformations in a tube.

## Main results

* `HandleCalculus.Gompf.exists_carriedHomotopy`: the deformation off the core and its end.
* `HandleCalculus.Gompf.exists_carriedMap`: the map of the surgered manifold.
-/

open Set Function Topology Metric Filter
open HandleCalculus.Wall FurtherTheorems.StableTheory
open Manifold.CircleSurgery (circleVector norm_circleVector)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Gompf

variable {Z M : ClosedFour} {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier} {Y : Type*} [TopologicalSpace Y]

/-- The map `f` of the model of a circle tube is deformed off the core by `H`, which is fixed off
the unit ball, to a map which near the core has the value `ψ s` in the direction `s`. -/
structure IsCoreHomotopy (f : CircleModel → Y) (H : I × CircleModel → Y)
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y) : Prop where
  continuous : Continuous ψ
  continuousOn : ContinuousOn H {q | q.2.1 ≠ 0}
  apply_zero : ∀ p, H (0, p) = f p
  apply_of_one_le : ∀ t p, 1 ≤ ‖p.1‖ → H (t, p) = f p
  apply_one : ∀ a θ, a ≠ 0 → ‖a‖ ≤ 1 / 2 → H (1, (a, θ)) = ψ (Schoenflies.sphereRetraction 2 a)

/-- The thick part of a circle tube is closed. -/
private theorem isClosed_thick (hT : IsCircleTube Z T) :
    IsClosed (T '' (closedBall 0 1 ×ˢ univ)) :=
  (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).prod isCompact_univ).image
    hT.isOpenEmbedding.continuous).isClosed

/-- **The deformation off the circle**: it is the given one in the tube and fixed off the tube, and
its end is a map of the surgered manifold. -/
theorem exists_carriedHomotopy (e : IsExchange Z M T F h) (f : C(Z.carrier, Y))
    {H : I × CircleModel → Y} {ψ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y}
    (hH : IsCoreHomotopy (f ∘ T) H ψ) :
    ∃ K : I × Z.carrier → Y, (∀ q, q.2 ∉ circleCore T → ContinuousAt K q) ∧
      (∀ z, K (0, z) = f z) ∧ (∀ t p, K (t, T p) = H (t, p)) ∧
      (∀ t z, z ∉ T '' (ball 0 1 ×ˢ univ) → K (t, z) = f z) ∧
      ∃ g : C(M.carrier, Y), (∀ z ∉ circleCore T, g (h z) = K (1, z)) ∧
        ∀ s w, ‖w‖ ≤ 1 / 2 → g (F (s, w)) = ψ s := by
  classical
  have hT := e.circleTube
  have hF := e.sphereTube
  have hthick : T '' (ball 0 1 ×ˢ univ) ⊆ T '' (closedBall 0 1 ×ˢ univ) :=
    image_mono (prod_mono ball_subset_closedBall subset_rfl)
  -- the deformation of the map off the core
  let K : I × Z.carrier → Y := fun q => if hp : q.2 ∈ range T then H (q.1, hp.choose) else f q.2
  have hKT : ∀ t p, K (t, T p) = H (t, p) := fun t p => by
    have hp : T p ∈ range T := mem_range_self _
    exact (dif_pos hp).trans (congrArg (fun q => H (t, q)) (hT.injective hp.choose_spec))
  have hKf : ∀ t z, z ∉ T '' (ball 0 1 ×ˢ univ) → K (t, z) = f z := fun t z hz => by
    by_cases hp : z ∈ range T
    · obtain ⟨p, rfl⟩ := hp
      rw [hKT]
      exact hH.apply_of_one_le t p (not_lt.1 fun h1 => hz ⟨p, ⟨by simpa using h1, trivial⟩, rfl⟩)
    · exact dif_neg hp
  have hKc : ∀ q : I × Z.carrier, q.2 ∉ circleCore T → ContinuousAt K q := fun ⟨t, z⟩ hz => by
    by_cases hp : z ∈ range T
    · obtain ⟨p, rfl⟩ := hp
      have h0 : p.1 ≠ 0 := fun h0 => hz (hT.mem_core_iff.2 h0)
      refine ((IsOpenEmbedding.id.prodMap hT.isOpenEmbedding).continuousAt_iff (x := (t, p))).1 ?_
      refine (hH.continuousOn.continuousAt (x := (t, p)) ((isOpen_ne.preimage
        (continuous_fst.comp continuous_snd)).mem_nhds h0)).congr ?_
      exact Eventually.of_forall fun q => (hKT q.1 q.2).symm
    · refine ((f.continuous.comp continuous_snd).continuousAt).congr ?_
      filter_upwards [((isClosed_thick hT).isOpen_compl.preimage continuous_snd).mem_nhds
        (x := (t, z)) fun hc => hp (image_subset_range _ _ hc)] with q hq
      exact (hKf q.1 q.2 fun hc => hq (hthick hc)).symm
  -- its end as a map of the surgered manifold
  have hex : ∀ y : M.carrier, ∃ v : Y, (∀ s, F (s, 0) = y → v = ψ s) ∧
      ∀ z ∉ circleCore T, h z = y → v = K (1, z) := fun y => by
    by_cases hy : y ∈ sphereCore F
    · obtain ⟨⟨s, w⟩, rfl : w = 0, rfl⟩ := hy
      exact ⟨ψ s, fun s' hs => congrArg (fun q : SphereModel => ψ q.1) (hF.injective hs).symm,
        fun z hz hzy => absurd ⟨(s, 0), rfl, hzy.symm⟩ (e.apply_notMem hz)⟩
    · obtain ⟨z, hz, rfl⟩ := e.exists_apply_eq hy
      exact ⟨K (1, z), fun s hs => absurd ⟨(s, 0), rfl, hs⟩ hy, fun z' hz' hzz => by
        rw [e.injOn hz' hz hzz]⟩
  choose g hg0 hgK using hex
  have hgh : ∀ z ∉ circleCore T, g (h z) = K (1, z) := fun z hz => hgK _ z hz rfl
  have hgT : ∀ p, p.1 ≠ 0 → g (h (T p)) = H (1, p) := fun p hp =>
    (hgh _ (mt hT.mem_core_iff.1 hp)).trans (hKT 1 p)
  have hgF : ∀ s w, ‖w‖ ≤ 1 / 2 → g (F (s, w)) = ψ s := fun s w hw => by
    by_cases hw0 : w = 0
    · exact hw0 ▸ hg0 _ s rfl
    · obtain ⟨a, ha, θ, haθ⟩ := exists_meridian_coords (q := (s, w)) hw0
      have h1 : ‖a‖ • circleVector θ = w := congrArg Prod.snd haθ
      have h2 : ‖a‖ = ‖w‖ := by simp [← h1, norm_smul, norm_circleVector]
      rw [← haθ, ← e.map_tube a ha θ, hgT (a, θ) ha, hH.apply_one a θ ha (h2 ▸ hw)]
      exact congrArg (fun q : SphereModel => ψ q.1) haθ
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ sphereCore F
    · obtain ⟨⟨s, w⟩, rfl : w = 0, rfl⟩ := hy
      refine (hF.isOpenEmbedding.continuousAt_iff (f := F) (g := g) (x := (s, 0))).1 ?_
      refine (hH.continuous.comp continuous_fst).continuousAt.congr ?_
      filter_upwards [(continuous_norm.comp continuous_snd).continuousAt.eventually_lt
        continuousAt_const (show ‖((s, 0) : SphereModel).2‖ < 1 / 2 by simp)] with q hq
      exact (hgF q.1 q.2 (le_of_lt hq)).symm
    · obtain ⟨z, hz, rfl⟩ := e.exists_apply_eq hy
      rw [ContinuousAt, ← (e.isLocalDiffeomorphAt z hz).map_nhds_eq', tendsto_map'_iff, hgh z hz]
      have h1 : ContinuousAt (fun z => K (1, z)) z :=
        (hKc (1, z) hz).comp (Continuous.prodMk_right 1).continuousAt
      exact h1.congr' (eventually_of_mem (hT.isClosed_core.isOpen_compl.mem_nhds hz)
        fun w hw => (hgh w hw).symm)
  refine ⟨K, hKc, fun z => ?_, hKT, hKf, ⟨g, hgc⟩, hgh, hgF⟩
  by_cases hp : z ∈ range T
  · obtain ⟨p, rfl⟩ := hp
    exact (hKT 0 p).trans (hH.apply_zero p)
  · exact dif_neg hp

/-- **The map of the surgered manifold**, homotopic to the given one off the circle. -/
theorem exists_carriedMap (e : IsExchange Z M T F h) (f : C(Z.carrier, Y)) {H : I × CircleModel → Y}
    {ψ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y} (hH : IsCoreHomotopy (f ∘ T) H ψ) :
    ∃ g : C(M.carrier, Y), (∀ p, p.1 ≠ 0 → g (h (T p)) = H (1, p)) ∧
      (∀ s w, ‖w‖ ≤ 1 / 2 → g (F (s, w)) = ψ s) ∧
      (∀ z, z ∉ T '' (ball 0 1 ×ˢ univ) → g (h z) = f z) ∧
      AgreeOff ⟨Z, f⟩ ⟨M, g⟩ h (circleCore T) := by
  obtain ⟨K, hKc, hK0, hKT, hKf, g, hgK, hgF⟩ := exists_carriedHomotopy e f hH
  refine ⟨g, fun p hp => (hgK _ (mt e.circleTube.mem_core_iff.1 hp)).trans (hKT 1 p), hgF,
    fun z hz => (hgK z fun hc => hz ?_).trans (hKf 1 z hz), K,
    fun q hq => (hKc q hq).continuousWithinAt, fun z _ => hK0 z, fun z hz => (hgK z hz).symm⟩
  obtain ⟨p, hp, rfl⟩ := hc
  exact ⟨p, ⟨by simp [show p.1 = 0 from hp], trivial⟩, rfl⟩

end HandleCalculus.Gompf

end
