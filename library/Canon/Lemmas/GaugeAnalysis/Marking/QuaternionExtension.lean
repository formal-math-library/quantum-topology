/-
Quaternions over rotations extend across submanifolds of codimension two.
-/
import Canon.Lemmas.FactorizationHomology.PuncturedConnected
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo
import Canon.Lemmas.GaugeAnalysis.Marking.SpinSection
import Mathlib.Topology.ExtendFrom

/-!
# Quaternions over rotations extend across submanifolds of codimension two

A submanifold of codimension two does not separate the small neighbourhoods of its points.  So a
continuous choice of unit quaternions over a continuous family of rotations extends across it.

## Main results

* `GaugeAnalysis.Marking.exists_isPreconnected_sdiff_of_chart`: the complement is locally connected.
* `GaugeAnalysis.Marking.exists_continuousOn_extension`: quaternions over rotations extend.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Module InstantonWeb
open FarTopology.Excision (CircleModel.eq_or_neg_of_lifts)
open FarTopology.Excision.ParallelFrame (unit_mul_star lifts_mul)

noncomputable section

namespace GaugeAnalysis.Marking

variable {X : Type*} [TopologicalSpace X] {w O V : Set X} {m : X}

/-- In a chart in which `w` is the kernel of a linear map onto a plane there are arbitrarily small
neighbourhoods of a point of `w` which `w` does not separate. -/
theorem exists_isPreconnected_sdiff_of_chart {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [AddCommGroup G] [Module ℝ G] (hG : finrank ℝ G = 2)
    (φ : OpenPartialHomeomorph X F) (hm : m ∈ φ.source) {l : F →ₗ[ℝ] G}
    (hl : Function.Surjective l) (hw : ∀ z ∈ φ.source, z ∈ w ↔ l (φ z) = 0) (hmw : m ∈ w)
    (hV : V ∈ 𝓝 m) : ∃ N ∈ 𝓝 m, N ⊆ V ∧ IsPreconnected (N \ w) ∧ (N \ w).Nonempty := by
  obtain ⟨k, -, e, he⟩ := exists_lastTwo hl hG
  let ψ := φ.trans e.toHomeomorph.toOpenPartialHomeomorph
  have hψ : m ∈ ψ.source := by simpa [ψ] using hm
  have hψw : ∀ z ∈ ψ.source, z ∈ w ↔ (ψ z).2 = 0 := fun z hz =>
    (hw z (by simpa [ψ] using hz)).trans (he _).symm
  have h0 : (ψ m).2 = 0 := (hψw m hψ).1 hmw
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (ψ.open_target.mem_nhds (ψ.map_source hψ))
    (ψ.symm.continuousAt (ψ.map_source hψ) |>.preimage_mem_nhds
      (show V ∈ 𝓝 (ψ.symm (ψ m)) by rwa [ψ.left_inv hψ])))
  have hN : (ψ.symm '' Metric.ball (ψ m) r) \ w =
      ψ.symm '' (Metric.ball (ψ m).1 r ×ˢ (Metric.ball 0 r \ {0})) := by
    ext z
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hz⟩
      rw [hψw _ (ψ.map_target (hrt hp).1), ψ.right_inv (hrt hp).1] at hz
      rw [← ball_prod_same, h0] at hp
      exact ⟨p, ⟨hp.1, hp.2, hz⟩, rfl⟩
    · rintro ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
      have hp : p ∈ Metric.ball (ψ m) r := by
        rw [← ball_prod_same, h0]
        exact ⟨hp1, hp2⟩
      refine ⟨⟨p, hp, rfl⟩, fun hz => hp3 ?_⟩
      rwa [hψw _ (ψ.map_target (hrt hp).1), ψ.right_inv (hrt hp).1] at hz
  refine ⟨ψ.symm '' Metric.ball (ψ m) r, ?_, image_subset_iff.2 fun p hp => (hrt hp).2, ?_, ?_⟩
  · exact (ψ.isOpen_image_symm_of_subset_target Metric.isOpen_ball fun p hp => (hrt hp).1).mem_nhds
      ⟨ψ m, Metric.mem_ball_self hr, ψ.left_inv hψ⟩
  · rw [hN]
    refine (((convex_ball _ _).isPreconnected).prod
      (Metric.isPreconnected_ball_diff_center (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        norm_num) _ _)).image _
      (ψ.continuousOn_symm.mono fun p hp => (hrt ?_).1)
    rw [← ball_prod_same, h0]
    exact ⟨hp.1, hp.2.1⟩
  · rw [hN]
    refine Nonempty.image _ ⟨((ψ m).1, EuclideanSpace.single 0 (r / 2)),
      Metric.mem_ball_self hr, ?_, ?_⟩
    · simp [abs_of_pos hr, hr]
    · simp [hr.ne']

/-- **Quaternions over rotations extend** across a set which does not separate small neighbourhoods
of its points. -/
theorem exists_continuousOn_extension (hO : IsOpen O) (hOw : IsOpen (O \ w))
    (hw : ∀ m ∈ O ∩ w, ∀ V ∈ 𝓝 m, ∃ N ∈ 𝓝 m, N ⊆ V ∧ IsPreconnected (N \ w) ∧ (N \ w).Nonempty)
    {f : X → End3} (hf : ContinuousOn f O) (hr : ∀ x ∈ O, IsRotation (f x)) {g : X → ℍ[ℝ]}
    (hg : ContinuousOn g (O \ w)) (hl : ∀ x ∈ O \ w, LiftsRotation (g x) (f x)) :
    O ⊆ closure wᶜ ∧ ∃ g', ContinuousOn g' O ∧ EqOn g' g (O \ w) ∧
      ∀ x ∈ O, LiftsRotation (g' x) (f x) := by
  have hd : O ⊆ closure wᶜ := fun m hm => by
    by_cases hmw : m ∈ w
    · refine mem_closure_iff_nhds.2 fun V hV => ?_
      obtain ⟨N, -, hNV, -, z, hz⟩ := hw m ⟨hm, hmw⟩ V hV
      exact ⟨z, hNV hz.1, hz.2⟩
    · exact subset_closure hmw
  have hlim : ∀ m ∈ O, ∃ q, Tendsto g (𝓝[wᶜ] m) (𝓝 q) ∧ LiftsRotation q (f m) := fun m hm => by
    by_cases hmw : m ∈ w
    swap
    · have hgm : ContinuousAt g m := hg.continuousAt (hOw.mem_nhds ⟨hm, hmw⟩)
      exact ⟨g m, hgm.tendsto.mono_left nhdsWithin_le_nhds, hl m ⟨hm, hmw⟩⟩
    obtain ⟨N, c, hNo, hmN, hNO, hc, hcl⟩ := exists_continuousOn_lifts hO hf hr hm
    obtain ⟨N', hN', hN'N, hpre, -⟩ := hw m ⟨hm, hmw⟩ N (hNo.mem_nhds hmN)
    have hct : Tendsto c (𝓝[wᶜ] m) (𝓝 (c m)) :=
      (hc.continuousAt (hNo.mem_nhds hmN)).tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ x in 𝓝[wᶜ] m, x ∈ N' \ w :=
      inter_mem (mem_nhdsWithin_of_mem_nhds hN') self_mem_nhdsWithin
    have hsub : N' \ w ⊆ O \ w := sdiff_subset_sdiff_left (hN'N.trans hNO)
    have hgc : ∀ x ∈ N' \ w, g x = c x * (star (c x) * g x) := fun x hx => by
      rw [← mul_assoc, (unit_mul_star (hcl x (hN'N hx.1)).1).1, one_mul]
    have hcg : ContinuousOn (fun x => star (c x) * g x) (N' \ w) :=
      (hc.mono (sdiff_subset.trans hN'N)).star.mul (hg.mono hsub)
    rcases hpre.eq_one_or_eq_neg_one_of_sq_eq hcg fun x hx => by
      have := (unit_mul_star (hcl x (hN'N hx.1)).1).2
      rcases CircleModel.eq_or_neg_of_lifts (hl x (hsub hx)) (hcl x (hN'N hx.1)) with h | h <;>
        simp [h, this] with h | h
    · refine ⟨c m, hct.congr' ?_, hcl m hmN⟩
      filter_upwards [hev] with x hx
      rw [hgc x hx, show star (c x) * g x = 1 from h hx, mul_one]
    · refine ⟨-c m, hct.neg.congr' ?_, ?_⟩
      · filter_upwards [hev] with x hx
        rw [hgc x hx, show star (c x) * g x = -1 from h hx, mul_neg, mul_one]
      · simpa using lifts_mul FlatModel.liftsRotation_neg_one (hcl m hmN)
  refine ⟨hd, extendFrom wᶜ g,
    continuousOn_extendFrom hd fun m hm => (hlim m hm).imp fun _ h => h.1,
    fun m hm => extendFrom_eq (hd hm.1)
      ((hg.continuousAt (hOw.mem_nhds hm)).tendsto.mono_left nhdsWithin_le_nhds), fun m hm => ?_⟩
  obtain ⟨q, hq, hql⟩ := hlim m hm
  rwa [extendFrom_eq (hd hm) hq]

end GaugeAnalysis.Marking
