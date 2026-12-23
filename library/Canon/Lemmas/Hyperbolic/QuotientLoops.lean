/-
Loops and lifted paths in quotients of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.PathDistanceLength
import Canon.Lemmas.Hyperbolic.PathDistanceTopology
import Canon.Lemmas.Hyperbolic.QuotientManifoldCovering
import Mathlib.Topology.Homotopy.Lifting

/-!
# Loops of quotients of hyperbolic space

Near each point the distance of a hyperbolic manifold is the hyperbolic distance in a chart, so
a path that is, near each parameter, the image of a path of hyperbolic space in a chart has the
length of that path. In a quotient `N_Γ` by a group that acts freely and properly discontinuously
every element other than the identity gives, at the point below each `p`, a loop that is not
contractible and is as long as the element moves `p`.

## Main results

* `Hyperbolic.ManifoldStructure.exists_mem_nhds_pathEDist_eq`: the distance in a chart.
* `Hyperbolic.QuotientManifold.eVariationOn_metrized_eq_lift`: the length of a lifted path.
* `Hyperbolic.QuotientManifold.exists_loop`: the loop of an element of the group.
-/

open Set Topology Filter Metric unitInterval
open scoped ENNReal

noncomputable section

namespace Hyperbolic

variable {n d : ℕ} {M : Type*} [TopologicalSpace M]

/-- Near a point of the domain of a chart the distance of a hyperbolic manifold is the hyperbolic
distance in the chart. -/
theorem ManifoldStructure.exists_mem_nhds_pathEDist_eq (S : ManifoldStructure d M)
    {φ : OpenPartialHomeomorph M (Space d)} (hφ : φ ∈ S.atlas) {x : M} (hx : x ∈ φ.source) :
    ∃ W ∈ 𝓝 x, W ⊆ φ.source ∧ ∀ y ∈ W, ∀ z ∈ W, S.pathEDist y z = edist (φ y) (φ z) := by
  obtain ⟨W₁, hW₁, hW₁s, hle⟩ := S.exists_mem_nhds_pathEDist_le_edist hφ hx
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hx))
  refine ⟨W₁ ∩ φ ⁻¹' ball (φ x) (r / 4),
    inter_mem hW₁ ((φ.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ (by positivity))),
    inter_subset_left.trans hW₁s, fun y hy z hz => le_antisymm (hle y hy.1 z hz.1) ?_⟩
  have hy' : dist (φ y) (φ x) < r / 4 := mem_ball.1 hy.2
  have hz' : dist (φ z) (φ x) < r / 4 := mem_ball.1 hz.2
  have hyz : edist (φ y) (φ z) < ENNReal.ofReal (r / 2) := by
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith [dist_triangle_right (φ y) (φ z) (φ x)]
  have hsub : closedBall (φ y) (r / 2) ⊆ φ.target :=
    (closedBall_subset_closedBall' (by linarith)).trans hball
  exact (S.edist_chart_le_pathEDist hφ (hW₁s hy.1) hsub
    ((hle y hy.1 z hz.1).trans_lt hyz)).2

/-- A path that is, near each parameter, the image of the map `a` in a chart has the length of
`a`. -/
theorem ManifoldStructure.eVariationOn_metrized_eq_of_chart (S : ManifoldStructure d M)
    {x y : M} (γ : Path x y) (a : I → Space d)
    (h : ∀ t, ∃ φ ∈ S.atlas, γ t ∈ φ.source ∧ ∀ᶠ s in 𝓝 t, φ (γ s) = a s) :
    eVariationOn (fun t => show S.Metrized from γ t) univ = eVariationOn a univ := by
  refine le_antisymm (eVariationOn_univ_le_of_eventually_edist_le fun t => ?_)
    (eVariationOn_univ_le_of_eventually_edist_le fun t => ?_)
  all_goals
    obtain ⟨φ, hφ, ht, hev⟩ := h t
    obtain ⟨W, hW, -, heq⟩ := S.exists_mem_nhds_pathEDist_eq hφ ht
    refine ⟨{s | φ (γ s) = a s} ∩ γ ⁻¹' W,
      inter_mem hev (γ.continuous.continuousAt.preimage_mem_nhds hW), fun s hs s' hs' => ?_⟩
    have h1 := heq _ hs.2 _ hs'.2
    rw [(hs.1 : φ (γ s) = a s), (hs'.1 : φ (γ s') = a s')] at h1
  · exact h1.le
  · exact h1.ge

namespace QuotientManifold

variable {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
  (hfree : ∀ γ ∈ Γ, ∀ x : HalfSpaceModel n, γ x = x → γ = 1)
  (hpd : ∀ (c : HalfSpaceModel n) (r : ℝ),
    {γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n |
      γ ∈ Γ ∧ (γ '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)

include hfree hpd

/-- Around each point of hyperbolic space the projection has an inverse that is a chart of the
quotient. -/
theorem exists_chart_mk (p : HalfSpaceModel n) :
    ∃ φ ∈ (manifoldStructure hfree hpd).atlas, mk Γ p ∈ φ.source ∧
      ∀ᶠ q in 𝓝 p, φ (mk Γ q) = q := by
  obtain ⟨e, hp, he⟩ := (isQuotientCoveringMap_mk hfree hpd).isCoveringMap.isLocalHomeomorph p
  refine ⟨e.symm, mem_atlas_manifoldStructure hfree hpd fun y hy => ?_, ?_, ?_⟩
  · rw [he]
    exact e.right_inv hy
  · rw [he]
    exact e.map_source hp
  · filter_upwards [e.open_source.mem_nhds hp] with q hq
    rw [he]
    exact e.left_inv hq

/-- A path of the quotient has the length of each of its lifts. -/
theorem eVariationOn_metrized_eq_lift {x y : QuotientManifold Γ} (γ : Path x y)
    (a : C(I, HalfSpaceModel n)) (ha : ∀ t, mk Γ (a t) = γ t) :
    eVariationOn (fun t => show (manifoldStructure hfree hpd).Metrized from γ t) univ =
      eVariationOn a univ := by
  refine ManifoldStructure.eVariationOn_metrized_eq_of_chart (d := n + 1) _ γ (fun t => a t)
    fun t => ?_
  obtain ⟨φ, hφ, hs, hev⟩ := exists_chart_mk hfree hpd (a t)
  exact ⟨φ, hφ, (ha t) ▸ hs,
    (a.continuous.continuousAt.eventually hev).mono fun s hs => by rwa [← ha s]⟩

/-- An element other than the identity gives at the point below `p` a loop that is not contractible
and whose length is the distance by which it moves `p`. -/
theorem exists_loop {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hg : g ∈ Γ) (hg1 : g ≠ 1)
    (p : HalfSpaceModel n) :
    ∃ γ : Path (mk Γ p) (mk Γ p), ¬ γ.Homotopic (Path.refl _) ∧
      eVariationOn (fun t => show (manifoldStructure hfree hpd).Metrized from γ t) univ =
        edist p (g p) := by
  have hcov := (isQuotientCoveringMap_mk hfree hpd).isCoveringMap
  obtain ⟨a, ha⟩ := HalfSpaceModel.exists_path_eVariationOn_eq p (g p)
  have hgp : mk Γ (g p) = mk Γ p :=
    Quotient.sound (MulAction.mem_orbit p (⟨g, hg⟩ : Γ))
  let γ : Path (mk Γ p) (mk Γ p) := (a.map hcov.continuous).cast rfl hgp.symm
  refine ⟨γ, fun h => hg1 ?_, ?_⟩
  · refine hfree g hg p ?_
    have hend := hcov.liftPath_apply_one_eq_of_homotopicRel h p γ.source (Path.refl _).source
    rw [← (hcov.eq_liftPath_iff' γ.source (Γ := a.toContinuousMap)).2 ⟨rfl, a.source⟩,
      ← (hcov.eq_liftPath_iff' (Path.refl _).source (Γ := ContinuousMap.const I p)).2
        ⟨rfl, rfl⟩] at hend
    rw [← a.target]
    exact hend
  · rw [eVariationOn_metrized_eq_lift hfree hpd γ a.toContinuousMap fun _ => rfl]
    exact ha

end QuotientManifold

end Hyperbolic

end
