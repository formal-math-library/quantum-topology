/-
Criteria for a hyperbolic manifold to be complete.
-/
import Canon.Lemmas.Hyperbolic.PlaneMarking
import Canon.Lemmas.Hyperbolic.Rigidity.Structure.DevelopingCovering

/-!
# Complete hyperbolic manifolds

A connected hyperbolic manifold is complete exactly when it is the quotient of hyperbolic space by
an isometric covering, and exactly when the closed balls of its distance are compact. A manifold
that develops into hyperbolic space by a local homeomorphism is complete only if this map is a
homeomorphism onto hyperbolic space.

## Main results

* `Hyperbolic.ManifoldStructure.completeSpace_iff_exists_eq_ofCovering`: complete manifolds are
  the bases of isometric coverings.
* `Hyperbolic.ManifoldStructure.completeSpace_iff_isCompact_closedBall`: a manifold is complete
  when its closed balls are compact.
* `Hyperbolic.ManifoldStructure.bijective_of_completeSpace_ofLocalHomeomorph`: a local
  homeomorphism to hyperbolic space that gives a complete structure is bijective.
* `Hyperbolic.ManifoldStructure.exists_eq_ofCovering_of_forall_eventually`: a local isometry from
  hyperbolic space is an isometric covering.
-/

open Set Metric Topology
open scoped ENNReal

noncomputable section

namespace Hyperbolic.ManifoldStructure

/-- A hyperbolic manifold with its topology is the manifold with the topology of its distance. -/
def homeomorphMetrized {d : ℕ} {M : Type*} [TopologicalSpace M] (S : ManifoldStructure d M) :
    M ≃ₜ S.Metrized where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_iff_continuousAt.2 fun x => (S.nhds_metrized_eq x).ge
  continuous_invFun := continuous_iff_continuousAt.2 fun x => (S.nhds_metrized_eq x).le

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]

/-- The closed balls of the base of an isometric covering by hyperbolic space are compact. -/
theorem isCompact_closedBall_ofCovering {q : Space (n + 1) → M} (hq : IsIsometricCovering q)
    (x : M) (r : ℝ) : IsCompact {y | (ofCovering hq).pathEDist x y ≤ ENNReal.ofReal r} := by
  have := Space.properSpace (n + 1)
  obtain ⟨a, rfl⟩ := hq.surjective x
  refine ((isCompact_closedBall a (|r| + 1)).image hq.isCoveringMap.continuous).of_isClosed_subset
    ?_ fun y hy => ?_
  · exact (isClosed_le (continuous_const.edist continuous_id) continuous_const).preimage
      (ofCovering hq).homeomorphMetrized.continuous
  have h : orbitEDist q (q a) y < ENNReal.ofReal (|r| + 1) :=
    ((orbitEDist_le_pathEDist hq _ _).trans hy).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith [le_abs_self r]))
  simp only [orbitEDist, iInf_lt_iff] at h
  obtain ⟨a', ha', b, hb, h⟩ := h
  obtain ⟨g, hg, hqg⟩ := hq.exists_deck a' a ha'
  refine ⟨g b, ?_, (hqg b).trans hb⟩
  rw [mem_closedBall, dist_comm, ← hg, g.dist_eq]
  rw [edist_dist] at h
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h).le

variable [ConnectedSpace M]

/-- A connected hyperbolic manifold is complete exactly when it is the quotient of hyperbolic space
by an isometric covering. -/
theorem completeSpace_iff_exists_eq_ofCovering (S : ManifoldStructure (n + 1) M) :
    CompleteSpace S.Metrized ↔
      ∃ (p : Space (n + 1) → M) (hp : IsIsometricCovering p), S = ofCovering hp := by
  refine ⟨S.exists_eq_ofCovering, ?_⟩
  rintro ⟨p, hp, rfl⟩
  exact completeSpace_ofCovering hp

/-- A connected hyperbolic manifold is complete exactly when the closed balls of its distance are
compact. -/
theorem completeSpace_iff_isCompact_closedBall (S : ManifoldStructure (n + 1) M) :
    CompleteSpace S.Metrized ↔
      ∀ (x : M) (r : ℝ), IsCompact {y | S.pathEDist x y ≤ ENNReal.ofReal r} := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := S.exists_eq_ofCovering h
    exact isCompact_closedBall_ofCovering hp
  · have : ProperSpace S.Metrized := ⟨fun x r =>
      ((h x r).image S.homeomorphMetrized.continuous).of_isClosed_subset isClosed_closedBall
        fun y hy => ⟨y, ?_, rfl⟩⟩
    · infer_instance
    · exact (edist_dist x y).trans_le (ENNReal.ofReal_le_ofReal ((dist_comm x y).trans_le hy))

/-- If the structure pulled back by a local homeomorphism `f` to hyperbolic space is complete, then
`f` is bijective. -/
theorem bijective_of_completeSpace_ofLocalHomeomorph {f : M → Space (n + 1)}
    (hf : IsLocalHomeomorph f)
    (h : CompleteSpace (ofStructure (GX.Structure.ofLocalHomeomorph
      (Space (n + 1) ≃ᵢ Space (n + 1)) hf)).Metrized) : Function.Bijective f := by
  set S := ofStructure (GX.Structure.ofLocalHomeomorph (Space (n + 1) ≃ᵢ Space (n + 1)) hf) with hS
  obtain ⟨p, hp, hSp⟩ := S.exists_eq_ofCovering h
  obtain ⟨g, hg⟩ := Space.exists_isometry_of_forall_eventually_eq (F := f ∘ p) fun a => by
    obtain ⟨φ, hφ, ha, hev⟩ := exists_chart_ofCovering hp a
    rw [← hSp] at hφ
    obtain ⟨k, hk⟩ := GX.Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph hf hφ ha
    refine ⟨k, ?_⟩
    filter_upwards [hev, hp.isCoveringMap.continuous.continuousAt.eventually hk] with b h1 h2
    exact h2.trans (congrArg (k • ·) h1)
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := hp.surjective x
    obtain ⟨b, rfl⟩ := hp.surjective y
    rw [g.injective ((hg a).symm.trans (hxy.trans (hg b)))]
  · exact ⟨p (g.symm y), (hg _).trans (g.apply_symm_apply y)⟩

/-- A map of hyperbolic space to a connected hyperbolic manifold that near each point is, in a
chart, an isometry of hyperbolic space is an isometric covering, and the structure of the manifold
is the one that it defines. -/
theorem exists_eq_ofCovering_of_forall_eventually (S : ManifoldStructure (n + 1) M)
    {p : Space (n + 1) → M} (hpc : Continuous p)
    (hp : ∀ a, ∃ φ ∈ S.atlas, ∃ g : Space (n + 1) ≃ᵢ Space (n + 1),
      ∀ᶠ b in 𝓝 a, p b ∈ φ.source ∧ φ (p b) = g b) :
    ∃ hp : IsIsometricCovering p, S = ofCovering hp := by
  obtain ⟨m, hdist, htop⟩ := S.exists_metricSpace
  let m' : MetricSpace M := m.replaceTopology htop.symm
  have hed : ∀ a b : M, @edist M m'.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist a b =
      S.pathEDist a b := fun a b => by
    rw [edist_dist]
    exact hdist a b
  have hm := HalfSpaceModel.isModel_coord (n := n)
  have hloc : Hyperbolic.HyperboloidCoord.KillingHopf.LocIsoOn (X := HalfSpaceModel n) p univ := by
    intro a _
    obtain ⟨φ, hφ, g, hg⟩ := hp a
    obtain ⟨hs, hga⟩ := hg.self_of_nhds
    obtain ⟨W, hW, hWs, hWd⟩ := S.exists_mem_nhds_pathEDist_eq hφ hs
    have hWdist : ∀ x ∈ W, ∀ y ∈ W, dist x y = dist (φ x) (φ y) := fun x hx y hy => by
      have h := hWd x hx y hy
      rw [← hed, edist_dist, edist_dist] at h
      exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).1 h
    obtain ⟨r₁, hr₁, h₁⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem hg (hpc.continuousAt.preimage_mem_nhds hW))
    obtain ⟨r₂, hr₂, h₂⟩ := Metric.mem_nhds_iff.1 hW
    have hiso : ∀ x ∈ ball a (min r₁ r₂), ∀ y ∈ ball a (min r₁ r₂),
        dist (p x) (p y) = dist x y := by
      intro x hx y hy
      obtain ⟨⟨-, hx1⟩, hxW⟩ := h₁ (ball_subset_ball (min_le_left _ _) hx)
      obtain ⟨⟨-, hy1⟩, hyW⟩ := h₁ (ball_subset_ball (min_le_left _ _) hy)
      rw [hWdist _ hxW _ hyW, hx1, hy1]
      exact g.dist_eq x y
    have har : a ∈ ball a (min r₁ r₂) := mem_ball_self (lt_min hr₁ hr₂)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, hiso, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_ball.2 ((hiso x hx a har).trans_lt hx)
    · intro hy
      have hyW := h₂ (ball_subset_ball (min_le_right _ _) hy)
      have hb : g.symm (φ y) ∈ ball a (min r₁ r₂) := by
        refine lt_of_eq_of_lt ?_ (mem_ball.1 hy)
        rw [hWdist _ hyW _ (mem_of_mem_nhds hW), hga]
        exact (g.dist_eq _ _).symm.trans (congrArg (dist · (g a)) (g.apply_symm_apply _))
      obtain ⟨⟨hbs, hb1⟩, -⟩ := h₁ (ball_subset_ball (min_le_left _ _) hb)
      exact ⟨_, hb, φ.injOn hbs (hWs hyW) (hb1.trans (g.apply_symm_apply _))⟩
  obtain ⟨hcov, hsurj, hdeck⟩ := hloc.isCoveringMap hm (hasChart_of_edist_eq (M := M) S hed)
  refine ⟨⟨hcov, hsurj, hdeck⟩, (eq_of_atlas_subset_atlas fun χ hχ =>
    S.maximal χ fun ψ hψ x hx => ?_).symm⟩
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨e, he, has, hev⟩ := exists_chart_ofCovering ⟨hcov, hsurj, hdeck⟩ a
  obtain ⟨g₁, hg₁⟩ := (ofCovering ⟨hcov, hsurj, hdeck⟩).compatible e he χ hχ (p a) ⟨has, hx.1⟩
  obtain ⟨φ, hφ, g, hg⟩ := hp a
  obtain ⟨g₂, hg₂⟩ := S.compatible ψ hψ φ hφ (p a) ⟨hx.2, hg.self_of_nhds.1⟩
  refine ⟨g₁ * g⁻¹ * g₂, ?_⟩
  have hmap : Filter.map p (𝓝 a) = 𝓝 (p a) := hcov.isLocalHomeomorph.map_nhds_eq a
  rw [← hmap, Filter.eventually_map]
  filter_upwards [hev, hg, hpc.continuousAt.eventually hg₁, hpc.continuousAt.eventually hg₂]
    with b h1 h2 h3 h4
  rw [h3, h1, mul_smul, mul_smul, ← h4, h2.2]
  exact congrArg (g₁ • ·) (g.symm_apply_apply b).symm

end Hyperbolic.ManifoldStructure

end
