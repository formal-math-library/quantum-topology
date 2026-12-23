/-
A complete hyperbolic manifold is covered by hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.CompleteQuotientStructure
import Canon.Lemmas.Hyperbolic.FiniteVolumeQuotient
import Canon.Lemmas.Hyperbolic.QuotientLoops
import Canon.Lemmas.Hyperbolic.Rigidity.KillingHopf
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.LinearRep

/-!
# The developing covering of a complete hyperbolic structure

A connected hyperbolic manifold of dimension `n + 1` that is complete for its path distance is
the base of an isometric covering by hyperbolic space, and its structure is the one that this
covering defines (the theorem of Killing and Hopf).

* `Hyperbolic.ManifoldStructure.exists_eq_ofCovering`.
* `Hyperbolic.ManifoldStructure.hasChart_of_edist_eq`: each point is the centre of a ball isometric
  to a ball of hyperbolic space.
-/

open Set Metric Topology
open scoped ENNReal

noncomputable section

namespace Hyperbolic.ManifoldStructure

open Hyperbolic.HyperboloidCoord (KillingHopf.HasChart KillingHopf.LocIsoOn)

/-- In a hyperbolic manifold with its distance each point is the centre of a ball isometric to a
ball of hyperbolic space. -/
theorem hasChart_of_edist_eq {n : ℕ} {M : Type*} [MetricSpace M] (S : ManifoldStructure (n + 1) M)
    (hed : ∀ a b : M, edist a b = S.pathEDist a b) (y : M) :
    KillingHopf.HasChart (HalfSpaceModel n) y := by
  obtain ⟨φ, hφ, hy⟩ := S.exists_mem_atlas y
  obtain ⟨W, hW, hWs, hWd⟩ := S.exists_mem_nhds_pathEDist_eq hφ hy
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.1 hW
  have htgt : φ.target ∩ φ.symm ⁻¹' W ∈ 𝓝 (φ y) := by
    refine Filter.inter_mem (φ.open_target.mem_nhds (φ.map_source hy))
      ((φ.continuousAt_symm (φ.map_source hy)).preimage_mem_nhds ?_)
    rwa [φ.left_inv hy]
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 htgt
  have hWdist : ∀ a ∈ W, ∀ b ∈ W, dist (φ a) (φ b) = dist a b := fun a ha b hb => by
    have h := hWd a ha b hb
    rw [← hed, edist_dist, edist_dist] at h
    exact ((ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).1 h).symm
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun a => φ a, fun a ha b hb => hWdist a
    (hball (ball_subset_ball (min_le_left _ _) ha)) b
    (hball (ball_subset_ball (min_le_left _ _) hb)), ?_⟩
  have hyW : y ∈ W := mem_of_mem_nhds hW
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact mem_ball.2 ((hWdist a (hball (ball_subset_ball (min_le_left _ _) ha)) y hyW).trans_lt
      (mem_ball.1 ha))
  · intro hb
    obtain ⟨hbt, hbW⟩ := hball₂ (ball_subset_ball (min_le_right _ _) hb)
    refine ⟨φ.symm b, mem_ball.2 ?_, φ.right_inv hbt⟩
    rw [← hWdist _ hbW y hyW, φ.right_inv hbt]
    exact mem_ball.1 hb

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ConnectedSpace M]

/-- A complete connected hyperbolic manifold is the quotient of hyperbolic space by an isometric
covering. -/
theorem exists_eq_ofCovering (S : ManifoldStructure (n + 1) M) (hS : CompleteSpace S.Metrized) :
    ∃ (p : Space (n + 1) → M) (hp : IsIsometricCovering p), S = ofCovering hp := by
  obtain ⟨m, hdist, htop⟩ := S.exists_metricSpace
  let m' : MetricSpace M := m.replaceTopology htop.symm
  have hed : ∀ a b : M, @edist M m'.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist a b =
      S.pathEDist a b := fun a b => by
    rw [edist_dist]
    exact hdist a b
  have hcomp : @CompleteSpace M m'.toUniformSpace := by
    let e : S.Metrized ≃ᵢ M :=
      { toFun := fun a => a
        invFun := fun a => a
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        isometry_toFun := fun a b => hed a b }
    refine (completeSpace_congr (e := e.symm.toEquiv) e.symm.isometry.isUniformEmbedding).2 ?_
    convert hS using 2
  have hm := HalfSpaceModel.isModel_coord (n := n)
  have hchart : ∀ y : M, KillingHopf.HasChart (HalfSpaceModel n) y :=
    hasChart_of_edist_eq (M := M) S hed
  obtain ⟨p, hloc, hcov, hsurj, hdeck⟩ :=
    HyperboloidCoord.KillingHopf.exists_covering hm (Y := M) hchart
  have hp : IsIsometricCovering (d := n + 1) p := ⟨hcov, hsurj, hdeck⟩
  refine ⟨p, hp, (eq_of_atlas_subset_atlas fun χ hχ => S.maximal χ fun ψ hψ x hx => ?_).symm⟩
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨e, he, has, hev⟩ := exists_chart_ofCovering hp a
  obtain ⟨g₁, hg₁⟩ := (ofCovering hp).compatible e he χ hχ (p a) ⟨has, hx.1⟩
  obtain ⟨r, hr, hiso⟩ := hloc a (mem_univ a)
  obtain ⟨W, hW, hWs, hWd⟩ := S.exists_mem_nhds_pathEDist_eq hψ hx.2
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (ball_mem_nhds a hr) (hcov.continuous.continuousAt.preimage_mem_nhds hW))
  obtain ⟨g₂, hg₂⟩ := hm.exists_isometryEquiv_eqOn (isOpen_ball (x := a) (ε := δ))
    ⟨a, mem_ball_self hδ⟩ (φ := fun b => ψ (p b)) fun b hb c hc => by
      have h := hWd _ (hball hb).2 _ (hball hc).2
      rw [← hed, edist_dist, edist_dist] at h
      exact ((ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).1 h).symm.trans
        (hiso.1 b (hball hb).1 c (hball hc).1)
  refine ⟨g₁ * (show Space (n + 1) ≃ᵢ Space (n + 1) from g₂)⁻¹, ?_⟩
  have hnhds : p '' ({b | e (p b) = b} ∩ ball a δ) ∈ 𝓝 (p a) :=
    hcov.isLocalHomeomorph.isOpenMap.image_mem_nhds
      (Filter.inter_mem hev (ball_mem_nhds a hδ))
  filter_upwards [hg₁, hnhds] with z hz hz'
  obtain ⟨b, ⟨hb₁, hb₂⟩, rfl⟩ := hz'
  rw [hz, hb₁, mul_smul]
  congr 1
  rw [show ψ (p b) = g₂ b from hg₂ b hb₂]
  exact (g₂.symm_apply_apply b).symm

end Hyperbolic.ManifoldStructure
