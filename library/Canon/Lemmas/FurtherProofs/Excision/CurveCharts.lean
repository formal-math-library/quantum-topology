/-
The sets that mark bundles of an excision are submanifolds of codimension two.
-/
import Canon.TopologicalTheories.Excision.Setting
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo

/-!
# Marking sets of codimension two

The sets which mark bundles are submanifolds of codimension two off the singular set.  In a closed
three-manifold they are the curves of the setting.  Over a cobordism they are lines times such
curves, and planes over finitely many points of a torus.

## Main results

* `GaugeAnalysis.Marking.isCodimTwoAt_apply`: homeomorphisms between open sets.
* `FarTopology.Excision.TwistedLink.isCodimTwoAt_curve`: the curves in three-manifolds.
* `FarTopology.Excision.isCodimTwoAt_feet`: planes over points of a torus.
-/

open scoped Manifold Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis.Marking

/-- Homeomorphisms between open sets keep submanifolds of codimension two. -/
theorem isCodimTwoAt_apply {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {n : ℕ}
    (j : OpenPartialHomeomorph M' M) {V' w' : Set M'} {V w : Set M} {q : M'} (hq : q ∈ j.source)
    (h : IsCodimTwoAt n V' w' q) (hqw : q ∈ w') (hw : ∀ p ∈ j.source, j p ∈ w ↔ p ∈ w')
    (hV : V ∈ 𝓝 (j q)) : IsCodimTwoAt n V w (j q) := by
  obtain ⟨φ, l, hφ, hl, h1⟩ := exists_chart_of_isCodimTwoAt h
  have hj : j q ∈ (j.symm.trans φ).source := ⟨j.map_source hq, by simpa [hq] using hφ⟩
  refine isCodimTwoAt_of_chart (by simp) (by simp) (j.symm.trans φ) hj hl ?_ hV
  filter_upwards [(j.symm.trans φ).open_source.mem_nhds hj] with z hz
  have h2 := hw _ (j.map_target hz.1)
  rw [j.right_inv hz.1, h1 (j.symm z) hz.2] at h2
  simpa [hq, (h1 _ hφ).1 hqw] using h2

end GaugeAnalysis.Marking

namespace FarTopology.Excision

open GaugeAnalysis.Marking

theorem TwistedLink.isClosed_link (X : TwistedLink) : IsClosed X.link := by
  obtain ⟨n, e, he, -, hU⟩ := X.isSmoothLink
  exact hU ▸ isClosed_iUnion_of_finite fun i =>
    (isCompact_range (he i).isEmbedding.continuous).isClosed

/-- **The curve** of a link is a submanifold of codimension two off the link. -/
theorem TwistedLink.isCodimTwoAt_curve (X : TwistedLink) {y : X.Y} (hy : y ∈ X.curve \ X.link)
    {V : Set X.Y} (hV : V ∈ 𝓝 y) : IsCodimTwoAt 3 V X.curve y := by
  obtain ⟨φ, -, hφ, h⟩ := X.isLinkLocus.2.1 y hy
  have h1 := (h y hφ).1 hy.1
  refine isCodimTwoAt_of_coordinates φ hφ (i := 1) (j := 2) (by decide) ?_ hV
  filter_upwards [φ.open_source.mem_nhds hφ] with z hz
  rw [h1.1, h1.2]
  exact h z hz

/-- **Planes over finitely many points** of a torus are submanifolds of codimension two. -/
theorem isCodimTwoAt_feet (F : Finset (Circle × Circle)) {p : ℝ × ℝ × Circle × Circle}
    (hp : p.2.2 ∈ F) : IsCodimTwoAt 4 univ {p | p.2.2 ∈ F} p := by
  let φ := (chartAt (EuclideanSpace ℝ (Fin 1)) p.2.2.1).prod
    (chartAt (EuclideanSpace ℝ (Fin 1)) p.2.2.2)
  have hφ : p.2.2 ∈ φ.source := ⟨mem_chart_source _ p.2.2.1, mem_chart_source _ p.2.2.2⟩
  refine isCodimTwoAt_of_chart (F := ℝ × ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (by simp) (by simp) ((OpenPartialHomeomorph.refl ℝ).prod (.prod (.refl ℝ) φ))
    ⟨trivial, trivial, hφ⟩ (l := LinearMap.snd ℝ ℝ _ ∘ₗ LinearMap.snd ℝ ℝ _)
    (Prod.snd_surjective.comp Prod.snd_surjective) ?_ univ_mem
  have h1 : ∀ᶠ q : ℝ × ℝ × Circle × Circle in 𝓝 p,
      q.2.2 ∈ φ.source ∧ (q.2.2 ∈ F → q.2.2 = p.2.2) := by
    refine (continuous_snd.comp continuous_snd).continuousAt.eventually
      (p := fun x => x ∈ φ.source ∧ (x ∈ F → x = p.2.2)) ?_
    filter_upwards [φ.open_source.mem_nhds hφ,
      ((F.finite_toSet.subset (sdiff_subset (t := {p.2.2}))).isClosed.isOpen_compl).mem_nhds
        fun h => h.2 rfl] with x hx hx'
    exact ⟨hx, fun h => by_contra fun h' => hx' ⟨h, h'⟩⟩
  filter_upwards [h1] with q hq
  refine ⟨fun h => by simp [hq.2 h], fun h => ?_⟩
  have h2 : q.2.2 = p.2.2 := φ.injOn hq.1 hφ h
  exact h2 ▸ hp

end FarTopology.Excision
