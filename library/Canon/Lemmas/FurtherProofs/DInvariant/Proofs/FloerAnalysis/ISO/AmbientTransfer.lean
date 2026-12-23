import Canon.Lemmas.FloerAnalysis.BP.CircleDiffeotopy
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# Operations on ambient isotopies

An ambient isotopy can be inverted.  If it fixes a closed set that misses some circles, another
isotopy of compact support away from that set moves the circles in the same way.  An isotopy of
compact support inside an open set of the ambient space acts on every other immersed manifold
that agrees with the first in this open set.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Isotopy.AmbientIsotopy.exists_clear`: support away from
  the fixed set. -/

open Set Filter Topology Real

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Isotopy

open _root_.FloerAnalysis _root_.FloerAnalysis.Isotopy

section Clear

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [SigmaCompactSpace S]

/-- When an isotopy fixes a closed set `P` which some disjoint circles miss, an isotopy of
compact support away from `P` moves the circles in the same way. -/
theorem AmbientIsotopy.exists_clear {P : Set S} (A : AmbientIsotopy 𝓘(ℝ, ℂ) P) (hP : IsClosed P)
    {n : ℕ} {c : Fin n → Circle → S}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hcP : ∀ i, Disjoint (range (c i)) P) :
    ∃ L : Set S, IsCompact L ∧ Disjoint L P ∧ ∃ B : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
      ∀ i u, B.map 1 (c i u) = A.map 1 (c i u) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  set G : Fin n → ℝ → Circle → S := fun i t u => A.map (smoothTransition t) (c i u) with hG
  have hoff : ∀ i t u, A.map t (c i u) ∉ P := fun i t u h => by
    have h' := (A.map t).injective (A.map_eq_self t _ h).symm
    exact disjoint_left.1 (hcP i) (mem_range_self u) (h' ▸ h)
  -- the track of the circles
  set Q : Set S := ⋃ i, (fun p : ℝ × Circle => A.map p.1 (c i p.2)) '' (Icc 0 1 ×ˢ univ)
  have hQ : IsCompact Q := isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_univ).image
    (A.contMDiff_map.continuous.comp
      (continuous_fst.prodMk ((hc i).isEmbedding.continuous.comp continuous_snd)))
  have hQP : Q ⊆ Pᶜ := iUnion_subset fun i => by
    rintro _ ⟨p, -, rfl⟩
    exact hoff i p.1 p.2
  obtain ⟨L, hL, hQL, hLP⟩ := exists_compact_between hQ hP.isOpen_compl hQP
  have hGL : ∀ i t u, G i t u ∈ interior L := fun i t u => hQL (mem_iUnion.2
    ⟨i, (smoothTransition t, u), ⟨⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩,
      mem_univ u⟩, rfl⟩)
  have hsheet : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (BP.sheet (G i)) := fun i =>
    A.contMDiff_map.comp ((smoothTransition.contDiff.comp contDiff_fst).contMDiff.prodMk
      ((hc i).contMDiff.comp (contMDiff_circleExp.comp contDiff_snd.contMDiff)))
  have hemb : ∀ t i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (G i t) := fun t i =>
    (hc i).diffeomorph_comp (A.map (smoothTransition t))
  have hdis : ∀ t, Pairwise fun i j => Disjoint (range (G i t)) (range (G j t)) := fun t i j hij => by
    show Disjoint (range (A.map (smoothTransition t) ∘ c i)) (range (A.map (smoothTransition t) ∘ c j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective (A.map _).injective (hcd hij)
  have hne : ∀ i t θ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ' => BP.sheet (G i) (t, θ')) θ (1 : ℝ) ≠ 0 := by
    intro i t θ
    have hfam := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun k => G k t) (hemb t) (hdis t)
    show curveVelocity (fun θ' => G i t (Circle.exp θ')) θ ≠ 0
    rw [RegionIndex.curveVelocity_comp_exp (c := G i t) (hfam.contMDiff i)]
    exact hfam.velocity_ne_zero i _
  have hinj : ∀ t i j u v, G i t u = G j t v → i = j ∧ u = v := by
    intro t i j u v huv
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hdis t hij) (mem_range_self u) ⟨v, huv.symm⟩
    exact ⟨rfl, (hemb t i).isEmbedding.injective huv⟩
  obtain ⟨D, hD, hD', hD0, hfix, hcarry⟩ :=
    BP.exists_diffeotopy_of_movingCircles (F := G) isOpen_interior.isClosed_compl hL
      (by rw [compl_compl]; exact interior_subset) hsheet hne hinj fun i t u h => h (hGL i t u)
  refine ⟨L, hL, disjoint_left.2 fun x hx hxP => hLP hx hxP,
    ⟨D, hD, hD', hD0, fun t z hz => hfix t z fun h => hz (interior_subset h)⟩, fun i u => ?_⟩
  have h := hcarry i 1 u
  simpa [hG, smoothTransition.zero_of_nonpos le_rfl, smoothTransition.one_of_one_le le_rfl,
    A.map_zero] using h

end Clear

end FurtherProofs.DInvariant.FloerAnalysis.Isotopy
