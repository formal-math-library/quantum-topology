/-
The stabilised multi-diagrams of necks over marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.NearbyTriangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.MarkedThrough
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.SewnDiffeomorph
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelGenerators

/-!
# Sewn multi-diagrams

When a marked surface of a multi-diagram carries a disc to a disc, the stabilised multi-diagrams are
carried to each other by the sewn marking.  The marking may be changed by a diffeomorphism that
fixes the circles and the basepoints.

## Main results

* `FurtherProofs.FloerNaturality.markedMulti_sewnMarking`: the multi-diagrams.
* `FurtherProofs.FloerNaturality.markedPoint_overGenerator`: their generators.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {n : ℕ} {D : MultiDiagram n} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
  {δ : Fin n → Circle → AngleTorus} (hδ : IsTorusSystem δ) {Z : MarkedSurface D.Surface}
  {ψ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (hψ : IsOrientationPreservingOn ψ univ)
  (hfix : ∀ x ∈ circleUnion D ∪ range D.w, ψ x = x) {c' : BoundaryCoordinates Z.Carrier 1}
  (h : IsMatched c c' (markedThrough ⟨D.Surface, ψ, hψ⟩ Z).map)
  (hdis' : Disjoint (c'.coord 0).source (circleUnion (markedMulti D Z) ∪ range (markedMulti D Z).w))

include hfix in
/-- **The stabilised multi-diagrams match.** -/
theorem markedMulti_sewnMarking :
    markedMulti (modelMultiDiagram D c hc hdis hδ)
        (sewnMarking (markedThrough ⟨D.Surface, ψ, hψ⟩ Z) h) =
      modelMultiDiagram (markedMulti D Z) c' h.target' hdis' hδ := by
  obtain ⟨hγ, hw⟩ := curve_notMem_coord_source hdis
  have hold : ∀ {T : Type} (γ : T → D.Surface), (∀ t, γ t ∉ (c.coord 0).source) →
      (∀ t, ψ (γ t) = γ t) → sewnDiffeomorph h ∘ oldMap c ∘ γ = oldMap c' ∘ Z.map ∘ γ :=
    fun γ hγ hγ' => funext fun t =>
      (sewnDiffeomorph_oldMap h (oldMap_source c ▸ notMem_small_disc c (hγ t))).trans
        (congrArg (fun x => oldMap c' (Z.map x)) (hγ' t))
  have hnew : ∀ i, sewnDiffeomorph h ∘ newMap c ∘ δ i = newMap c' ∘ δ i := fun i =>
    funext fun t => sewnDiffeomorph_newMap h
      (newMap_source c hc ▸ notMem_small_disc torusCoordinates (hδ.notMem i t))
  have e1 : (fun i m => sewnDiffeomorph h ∘
      (Fin.snoc (fun m => oldMap c ∘ D.curve i m) (newMap c ∘ δ i) :
        Fin (D.d + 1) → Circle → ModelSurface c) m) = fun i =>
      (Fin.snoc (fun m => oldMap c' ∘ Z.map ∘ D.curve i m) (newMap c' ∘ δ i) :
        Fin (D.d + 1) → Circle → ModelSurface c') := by
    refine funext fun i => funext fun m => ?_
    refine Fin.lastCases ?_ (fun m => ?_) m
    · rw [Fin.snoc_last, Fin.snoc_last]
      exact hnew i
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hold _ (hγ i m) fun t => hfix _ (.inl (mem_iUnion₂.2 ⟨i, m, t, rfl⟩))
  have e2 := hold D.w hw fun m => hfix _ (.inr ⟨m, rfl⟩)
  simp only [markedMulti, imageDiagram, modelMultiDiagram, sewnMarking]
  congr 1

include hfix in
/-- The generator over a generator and a crossing is carried to that over its image. -/
theorem markedPoint_overGenerator {i j : Fin n} (x : D.Generator i j) {p : AngleTorus}
    (hp : p ∈ range (δ i) ∩ range (δ j)) :
    (markedPoint (modelMultiDiagram D c hc hdis hδ)
        (sewnMarking (markedThrough ⟨D.Surface, ψ, hψ⟩ Z) h) i j
          (overGenerator hc hdis hδ x hp)).1 =
      (overGenerator h.target' hdis' hδ (markedPoint D Z i j x) hp).1 := by
  obtain ⟨hγ, -⟩ := curve_notMem_coord_source hdis
  obtain ⟨t, rfl⟩ := hp.1
  refine SymmetricProductSpace.ext ?_
  refine (congrArg (Multiset.map _) (points_gluePoint _)).trans
    (Eq.trans ?_ (points_gluePoint _).symm)
  refine (Multiset.map_cons _ _ _).trans (congrArg₂ _ (sewnDiffeomorph_newMap h
    (newMap_source c hc ▸ notMem_small_disc torusCoordinates (hδ.notMem i t))) ?_)
  refine (Multiset.map_map _ _ _).trans (Eq.trans (Multiset.map_congr rfl fun a ha => ?_)
    (Multiset.map_map _ _ _).symm)
  obtain ⟨q, hq, hqx⟩ := x.2.1
  obtain ⟨m, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hqx ▸ ha)
  obtain ⟨s, hs⟩ := hq m
  rw [← hs]
  exact (sewnDiffeomorph_oldMap h (oldMap_source c ▸ notMem_small_disc c (hγ i m s))).trans
    (congrArg (fun x => oldMap c' (Z.map x)) (hfix _ (.inl (mem_iUnion₂.2 ⟨i, m, s, rfl⟩))))

end FurtherProofs.FloerNaturality

end
