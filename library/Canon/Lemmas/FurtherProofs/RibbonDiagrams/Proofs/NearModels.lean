/-
Models of stabilisations next to the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.Stab.ModelDomains
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.Uniqueness
import Canon.Lemmas.FloerAnalysis.Stab.RegionCharts
import Canon.Lemmas.Manifold.MovePoints

/-!
# Models next to the basepoint

The model of a stabilisation at a point of the region of the basepoint is diffeomorphic to every
stabilisation at such a point. Outside of this region the diffeomorphism is the map that forms the
connected sum.

## Main results

* `FurtherProofs.RibbonDiagrams.exists_isPointedDiffeomorphism_modelDiagram`: the diffeomorphism.
-/

noncomputable section

open Set Metric FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.RibbonDiagrams

variable {D D' : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {p : D.Surface} {f : OpenPartialHomeomorph D.Surface D'.Surface}

/-- **A model next to the basepoint** is diffeomorphic to every stabilisation next to it. -/
theorem exists_isPointedDiffeomorphism_modelDiagram (hf : D.IsStabilisationMap D' p f)
    (hw : f '' range D.w = range D'.w) (m : Fin D.k)
    (hp : p ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    (hm : c.point 0 ∈
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m)) :
    ∃ Φ, (modelDiagram D c hc hdis).IsPointedDiffeomorphism D' Φ ∧
      ∀ x ∉ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m) \ range D.w,
        Φ (oldMap c x) = f x := by
  obtain ⟨f₁, hf₁, hold⟩ := exists_isStabilisationMap_modelDiagram D c hc hdis
  have := SmoothEmbedding.isManifold_real D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set U : Set D.Surface := ⋃ j, range (D.lower j) ∪ range (D.upper j)
  have hU : U = (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j) := iUnion_union_distrib _ _
  have hUo : IsOpen Uᶜ := (isClosed_iUnion_of_finite fun j =>
    (D.isClosed_circles j).1.union (D.isClosed_circles j).2).isOpen_compl
  set R : Set D.Surface := connectedComponentIn Uᶜ (D.w m) \ range D.w
  have hR : IsOpen R := hUo.connectedComponentIn.sdiff (finite_range D.w).isClosed
  have hRc : IsPreconnected R := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hUo.connectedComponentIn
    isPreconnected_connectedComponentIn (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (finite_range D.w)
  have hpR : p ∈ R := ⟨hp, fun h => by
    obtain ⟨_, _, _, hp', -⟩ := hf
    exact hp' (.inr h)⟩
  have hcU : (c.coord 0).source ⊆ Uᶜ := fun x hx h => disjoint_left.1 hdis hx (.inl (hU.le h))
  have hcR : (c.coord 0).source ⊆ R := fun x hx => by
    refine ⟨?_, fun h => disjoint_left.1 hdis hx (.inr h)⟩
    rw [connectedComponentIn_eq hm]
    refine IsPreconnected.subset_connectedComponentIn ?_ (c.point_mem 0) hcU hx
    rw [← (c.coord 0).symm_image_target_eq_source, hc]
    exact (convex_ball _ _).isPreconnected.image _ (hc ▸ (c.coord 0).continuousOn_symm)
  obtain ⟨e, he, hep, hR'⟩ := exists_diffeomorph_moving hR hRc hpR (hcR (c.point_mem 0))
  have hout : ∀ x ∈ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w, x ∉ R :=
    fun x h hx => h.elim (fun h => connectedComponentIn_subset _ _ hx.1 (hU.ge h)) hx.2
  obtain ⟨g, hg, hgf⟩ :=
    hf₁.of_diffeomorph e (fun x _ => he x) (fun x hx => hR' x (hout x hx)) hep
  obtain ⟨Φ, ho, hl, hu, hΦ⟩ := hg.exists_diffeomorph hR.isClosed_compl (fun h => h hpR) hf
  have hval : ∀ x ∉ R, Φ (oldMap c x) = f x := fun x hx => by
    rw [← hΦ x (.inr hx), hgf, hR' x hx, hold fun h => hx (hcR h)]
  refine ⟨Φ, ⟨ho, hl, hu, ?_⟩, hval⟩
  rw [← hw]
  refine ((congrArg (Φ '' ·) (range_comp (oldMap c) D.w)).trans (image_image _ _ _)).trans ?_
  exact image_congr fun x hx => hval x (hout x (.inr hx))

end FurtherProofs.RibbonDiagrams

end
