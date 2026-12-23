import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinModelInvariance
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.RatioTwist

/-!
# Models next to the basepoint

The old piece of a model meets every region of the diagram and of the model and carries the
domains of the classes, up to constants.  A model at a point of the region of the basepoint is
carried to every stabilisation at such a point by a diffeomorphism that is the stabilisation on
the old piece outside that region (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, §10.1).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.HFInvariance.isRegionMap_oldPiece`: the old piece meets
  every region.
* `FurtherProofs.DInvariant.FloerTheory.HFInvariance.exists_class_of_oldPiece`,
  `FurtherProofs.DInvariant.FloerTheory.HFInvariance.exists_class_oldPiece`: classes with domains
  that agree on it.
* `FurtherProofs.DInvariant.FloerTheory.HFInvariance.exists_modelDiffeomorph_eqOn`: the
  diffeomorphism. -/

open scoped Manifold ContDiff

open Set Metric Function FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Degeneration

open HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer.SignedStages SymmetricProductSpace

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.HFInvariance

open FloerAnalysis.FlavourLevels PointedDiagram

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

include hc hdis in
/-- The coordinate disc lies in one region. -/
theorem coord_subset_component :
    (c.coord 0).source ⊆
      connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (c.point 0) := by
  refine IsPreconnected.subset_connectedComponentIn ?_ (c.point_mem 0) fun p hp h =>
    (circles_subset (hc := hc) (hdis := hdis) h).2 hp
  rw [← (c.coord 0).symm_image_target_eq_source, hc]
  exact (convex_ball _ _).isPreconnected.image _ (hc ▸ (c.coord 0).continuousOn_symm)

/-- **The old piece meets every region** of the diagram and of the model. -/
theorem isRegionMap_oldPiece :
    IsRegionMap (D := D) (D' := modelDiagram D c hc hdis) (oldPiece c)
      ((oldPiece c).source ∩ offCurves (range ∘ D.lower) (range ∘ D.upper)) := by
  obtain ⟨hn, hnc⟩ := neckPoint_mem (hc := hc)
  have hno : (c.coord 0).symm 1 ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    connectedComponentIn_subset _ _ (coord_subset_component (hc := hc) (hdis := hdis) hnc)
  refine ⟨fun p hp => ⟨hp.2, (oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis) hp.1).2 hp.2⟩,
    fun q hq => ?_, fun q hq => ?_⟩
  · by_cases h : q ∈ (oldPiece c).source
    · exact ⟨q, ⟨h, hq⟩, mem_connectedComponentIn hq⟩
    · refine ⟨_, ⟨hn, hno⟩, ?_⟩
      have hqc : q ∈ (c.coord 0).source := by
        by_contra h'
        exact h (mem_oldPiece_source c hc h')
      rw [← connectedComponentIn_eq (coord_subset_component (hc := hc) (hdis := hdis) hqc)]
      exact coord_subset_component (hc := hc) (hdis := hdis) hnc
  · change q ∈ modelOff D c at hq
    show ∃ p ∈ _, oldPiece c p ∈ connectedComponentIn (modelOff D c) q
    by_cases h : q ∈ (oldPiece c).target
    · have hp := (oldPiece c).map_target h
      exact ⟨_, ⟨hp, (oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis) hp).1
          (by rwa [(oldPiece c).right_inv h])⟩,
        by rw [(oldPiece c).right_inv h]; exact mem_connectedComponentIn hq⟩
    · exact ⟨_, ⟨hn, hno⟩, (isPreconnected_neckSet (hc := hc)).subset_connectedComponentIn
        (mem_neckSet_of_notMem (hc := hc) hq h)
        (neckSet_subset_offCurves (hc := hc) (hdis := hdis))
        (oldMap_mem_neckSet (oldPiece_source_subset c hn) hnc)⟩

/-- Each class of the model has a class with the same domain on the old piece, up to a constant. -/
theorem exists_class_of_oldPiece (x y : D.Generator)
    (ψ : Cls (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper
      (modelGenerator hc hdis x) (modelGenerator hc hdis y))
    (g : (modelDiagram D c hc hdis).Surface → ℤ)
    (hg : FloerAnalysis.IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ g) :
    ∃ (φ : Cls D.lower D.upper x y) (f : D.Surface → ℤ) (n : ℤ),
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        ∀ p ∈ (oldPiece c).source ∩ offCurves (range ∘ D.lower) (range ∘ D.upper),
          g (oldPiece c p) = f p + n := by
  obtain ⟨φ, f, n, hf, hold, -⟩ := exists_class_of_model hg
  exact ⟨φ, f, n, hf, fun p hp => hold p (oldPiece_source_subset c hp.1) hp.2⟩

/-- Each class has a class of the model with the same domain on the old piece. -/
theorem exists_class_oldPiece (x y : D.Generator) (φ : Cls D.lower D.upper x y)
    (f : D.Surface → ℤ) (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    ∃ (ψ : Cls (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper
        (modelGenerator hc hdis x) (modelGenerator hc hdis y))
      (g : (modelDiagram D c hc hdis).Surface → ℤ) (n : ℤ),
      FloerAnalysis.IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) ψ g ∧
        ∀ p ∈ (oldPiece c).source ∩ offCurves (range ∘ D.lower) (range ∘ D.upper),
          g (oldPiece c p) = f p + n := by
  obtain ⟨ψ, g, hg, hold, -⟩ := exists_class_model (hc := hc) (hdis := hdis) hf
  exact ⟨ψ, g, 0, hg, fun p hp => by
    rw [add_zero]
    exact hold p (oldPiece_source_subset c hp.1) hp.2⟩

variable {D' : PointedDiagram} {p : D.Surface} {f : OpenPartialHomeomorph D.Surface D'.Surface}

/-- **A model next to the basepoint is carried to a stabilisation next to it** by a diffeomorphism
that on the old piece outside the region of the basepoint, and at the basepoint, is the
stabilisation. -/
theorem exists_modelDiffeomorph_eqOn (hf : IsStabilisationMap D D' p f)
    (hw : f '' range D.w = range D'.w) (m : Fin D.k)
    (hp : p ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    (hc₁ : c.point 0 ∈
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m)) :
    ∃ Φ, (modelDiagram D c hc hdis).IsPointedDiffeomorphism D' Φ ∧
      (∀ x ∉ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m) \ range D.w,
        x ∈ (oldPiece c).source ∧ Φ (oldPiece c x) = f x) ∧
      ∀ (S : Set D.Generator) (S' : Set D'.Generator), IsStabilisedSet f S S' →
        IsImageSet Φ (modelGenerator hc hdis '' S) S' := by
  obtain ⟨f₁, hf₁, hold⟩ := exists_isStabilisationMap_modelDiagram D c hc hdis
  have := SmoothEmbedding.isManifold_real D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set U : Set D.Surface := ⋃ j, range (D.lower j) ∪ range (D.upper j) with hU
  have hUopen : IsOpen Uᶜ := (isClosed_iUnion_of_finite fun j =>
    (D.isClosed_circles j).1.union (D.isClosed_circles j).2).isOpen_compl
  set R : Set D.Surface := connectedComponentIn Uᶜ (D.w m) \ range D.w with hR'
  have hR : IsOpen R := hUopen.connectedComponentIn.sdiff (finite_range D.w).isClosed
  have hRc : IsPreconnected R := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hUopen.connectedComponentIn
    (isPreconnected_connectedComponentIn (x := D.w m))
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_range D.w)
  have hpR : p ∈ R := ⟨hp, fun h => by
    obtain ⟨_, _, _, hp', -⟩ := hf
    exact hp' (Or.inr h)⟩
  -- off `R` the old piece is the map of the model
  have hcR : (c.coord 0).source ⊆ R := fun x hx => by
    refine ⟨?_, fun h => Set.disjoint_left.1 hdis hx (Or.inr h)⟩
    rw [connectedComponentIn_eq hc₁, hU, ← offCurves_eq]
    exact coord_subset_component (hc := hc) (hdis := hdis) hx
  obtain ⟨mv, hmd, hmp, hmfix⟩ := Stab.exists_diffeomorph_moving hR hRc hpR
    (show c.point 0 ∈ R from hcR (c.point_mem 0))
  have hout : ∀ x ∈ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w, x ∉ R := by
    rintro x ((h | h) | h) hxR
    · exact connectedComponentIn_subset _ _ hxR.1 (hU ▸ iUnion_union_distrib _ _ ▸ Or.inl h)
    · exact connectedComponentIn_subset _ _ hxR.1 (hU ▸ iUnion_union_distrib _ _ ▸ Or.inr h)
    · exact hxR.2 h
  obtain ⟨g, hg, hgf⟩ := hf₁.of_diffeomorph mv (fun x _ => hmd x)
    (fun x hx => hmfix x (hout x hx)) hmp
  have hgold : ∀ x ∉ R, x ∈ (oldPiece c).source ∧ g x = oldPiece c x := fun x hx => by
    have hxc : x ∉ (c.coord 0).source := fun h => hx (hcR h)
    refine ⟨mem_oldPiece_source c hc hxc, ?_⟩
    rw [hgf x, hmfix x hx, hold hxc, coe_oldPiece]
  obtain ⟨Φ, hor, hl, hu, hΦ⟩ :=
    hg.exists_diffeomorph (z := Rᶜ) hR.isClosed_compl (fun h => h hpR) hf
  have hval : ∀ x ∉ R, x ∈ (oldPiece c).source ∧ Φ (oldPiece c x) = f x := fun x hx =>
    ⟨(hgold x hx).1, by rw [← (hgold x hx).2]; exact hΦ x (Or.inr hx)⟩
  refine ⟨Φ, ⟨hor, hl, hu, ?_⟩, hval, fun S S' hSS' h y y' q hy hy' => ?_⟩
  · show Φ '' range (oldMap c ∘ D.w) = range D'.w
    rw [← hw]
    refine ((congrArg (Φ '' ·) (range_comp (oldMap c) D.w)).trans (image_image _ _ _)).trans ?_
    refine image_congr fun x hx => ?_
    rw [← coe_oldPiece]
    exact (hval x (hout x (Or.inr hx))).2
  · obtain ⟨x, hx, -⟩ := hg.existsUnique_over y
    have hxR : ∀ a ∈ points x.1, a ∉ R := fun a ha =>
      hout a (Or.inl (Or.inl (mem_iUnion_lower_of_mem_points ha)))
    have hS₁ := isStabilisedSet_stabilisedSet hf₁ S
    have hmem : y ∈ modelGenerator hc hdis '' S ↔ x ∈ S := by
      refine Iff.trans ?_ (hS₁ x y fun a ha => ?_).symm
      · constructor
        · rintro ⟨x', hx', rfl⟩
          exact (hS₁.mem_iff_modelGenerator hold x').1 hx'
        · intro hy₁
          obtain ⟨x', rfl⟩ := (modelGenerator hc hdis).surjective y
          exact mem_image_of_mem _ ((hS₁.mem_iff_modelGenerator hold x').2 hy₁)
      · have := hx a ha
        rwa [hgf a, hmfix a (hxR a ha)] at this
    refine hmem.trans (hSS' x y' fun a ha => ?_)
    obtain ⟨i, hi⟩ := mem_points_mk.1 (hy ▸ hx a ha)
    rw [hy', ← hΦ a (Or.inr (hxR a ha)), ← hi]
    exact mem_points_mk.2 ⟨Fin.cast h.symm i, rfl⟩

end FurtherProofs.DInvariant.FloerTheory.HFInvariance

end
