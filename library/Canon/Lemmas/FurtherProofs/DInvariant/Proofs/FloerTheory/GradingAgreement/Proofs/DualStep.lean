import Canon.Lemmas.FloerTheory.GradingAgreement.DualTriangle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingDefect.Defect
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.GeneratorClasses

/-!
# Defects along a dual pair

Let two diagrams of rational homology spheres share the surface and the lower circles, let their
upper systems be dual and both meet the lower one with non-singular matrices of intersection
numbers, without triple points.  The triple is one of surgery on as many components as the genus,
and every generator of the second diagram is a corner of a triangle with any generator of the
first and the top point.  So a defect that vanishes on the first diagram vanishes on the second.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.isAttachingFamily_diagram`: the circles of
  a diagram.
* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.exists_mem_torus_of_det_ne_zero`: a
  generator from the determinant.
* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.eq_zero_of_dualPair`: the step along a dual
  pair. -/

noncomputable section

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis Manifold3

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.GradingAgreement

open _root_.FloerTheory.GradingAgreement

open FurtherProofs.DInvariant

/-- A non-singular matrix of intersection numbers gives a point of both tori. -/
theorem exists_mem_torus_of_det_ne_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {a b : Fin d → Circle → S}
    (h : (intersectionMatrix a b).det ≠ 0) :
    (torus (range ∘ a) ∩ torus (range ∘ b)).Nonempty := by
  classical
  rw [Matrix.det_apply] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hmeet : ∀ i, ∃ q : Circle × Circle, a (σ i) q.1 = b i q.2 := fun i => by
    by_contra hne
    refine hσ (smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_))
    show algebraicIntersection (a (σ i)) (b i) = 0
    rw [algebraicIntersection, show {q : Circle × Circle | a (σ i) q.1 = b i q.2} =
      ∅ from eq_empty_of_forall_notMem fun q hq => hne ⟨q, hq⟩, finsum_mem_empty]
  choose q hq using hmeet
  refine ⟨SymmetricProductSpace.mk fun i => b i (q i).2,
    ⟨fun k => b (σ.symm k) (q (σ.symm k)).2, fun k => ⟨(q (σ.symm k)).1, ?_⟩,
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, funext fun i => by simp⟩⟩,
    ⟨_, fun k => ⟨(q k).2, rfl⟩, rfl⟩⟩
  simpa using hq (σ.symm k)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

omit [CompactSpace Y] in
/-- **The circles of a diagram** are attaching families that cross transversally on a closed
surface of its genus. -/
theorem isAttachingFamily_diagram (D : AnalyticDiagram o) :
    Surface.IsOfType D.Surface (D.genus + 1 - 1) 0 0 ∧ IsAttachingFamily D.lower D.basepoint ∧
      IsAttachingFamily D.upper D.basepoint ∧ IsTransversePair D.lower D.upper := by
  have hD := D.isDiagram.isPointed
  have hι := D.isDiagram.complexStructure
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  let j : D.Surface ≃ₜ ↥(D.lowerBody ∩ D.upperBody) :=
    hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι.range_eq)
  obtain ⟨eS⟩ := hD.isHeegaardSplitting.nonempty_homeomorph_inter_standard
  obtain ⟨-, hz⟩ := hD.basepoint_mem 0
  have hpre : ∀ {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface},
      (∀ x ∈ (D.lowerBody ∩ D.upperBody) \ circleSet (fun i => D.inclusion ∘ γ i),
        ∃! i : Fin 1, D.inclusion D.basepoint ∈
          connectedComponentIn ((D.lowerBody ∩ D.upperBody) \
            circleSet (fun i => D.inclusion ∘ γ i)) x) →
      IsPreconnected (circleSet γ)ᶜ := by
    intro γ hc
    refine hι.isEmbedding.isInducing.isPreconnected_image.1 ?_
    rw [show D.inclusion '' (circleSet γ)ᶜ = (D.lowerBody ∩ D.upperBody) \
      circleSet (fun i => D.inclusion ∘ γ i) from PointedDiagram.image_compl_lifts hι fun _ _ => rfl]
    set U := (D.lowerBody ∩ D.upperBody) \ circleSet (fun i => D.inclusion ∘ γ i)
    rcases U.eq_empty_or_nonempty with hU | ⟨p, hp⟩
    · rw [hU]; exact isPreconnected_empty
    obtain ⟨-, hm, -⟩ := hc p hp
    refine isPreconnected_of_forall p fun q hq => ?_
    obtain ⟨-, hm', -⟩ := hc q hq
    refine ⟨connectedComponentIn U p, connectedComponentIn_subset _ _, mem_connectedComponentIn hp,
      ?_, isPreconnected_connectedComponentIn⟩
    rw [connectedComponentIn_eq hm, ← connectedComponentIn_eq hm']
    exact mem_connectedComponentIn hq
  refine ⟨?_, ⟨fun i => PointedDiagram.isSmoothEmbedding_lift hι (fun _ => rfl)
      (D.isDiagram.lower_isSmoothEmbedding i), fun i j hij => ha.disjoint hij,
      hpre hD.lower_component, fun hm => hz (Or.inl ?_)⟩,
    ⟨fun i => PointedDiagram.isSmoothEmbedding_lift hι (fun _ => rfl)
      (D.isDiagram.upper_isSmoothEmbedding i),
      fun i j hij => hb.disjoint hij, hpre hD.upper_component, fun hm => hz (Or.inr ?_)⟩,
    fun i j s t e => SmallTranslate.crossingSign_ne_zero (hab i j s t e)⟩
  · simpa using Surface.isOfType_of_homeomorph_standard (j.trans eS)
  all_goals
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨i, u, congrArg D.inclusion hu⟩

variable {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}

/-- **The step along a dual pair.**  Over one Riemann surface, with the same lower circles and
basepoint, let the upper systems be dual, meet the lower one with non-singular matrices and have
no common point with it; a defect that vanishes on the first diagram vanishes on the second. -/
theorem eq_zero_of_dualPair {f : DegreeFamily} (hf : GradingDefect.IsDefect f)
    (hY : IsRationalHomologySphere (𝓡 3) Y) (hY' : IsRationalHomologySphere (𝓡 3) Y')
    {D : AnalyticDiagram o} {D' : AnalyticDiagram o'} (hg : 2 ≤ D.genus)
    (h : D.genus + 1 - 1 = D'.genus + 1 - 1) {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
    (he : HasSameLowerHalf D D' e) (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
    (hdual : IsDualPair D.upper fun i => e.symm ∘ D'.upper (Fin.cast h i))
    (htr : IsTransversePair D.lower fun i => e.symm ∘ D'.upper (Fin.cast h i))
    (htriple : circleSet D.lower ∩ circleSet D.upper ∩
      circleSet (fun i => e.symm ∘ D'.upper (Fin.cast h i)) = ∅)
    (hab : (intersectionMatrix D.lower D.upper).det ≠ 0)
    (hac : (intersectionMatrix D.lower fun i => e.symm ∘ D'.upper (Fin.cast h i)).det ≠ 0)
    (h0 : ∀ t, ∀ x ∈ D.spinGenerators t, f D x = 0) :
    ∀ t, ∀ y ∈ D'.spinGenerators t, f D' y = 0 := by
  intro t' y hy
  set c := fun i => e.symm ∘ D'.upper (Fin.cast h i) with hcdef
  obtain ⟨hS, ha, hb, hx'⟩ := isAttachingFamily_diagram D
  obtain ⟨-, ha', hb', -⟩ := isAttachingFamily_diagram D'
  have hcset : (circleSet c)ᶜ = e ⁻¹' (circleSet D'.upper)ᶜ := by
    ext x
    simp only [hcdef, circleSet, mem_compl_iff, mem_preimage, mem_iUnion, mem_range, comp_apply]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨i, u, rfl⟩; exact ⟨_, u, (e.apply_symm_apply _).symm⟩
    · rintro ⟨i, u, hu⟩; exact ⟨Fin.cast h.symm i, u, by simp [hu]⟩
  have hc : IsAttachingFamily c D.basepoint := by
    refine ⟨fun i => isSmoothEmbedding_comp_surfaceDiffeomorph e.symm (hb'.1 _),
      fun i k hik => ?_, ?_, ?_⟩
    · simp only [onFun, comp_apply, hcdef, range_comp]
      exact (disjoint_image_iff (f := ⇑e.symm) e.symm.injective).2
        (hb'.2.1 fun hh => hik (Fin.cast_injective h hh))
    · rw [hcset]
      exact e.toHomeomorph.isPreconnected_preimage.2 hb'.2.2.1
    · show D.basepoint ∈ (circleSet c)ᶜ
      rw [hcset, mem_preimage, he.2.2]
      exact hb'.2.2.2
  have hT : IsPointedTriple D.lower D.upper c D.basepoint :=
    ⟨hS, ha, hb, hc, hx', htr, hdual.transverse, htriple⟩
  -- the lower circles correspond
  choose π hπ using fun j => (Set.ext_iff.1 he.2.1 (range (D'.lower j))).2 ⟨j, rfl⟩
  have hπi : Injective π := fun j k hjk => by
    by_contra hne
    exact disjoint_left.1 (ha'.2.1 hne) (mem_range_self 1)
      (show D'.lower j 1 ∈ range (D'.lower k) by
        rw [← hπ k, ← hjk, hπ j]; exact mem_range_self 1)
  have hcard : Fintype.card (Fin (D'.genus + 1 - 1)) = Fintype.card (Fin (D.genus + 1 - 1)) := by
    simp only [Fintype.card_fin]
    omega
  set π' : Fin (D'.genus + 1 - 1) ≃ Fin (D.genus + 1 - 1) :=
    Equiv.ofBijective π ((Fintype.bijective_iff_injective_and_card π).2 ⟨hπi, hcard⟩)
  -- the corner over `y`
  obtain ⟨⟨q', hq', hy'⟩, q, hq, hyq⟩ := y.2
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q' q).1 (hy'.trans hyq.symm)
  set p : Fin (D.genus + 1 - 1) → D.Surface := fun i => e.symm (q' (σ (Fin.cast h i)))
  have hp : SymmetricProductSpace.mk p ∈ torus (range ∘ D.lower) ∩ torus (range ∘ c) := by
    refine ⟨⟨fun i => e.symm (q' (π'.symm i)), fun i => ?_,
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2
        ⟨(finCongr h).trans (σ.trans π'), funext fun k => by simp [p]⟩⟩,
      ⟨p, fun i => ?_, rfl⟩⟩
    · obtain ⟨u, hu⟩ : q' (π'.symm i) ∈ range (e ∘ D.lower i) := by
        have : q' (π'.symm i) ∈ range (e ∘ D.lower (π (π'.symm i))) :=
          (hπ (π'.symm i)).symm.subset (hq' (π'.symm i))
        rwa [show π (π'.symm i) = i from π'.apply_symm_apply i] at this
      exact ⟨u, by simp [← hu]⟩
    · obtain ⟨u, hu⟩ := hq (Fin.cast h i)
      exact ⟨u, by simp [hcdef, p, hu]⟩
  obtain ⟨x, hx⟩ := exists_mem_torus_of_det_ne_zero hab
  obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators D ⟨x, hx⟩
  obtain ⟨h2, θ, hθ, ψ, F, r, hF, hr⟩ :=
    exists_dual_triangle (by omega) hT hdual hab hac hx hp
  rw [hf.twoHandles D D' t t' e h c _ ⟨x, hx⟩ y θ p ψ r F hY hY' ht hy (by omega) he hol
    (fun i u => rfl) ?_ h2 hθ hF hr]
  · exact h0 t _ ht
  · rw [← hyq]
    exact congrArg _ (funext fun k => by simp [p])

end FurtherProofs.DInvariant.FloerTheory.GradingAgreement

end
