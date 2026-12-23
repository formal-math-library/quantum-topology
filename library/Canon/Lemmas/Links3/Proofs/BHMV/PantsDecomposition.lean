/-
Pants decompositions by topological curves and by smooth simple diagrams.
-/
import Canon.Lemmas.CassonGordon.Filling.OrbitSurface
import Canon.Lemmas.Checks.SurfaceCurves.Proofs.ParallelCurves

/-!
# Pants decompositions by smooth curves

A simple diagram on a closed connected oriented surface is a pants decomposition exactly when the
set of its curves is one.  The diagram is compared with smooth curves up to discs and annuli, the
set of curves with all simple closed curves up to ambient isotopy.  A further topological curve is
made smooth together with the curves of the diagram by a homeomorphism, and a diffeomorphism then
brings the curves of the diagram back to their places.

## Main results

* `Published3.Links.exists_homeomorph_smooth`: a further curve beside a simple diagram is made
  smooth by a homeomorphism that carries the diagram to itself.
* `Published3.Links.isPantsDecomposition_range_iff`: the two notions agree.
-/

open Set Function Canon
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

/-- A simple closed curve disjoint from a simple diagram is made smooth by a homeomorphism that
carries the diagram to itself. -/
theorem exists_homeomorph_smooth (o : Manifold.Orientation (𝓡 2) F) (D : SimpleDiagram (𝓡 2) F)
    {q : Set F} (hq : Surface.IsSimpleClosedCurve q) (hd : ∀ i, Disjoint q (D.component i).range) :
    ∃ (T : F ≃ₜ F) (γ : SimpleClosedCurve (𝓡 2) F), γ.range = T '' q ∧
      T '' D.support = D.support := by
  -- all curves are made smooth at once
  obtain ⟨h, L, hL⟩ := Checks.exists_homeomorph_link o
    (c := Fin.cons q fun i => (D.component i).range)
    (Fin.forall_fin_succ.2 ⟨hq, fun i => (D.component i).isSimpleClosedCurve_range⟩)
    fun i j hij => by
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact absurd rfl hij
      · exact hd _
      · exact (hd _).symm
      · exact D.disjoint fun h => hij (congrArg _ h)
  -- the homeomorphism is isotopic to a diffeomorphism
  obtain ⟨φ, V, hV, hV0, hV1⟩ := exists_diffeomorph_areIsotopic h
  let δ : Fin (D.numComponents + 1) → SimpleClosedCurve (𝓡 2) F := fun i =>
    (Export.componentCurve L i).mapDiffeomorph φ.symm
  have hδ0 : (δ 0).range = φ.symm '' (h '' q) := by
    rw [SimpleClosedCurve.range_mapDiffeomorph, Export.range_componentCurve, hL, Fin.cons_zero]
  have hδ : ∀ i, (δ (Fin.succ i)).range = φ.symm '' (h '' (D.component i).range) := fun i => by
    rw [SimpleClosedCurve.range_mapDiffeomorph, Export.range_componentCurve, hL, Fin.cons_succ]
  -- which brings the curves back up to homotopy
  have hhom : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      Surface.LoopHomotopic (D.component i).toFun fun s => δ i.succ (ε * s) := fun i => by
    have hc := (D.component i).contMDiff_toFun.continuous
    obtain ⟨ε, hε, hl⟩ := Surface.LoopHomotopic.of_range_subset_range
      (α := fun t => φ.symm (h (D.component i t))) (β := (δ i.succ).toFun)
      (φ.symm.continuous.comp (h.continuous.comp hc))
      (fun t => congrArg (fun x => φ.symm (h x)) ((D.component i).periodic t))
      (fun t t' e => (D.component i).injective_mod t t' (h.injective (φ.symm.injective e)))
      (δ i.succ).contMDiff_toFun.continuous (δ i.succ).periodic (δ i.succ).injective_mod
      (range_subset_iff.2 fun t => (hδ i).ge ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩)
    refine ⟨ε, hε, .trans ⟨fun p => φ.symm (V (projIcc (0 : ℝ) 1 zero_le_one (1 - p.1),
      D.component i p.2)).2, by fun_prop, fun t => ?_, fun t => ?_, fun u t => ?_⟩ hl⟩
    · simp [hV1]
    · simp [hV0]
    · exact congrArg (fun x => φ.symm (V (_, x)).2) ((D.component i).periodic t)
  obtain ⟨f, ⟨Φ, -, -, -, rfl, -⟩, hf⟩ :=
    exists_isCompactlyIsotopicToId_image_iUnion_eq_of_not_loopHomotopic (x := D.component)
      (y := fun i => δ i.succ) o.toOther D.disjoint
      (fun i => (D.component i).not_loopHomotopic_const_of_not_boundsDisk o.toOther
        (D.not_boundsDisc i)) (fun i j hij => by
          show Disjoint (δ i.succ).range (δ j.succ).range
          rw [hδ, hδ]
          exact disjoint_image_of_injective φ.symm.injective
            (disjoint_image_of_injective h.injective (D.disjoint hij))) hhom
  refine ⟨(h.trans φ.symm.toHomeomorph).trans (Φ 1).symm.toHomeomorph,
    (δ 0).mapDiffeomorph (Φ 1).symm, ?_, ?_⟩
  · rw [SimpleClosedCurve.range_mapDiffeomorph, hδ0, image_image, image_image]
    rfl
  · have hu : Φ 1 '' D.support = φ.symm '' (h '' D.support) := by
      rw [SimpleDiagram.support, hf]
      simp only [hδ, image_iUnion]
    refine (image_image (Φ 1).symm (fun x => φ.symm (h x)) D.support).symm.trans ?_
    rw [← image_image φ.symm h, ← hu, image_image]
    simp

/-- **Pants decompositions.**  A simple diagram on a closed connected oriented surface is a pants
decomposition exactly when the set of its curves is one. -/
theorem isPantsDecomposition_range_iff [ConnectedSpace F] (o : Manifold.Orientation (𝓡 2) F)
    (D : SimpleDiagram (𝓡 2) F) :
    Surface.IsPantsDecomposition (range fun i => (D.component i).range) ↔
      D.IsPantsDecomposition := by
  have hne : ∀ γ : SimpleClosedCurve (𝓡 2) F, γ.range.Nonempty := fun γ => ⟨γ 0, 0, rfl⟩
  -- curves that bound no disc are not contractible
  have hnc : ∀ γ : SimpleClosedCurve (𝓡 2) F, ¬ γ.BoundsDisc →
      ¬ Surface.IsContractibleCurve γ.range := fun γ hγ h => by
    obtain ⟨z, hz⟩ := Export.exists_loopHomotopic_const_of_isContractibleCurve γ h
    exact γ.not_loopHomotopic_const_of_not_boundsDisk o.toOther hγ z hz
  -- for them, isotopic means parallel
  have hiso : ∀ γ δ : SimpleClosedCurve (𝓡 2) F, ¬ γ.BoundsDisc → Disjoint γ.range δ.range →
      (Knot.AmbientIsotopic γ.range δ.range ↔ γ.CoboundAnnulus δ) := fun γ δ hγ hd =>
    Checks.ambientIsotopic_iff_coboundAnnulus o γ.isSimpleClosedCurve_range
      δ.isSimpleClosedCurve_range hd (hnc γ hγ)
  have hsub : ∀ i, (D.component i).range ⊆ D.support := fun i =>
    subset_iUnion (fun j => (D.component j).range) i
  refine ⟨fun hP => ?_, fun hD => ?_⟩
  · obtain ⟨-, hmax⟩ := hP
    obtain ⟨hmem, hpair⟩ := hmax.prop
    refine ⟨finrank_euclideanSpace_fin, fun i j hij h => ?_, fun γ hγ => ?_⟩
    · exact (hpair ⟨i, rfl⟩ ⟨j, rfl⟩ fun e => (hne (D.component i)).ne_empty (disjoint_self.1
        (by simpa only [← e] using D.disjoint hij))).2
          ((hiso _ _ (D.not_boundsDisc i) (D.disjoint hij)).2 h)
    · by_contra! hno
      have hγi : ∀ i, Disjoint γ.range (D.component i).range := fun i => hγ.mono_right (hsub i)
      have hnot : ∀ i, ¬ Knot.AmbientIsotopic γ.range (D.component i).range := fun i h =>
        hno.2 i ((hiso _ _ hno.1 (hγi i)).1 h)
      obtain ⟨i, hi⟩ := hmax.le_of_ge (y := insert γ.range (range fun i => (D.component i).range))
        ⟨forall_mem_insert.2 ⟨⟨γ.isSimpleClosedCurve_range, hnc γ hno.1⟩, hmem⟩,
          pairwise_insert.2 ⟨hpair, forall_mem_range.2 fun i _ => ⟨⟨hγi i, hnot i⟩,
            (hγi i).symm, fun h => hnot i h.symm⟩⟩⟩ (subset_insert _ _) (mem_insert _ _)
      exact (hne γ).ne_empty (disjoint_self.1 (by simpa only [hi] using hγi i))
  · obtain ⟨-, hprim, hall⟩ := hD
    obtain ⟨x⟩ : Nonempty F := inferInstance
    obtain ⟨g, hg⟩ := Knot.CassonGordon.exists_isOfType_connectedComponent o x
    refine ⟨⟨g, hg.of_homeomorph ((Homeomorph.setCongr
      (PreconnectedSpace.connectedComponent_eq_univ x)).trans (Homeomorph.Set.univ _))⟩,
      ⟨forall_mem_range.2 fun i => ⟨(D.component i).isSimpleClosedCurve_range,
        hnc _ (D.not_boundsDisc i)⟩, ?_⟩, fun Q hQ hPQ q hq => ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      have hij' : i ≠ j := fun e => hij (e ▸ rfl)
      exact ⟨D.disjoint hij', fun h =>
        hprim hij' ((hiso _ _ (D.not_boundsDisc i) (D.disjoint hij')).1 h)⟩
    · by_contra hqP
      have hqi := fun i => hQ.2 hq (hPQ ⟨i, rfl⟩) fun e => hqP ⟨i, e.symm⟩
      obtain ⟨T, γ, hγ, hT⟩ := exists_homeomorph_smooth o D (hQ.1 q hq).1 fun i => (hqi i).1
      have hγn : ¬ γ.BoundsDisc := fun h => by
        have hb : Surface.BoundsDisk (T '' q) := hγ ▸ h
        exact (hQ.1 q hq).2 ((Surface.boundsDisk_image_homeomorph T q).1 hb).isContractibleCurve
      have hγd : Disjoint γ.range D.support := by
        rw [hγ, ← hT]
        exact disjoint_image_of_injective T.injective (disjoint_iUnion_right.2 fun i => (hqi i).1)
      obtain ⟨i, hi⟩ := (hall γ hγd).resolve_left hγn
      -- the homeomorphism permutes the curves of the diagram
      have hin : ∀ (U : F ≃ₜ F), U '' D.support = D.support → ∀ k,
          ∃ l, U '' (D.component k).range ⊆ (D.component l).range := fun U hU k =>
        Surface.Annulus.subset_of_subset_iUnion
          (fun l => (D.component l).isCompact_range.isClosed) D.disjoint
          ((Surface.isSimpleClosedCurve_image_homeomorph U _).2
            (D.component k).isSimpleClosedCurve_range) ((image_mono (hsub k)).trans hU.le)
      obtain ⟨j, hj⟩ := hin T.symm ((T.toEquiv.eq_image_iff_symm_image_eq _ _).1 hT.symm) i
      obtain ⟨k, hk⟩ := hin T hT j
      have hij : (D.component i).range ⊆ T '' (D.component j).range := fun y hy =>
        ⟨T.symm y, hj ⟨y, hy, rfl⟩, T.apply_symm_apply y⟩
      obtain rfl : i = k := by
        by_contra hik
        exact disjoint_left.1 (D.disjoint hik) ⟨0, rfl⟩ (hk (hij ⟨0, rfl⟩))
      have h1 := ((hiso γ _ hγn (hγd.mono_right (hsub i))).2 hi).image T.symm
      rw [hγ, hij.antisymm hk, image_image, image_image] at h1
      exact (hqi j).2 (by simpa using h1)

end Published3.Links
