/-
Fundamental cycles of two parametrisations of one framed surface.
-/
import Canon.Lemmas.FurtherTheory.Lasagna.BoundaryHomologous
import Canon.Lemmas.Lasagna.Decomposition.SurfaceFrames

/-!
# Two parametrisations of an oriented surface

Two parametrisations of one oriented surface, whose positive bases go to its frames, differ by an
orientation-preserving homeomorphism.  So the images of their fundamental cycles differ by a
boundary and a chain on the boundary of the surface.

## Main results

* `Lasagna.Surface.exists_bases_of_frames`: the parametrisations have the same positive bases.
* `Lasagna.Surface.exists_push_eq_of_frames`: a fundamental cycle is carried over.
* `Lasagna.Surface.homologousRel_boundary_of_frames`: images of fundamental cycles.
-/

open scoped Manifold ContDiff
open Module Function Set AlgebraicTopology Filter

noncomputable section

namespace Lasagna

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] (T : Surface I W)
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {S' : Type} [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
  {oS : Manifold.Orientation (𝓡∂ 2) S} {oS' : Manifold.Orientation (𝓡∂ 2) S'}
  {j : C(S, W)} {j' : C(S', W)} {z : singularChain S 2} {z' : singularChain S' 2}

omit [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [T2Space S'] [CompactSpace S'] in
/-- At a common point two parametrisations of an oriented surface, whose positive bases go to its
frames, have positive bases with the same images. -/
theorem Surface.exists_bases_of_frames
    (hfr : ∀ s, ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) →
      ((⟨j s, mfderiv (𝓡∂ 2) I j s (b 0)⟩ : TangentBundle I W),
        (⟨j s, mfderiv (𝓡∂ 2) I j s (b 1)⟩ : TangentBundle I W)) ∈ T.frames)
    (hfr' : ∀ s, ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS'.toFun s) →
      ((⟨j' s, mfderiv (𝓡∂ 2) I j' s (b 0)⟩ : TangentBundle I W),
        (⟨j' s, mfderiv (𝓡∂ 2) I j' s (b 1)⟩ : TangentBundle I W)) ∈ T.frames)
    {s : S} {s' : S'} (hss' : j s = j' s') :
    ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) s))
      (b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) s')),
      b.orientation = oS.toFun s ∧ b'.orientation = oS'.toFun s' ∧
      ∀ k, (mfderiv (𝓡∂ 2) I j s (b k) : E) = (mfderiv (𝓡∂ 2) I j' s' (b' k) : E) := by
  obtain ⟨S₀, _, _, _, _, _, o₀, i₀, ν, hi₀, hinj₀, hd₀, -, -, -, hcar₀, -, hframes₀, -⟩ :=
    T.exists_parametrization'
  let r : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) ≃ Fin 2 :=
    finCongr finrank_euclideanSpace_fin
  let b₁ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let ba : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
    (b₁ : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)).adjustToOrientation
      (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s) r (oS.toFun s))
  let bc : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s') :=
    (b₁ : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s')).adjustToOrientation
      (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s') r (oS'.toFun s'))
  have h1 := hfr s ba (Basis.orientation_adjustToOrientation _ _)
  have h2 := hfr' s' bc (Basis.orientation_adjustToOrientation _ _)
  rw [hframes₀] at h1 h2
  obtain ⟨s₁, ba', hba', he1⟩ := h1
  obtain ⟨s₂, bc', hbc', he2⟩ := h2
  have hs₁ : j s = i₀ s₁ :=
    congrArg (fun p : TangentBundle I W × TangentBundle I W => p.1.proj) he1
  have hs₂ : j' s' = i₀ s₂ :=
    congrArg (fun p : TangentBundle I W × TangentBundle I W => p.1.proj) he2
  obtain rfl : s₁ = s₂ := hinj₀ (hs₁.symm.trans (hss'.trans hs₂))
  have hja : ∀ k, (mfderiv (𝓡∂ 2) I j s (ba k) : E) = mfderiv (𝓡∂ 2) I i₀ s₁ (ba' k) :=
    Fin.forall_fin_two.2
      ⟨congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.1.2 : E)) he1,
        congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.2.2 : E)) he1⟩
  have hjc : ∀ k, (mfderiv (𝓡∂ 2) I j' s' (bc k) : E) = mfderiv (𝓡∂ 2) I i₀ s₁ (bc' k) :=
    Fin.forall_fin_two.2
      ⟨congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.1.2 : E)) he2,
        congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.2.2 : E)) he2⟩
  -- express `ba'` in `bc'` and use the same combinations of `bc`
  let bd : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s') := ba'.map (bc'.equiv bc (Equiv.refl _))
  have hbd : ∀ k, (mfderiv (𝓡∂ 2) I j' s' (bd k) : E) = mfderiv (𝓡∂ 2) I i₀ s₁ (ba' k) := by
    have hlin : (mfderiv (𝓡∂ 2) I j' s').toLinearMap.comp
        (bc'.equiv bc (Equiv.refl _)).toLinearMap = (mfderiv (𝓡∂ 2) I i₀ s₁).toLinearMap :=
      bc'.ext fun k => ((congrArg _ (bc'.equiv_apply k bc (Equiv.refl _))).trans (hjc k) : _)
    exact fun k => (congrArg _ (Basis.map_apply ba' _ k)).trans (LinearMap.congr_fun hlin (ba' k))
  have hbdo : bd.orientation =
      _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s') r (oS'.toFun s') := by
    rw [show bd.orientation = _root_.Orientation.map (Fin 2)
      (bc'.equiv bc (Equiv.refl _)) ba'.orientation from Basis.orientation_map _ _, hba', ← hbc',
      Manifold.orientation_map_eq_of_basis _ bc' bc fun k =>
        bc'.equiv_apply k bc (Equiv.refl _)]
    exact Basis.orientation_adjustToOrientation _ _
  refine ⟨ba.reindex r.symm, bd.reindex r.symm, ?_, ?_, fun k => ?_⟩
  · rw [Basis.orientation_reindex, show ba.orientation = _ from
      Basis.orientation_adjustToOrientation _ _, ← _root_.Orientation.reindex_symm,
      Equiv.symm_apply_apply]
  · rw [Basis.orientation_reindex, hbdo, ← _root_.Orientation.reindex_symm,
      Equiv.symm_apply_apply]
  · rw [Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_symm, hja, hbd]

omit [T2Space S] [T2Space S'] in
/-- A fundamental cycle of one parametrisation of an oriented surface has the image of one of the
other parametrisation. -/
theorem Surface.exists_push_eq_of_frames (hz : Manifold.IsFundamentalCycle oS z)
    (hj : ContMDiff (𝓡∂ 2) I ∞ j) (hj' : ContMDiff (𝓡∂ 2) I ∞ j')
    (hinj : Injective j) (hinj' : Injective j')
    (hr : range j = T.carrier) (hr' : range j' = T.carrier)
    (hfr : ∀ s, ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) →
      ((⟨j s, mfderiv (𝓡∂ 2) I j s (b 0)⟩ : TangentBundle I W),
        (⟨j s, mfderiv (𝓡∂ 2) I j s (b 1)⟩ : TangentBundle I W)) ∈ T.frames)
    (hfr' : ∀ s, ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS'.toFun s) →
      ((⟨j' s, mfderiv (𝓡∂ 2) I j' s (b 0)⟩ : TangentBundle I W),
        (⟨j' s, mfderiv (𝓡∂ 2) I j' s (b 1)⟩ : TangentBundle I W)) ∈ T.frames) :
    ∃ y : singularChain S' 2, Manifold.IsFundamentalCycle oS' y ∧
      singularChainPush 2 j' y = singularChainPush 2 j z := by
  have hd := T.injective_mfderiv_of_frames hfr
  have hd' := T.injective_mfderiv_of_frames hfr'
  choose η₀ hη₀ using fun s => (hr.trans hr'.symm).subset (mem_range_self s)
  have hη₀c : Continuous η₀ := by
    rw [(j'.continuous.isClosedEmbedding hinj').isEmbedding.continuous_iff,
      show (j' : S' → W) ∘ η₀ = j from funext hη₀]
    exact j.continuous
  let η : C(S, S') := ⟨η₀, hη₀c⟩
  have hη : ∀ s, j' (η s) = j s := hη₀
  have hηinj : Injective η := fun s t h =>
    hinj ((hη s).symm.trans ((congrArg j' h).trans (hη t)))
  have hηsurj : Surjective η := fun y => by
    obtain ⟨s, hs⟩ := (hr'.trans hr.symm).subset (mem_range_self y)
    exact ⟨s, hinj' ((hη s).trans hs)⟩
  have hint : ∀ s, (𝓡∂ 2).IsInteriorPoint (η s) → (𝓡∂ 2).IsInteriorPoint s := fun s h =>
    Manifold.isInteriorPoint_of_range_subset rfl j'.continuous j.continuous hinj
      (hr'.trans hr.symm).subset (hη s) ((hj' _).mdifferentiableAt (by simp))
      ((hj s).mdifferentiableAt (by simp)) (hd' _) (hd s) h
  refine ⟨singularChainPush 2 η z, Manifold.isFundamentalCycle_iff.2 ⟨hz.1, ?_, fun y hy => ?_⟩, ?_⟩
  · rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ η (fun s hs => ?_) hz.2.1
    refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (η s)).resolve_left fun h => ?_
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint s).1 (hint s h) hs
  · obtain ⟨s, rfl⟩ := hηsurj y
    obtain ⟨hηd, hchain⟩ := Manifold.mdifferentiableAt_of_comp_eventuallyEq (Φ := (η : S → S'))
      (j' := j') (g := j) (m := s) η.continuous.continuousAt
      ((hj' (η s)).mdifferentiableAt (by simp)) ((hj s).mdifferentiableAt (by simp)) (hd' (η s))
      (Eventually.of_forall hη)
    obtain ⟨b, b', hbo, hbo', hbb⟩ := T.exists_bases_of_frames hfr hfr' (hη s).symm
    have hk : ∀ k, mfderiv (𝓡∂ 2) (𝓡∂ 2) η s (b k) = b' k := fun k =>
      hd' (η s) ((hchain (b k)).trans (hbb k))
    have hA : (mfderiv (𝓡∂ 2) (𝓡∂ 2) η s).toLinearMap = (b.equiv b' (Equiv.refl _)).toLinearMap :=
      b.ext fun k => (hk k).trans (by simp)
    refine Manifold.IsLocalCycleAt.push hz.1 η (hint s hy) hy hηd
      ⟨b.equiv b' (Equiv.refl _), fun x => (LinearMap.congr_fun hA x).symm, ?_⟩
      (fun y hy => hηinj hy) ((Manifold.isFundamentalCycle_iff.1 hz).2.2 s (hint s hy))
    show _root_.Orientation.reindex ℝ _ (finCongr _) _ = _
    rw [← hbo]
    erw [Manifold.orientation_map_eq_of_basis _ b b' (fun k => b.equiv_apply k b' (Equiv.refl _)),
      hbo']
  · rw [← singularChainPush_comp]
    exact congrArg (fun f => singularChainPush 2 f z) (ContinuousMap.ext hη)

omit [T2Space S] in
/-- Images of fundamental cycles under two parametrisations of one oriented surface are homologous
relative to the boundary of the surface. -/
theorem Surface.homologousRel_boundary_of_frames (hz : Manifold.IsFundamentalCycle oS z)
    (hz' : Manifold.IsFundamentalCycle oS' z')
    (hj : ContMDiff (𝓡∂ 2) I ∞ j) (hj' : ContMDiff (𝓡∂ 2) I ∞ j')
    (hinj : Injective j) (hinj' : Injective j')
    (hr : range j = T.carrier) (hr' : range j' = T.carrier)
    (hfr : ∀ s, ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) →
      ((⟨j s, mfderiv (𝓡∂ 2) I j s (b 0)⟩ : TangentBundle I W),
        (⟨j s, mfderiv (𝓡∂ 2) I j s (b 1)⟩ : TangentBundle I W)) ∈ T.frames)
    (hfr' : ∀ s, ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS'.toFun s) →
      ((⟨j' s, mfderiv (𝓡∂ 2) I j' s (b 0)⟩ : TangentBundle I W),
        (⟨j' s, mfderiv (𝓡∂ 2) I j' s (b 1)⟩ : TangentBundle I W)) ∈ T.frames) :
    HomologousRel T.boundary (singularChainPush 2 j z) (singularChainPush 2 j' z') := by
  obtain ⟨y, hy, hyz⟩ := T.exists_push_eq_of_frames hz hj hj' hinj hinj' hr hr' hfr hfr'
  rw [← hyz]
  exact (hy.homologousRel_boundary (m := 1) hz').push j'
    (T.mapsTo_boundary_of_frames hj' hinj' (T.injective_mfderiv_of_frames hfr') hr')

end Lasagna

end
