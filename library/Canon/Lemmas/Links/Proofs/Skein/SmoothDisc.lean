import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Surface.SmoothCurveTopology
import Canon.Lemmas.SurfaceDiagram.SmoothDisc
import Canon.Other.Proofs.Lemmas.Manifold.Inward.Reflect
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscNeighbourhood

/-!
# A smooth curve that bounds a disc bounds a smooth disc

A smooth simple closed curve in the interior of a surface that is the boundary circle of a
topologically embedded closed disc is the boundary circle of a smoothly embedded one. The disc lies
in a smooth copy of the plane, where the smooth Schoenflies theorem applies.

## Main results

* `Published.Links.SmoothDisc.exists_plane_of_disc`: the copy of the plane.
* `Published.Links.SmoothDisc.boundsSmoothDisk_iff_boundsDisk`: the theorem.
-/

noncomputable section

open Set Metric Function TopologicalSpace Topology
open scoped Manifold ContDiff

namespace Published.Links.SmoothDisc

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [T2Space F] in
/-- A compact set of interior points of a surface lies in an open set of interior points that is
second countable. -/
theorem exists_secondCountable_nhd {K : Set F} (hK : IsCompact K)
    (hint : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x) :
    ∃ U : Opens F, K ⊆ U ∧ (∀ x ∈ U, (𝓡∂ 2).IsInteriorPoint x) ∧ SecondCountableTopology U := by
  obtain ⟨t, ht, hKt⟩ := hK.elim_nhds_subcover (fun x => (chartAt (EuclideanHalfSpace 2) x).source)
    fun x _ => (chartAt (EuclideanHalfSpace 2) x).open_source.mem_nhds (mem_chart_source _ x)
  let V : Opens F := ⟨⋃ x ∈ t, (chartAt (EuclideanHalfSpace 2) x).source,
    isOpen_biUnion fun x _ => (chartAt (EuclideanHalfSpace 2) x).open_source⟩
  let W : Opens F := ⟨(𝓡∂ 2).interior F, (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)⟩
  have := (𝓡∂ 2).secondCountableTopology
  have hV : SecondCountableTopology V := by
    refine ChartedSpace.secondCountable_of_countable_cover (H := EuclideanHalfSpace 2)
      (s := {v : V | (v : F) ∈ t}) (eq_univ_of_forall fun v => ?_)
      (t.countable_toSet.preimage Subtype.val_injective)
    obtain ⟨x, hx, hv⟩ := mem_iUnion₂.1 v.2
    exact mem_iUnion₂.2 ⟨⟨x, mem_iUnion₂.2 ⟨x, hx, mem_chart_source _ x⟩⟩, hx,
      by rwa [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]⟩
  refine ⟨V ⊓ W, fun x hx => ⟨hKt hx, hint x hx⟩, fun x hx => hx.2, ?_⟩
  exact (IsEmbedding.inclusion (inf_le_left : V ⊓ W ≤ V)).secondCountableTopology

/-- An embedded closed disc of interior points of a surface lies in the image of a smooth open
embedding of the plane. -/
theorem exists_plane_of_disc {f : closedBall (0 : ℂ) 1 → F} (hf : IsEmbedding f)
    (hint : ∀ z, (𝓡∂ 2).IsInteriorPoint (f z)) :
    ∃ Θ : ℂ → F, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ Θ ∧ Injective Θ ∧ range f ⊆ range Θ := by
  classical
  obtain ⟨U, hU, hUi, _⟩ := exists_secondCountable_nhd (isCompact_range hf.continuous)
    (by rintro _ ⟨z, rfl⟩; exact hint z)
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hpc : Canon.HasPlaneCharts U := fun x => by
    obtain ⟨e, he⟩ :=
      (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 2) (x : F)).1 (hUi x x.2)
    exact ⟨(e.subtypeRestr ⟨x⟩).trans L.symm.toHomeomorph.toOpenPartialHomeomorph, by
      simpa [OpenPartialHomeomorph.subtypeRestr_source] using he⟩
  let g : ℂ → U := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then ⟨f ⟨z, h⟩, hU ⟨_, rfl⟩⟩
    else ⟨f ⟨0, mem_closedBall_self zero_le_one⟩, hU ⟨_, rfl⟩⟩
  have hgf : ∀ z (h : z ∈ closedBall (0 : ℂ) 1), (g z : F) = f ⟨z, h⟩ := fun z h => by
    simp only [g, dif_pos h]
  have hg : Canon.IsDiscMap g :=
    { continuousOn := IsInducing.subtypeVal.continuousOn_iff.2
        (continuousOn_iff_continuous_domRestrict.2 (hf.continuous.congr fun z => (hgf z z.2).symm))
      injOn := fun z hz w hw h => congrArg Subtype.val
        (hf.injective ((hgf z hz).symm.trans ((congrArg Subtype.val h).trans (hgf w hw)))) }
  obtain ⟨Ψ, hΨ, hgΨ, -⟩ := hg.exists_isOpenEmbedding_plane hpc isOpen_univ (subset_univ _)
  have hΨ' : IsOpenEmbedding (Subtype.val ∘ Ψ) := U.isOpen.isOpenEmbedding_subtypeVal.comp hΨ
  let D : Opens F := ⟨range (Subtype.val ∘ Ψ), hΨ'.isOpen_range⟩
  obtain ⟨φ⟩ := Canon.nonempty_diffeomorph_plane (I := 𝓡∂ 2) (D := D)
    ⟨hΨ'.isEmbedding.toHomeomorph.symm.trans L.toHomeomorph⟩
  let ψ := L.toDiffeomorph.trans φ
  refine ⟨Subtype.val ∘ ψ, fun z => (ψ.isLocalDiffeomorph z).comp (K := 𝓡∂ 2) (P := F)
    (D.isLocalDiffeomorph_val (ψ z)), Subtype.val_injective.comp ψ.injective, ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [range_comp, show range ψ = univ from ψ.toEquiv.range_eq_univ, image_univ, Subtype.range_val]
  obtain ⟨w, hw⟩ := hgΨ (mem_image_of_mem g z.2)
  exact ⟨w, (congrArg Subtype.val hw).trans (hgf z z.2)⟩

/-- A smooth simple closed curve in the image of a smooth open embedding of the plane is the image
of a smooth simple closed curve of the plane. -/
theorem exists_isLoop_comp_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {Θ : ℂ → M} (hΘ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ Θ) (hi : Injective Θ) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hper : ∀ t, γ (t + 1) = γ t)
    (himm : ∀ t, Injective (mfderiv 𝓘(ℝ, ℝ) I γ t))
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hr : range γ ⊆ range Θ) :
    ∃ c : ℝ → ℂ, Canon.PlaneCurves.IsLoop c ∧ ∀ t, Θ (c t) = γ t := by
  choose c hc using fun t => hr (mem_range_self t)
  have hcγ : Θ ∘ c = γ := funext hc
  have he : IsOpenEmbedding Θ :=
    .of_continuous_injective_isOpenMap hΘ.contMDiff.continuous hi hΘ.isOpenMap
  have hcc : Continuous c := he.isInducing.continuous_iff.2 (hcγ ▸ hγ.continuous)
  have hcs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ c := fun t =>
    (hΘ (c t)).contMDiffAt_of_comp_o hcc.continuousAt (hcγ ▸ hγ t)
  refine ⟨c, ⟨hcs.contDiff, fun t => hi ?_, fun s t h => ?_, fun t h => ?_⟩, hc⟩
  · rw [hc, hc, hper]
  · exact hinj s t (by rw [← hc, ← hc, h])
  · have hd : mfderiv 𝓘(ℝ, ℝ) I γ t =
        (mfderiv 𝓘(ℝ, ℂ) I Θ (c t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c t) := by
      rw [← hcγ]
      exact mfderiv_comp t ((hΘ (c t)).mdifferentiableAt (by simp))
        (hcs.mdifferentiableAt (by simp))
    have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c t (1 : ℝ) = 0 := by
      rw [mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv (f := c) (x := t)).trans h
    refine one_ne_zero (α := ℝ) (himm t (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) ?_)
    rw [hd]
    exact (congrArg (mfderiv 𝓘(ℝ, ℂ) I Θ (c t)) h0).trans
      ((map_zero _).trans (map_zero _).symm)

/-- The image of the unit circle under a smooth open embedding of the plane bounds a smooth
disc. -/
theorem boundsSmoothDisk_image_sphere {Θ : ℂ → F} (hΘ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ Θ)
    (hi : Injective Θ) : Surface.BoundsSmoothDisk (Θ '' sphere 0 1) := by
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hL : IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ (Θ ∘ L) := fun x =>
    (L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x).comp (K := 𝓡∂ 2) (P := F)
      (hΘ (L x))
  have he : IsOpenEmbedding (Θ ∘ L) :=
    .of_continuous_injective_isOpenMap hL.contMDiff.continuous (hi.comp L.injective) hL.isOpenMap
  let e := he.toOpenPartialHomeomorph (Θ ∘ L)
  refine ⟨e.symm, ?_, hL.contMDiff.contMDiffOn, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    refine ((hL x).contMDiffAt_comp_iff_o.1 ?_).contMDiffWithinAt
    exact contMDiffAt_id.congr_of_eventuallyEq (.of_forall fun y => e.left_inv (mem_univ y))
  · exact subset_univ _
  · show Θ '' sphere 0 1 = (Θ ∘ L) '' sphere 0 1
    rw [image_comp, L.image_sphere, map_zero]

/-- **A smooth curve that bounds a disc bounds a smooth disc.** A smooth simple closed curve in the
interior of a surface is the boundary circle of an embedded closed disc, `Surface.BoundsDisk`,
exactly when it is that of a smoothly embedded one, `Surface.BoundsSmoothDisk`. -/
theorem boundsSmoothDisk_iff_boundsDisk {C : Set F} (hC : Surface.IsSmoothSimpleClosedCurve C) :
    Surface.BoundsSmoothDisk C ↔ Surface.BoundsDisk C := by
  refine ⟨fun h => h.boundsDisk, ?_⟩
  rintro ⟨f, hf, hfC⟩
  obtain ⟨γ, hγ, hper, himm, hinj, hint, rfl⟩ := hC
  classical
  -- the points of the disc are interior points of the surface
  let g : ℂ → F := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, h⟩
    else f ⟨0, mem_closedBall_self zero_le_one⟩
  have hg : ∀ z (h : z ∈ closedBall (0 : ℂ) 1), g z = f ⟨z, h⟩ := fun z h => dif_pos h
  have hgc : ContinuousOn g (closedBall 0 1) :=
    continuousOn_iff_continuous_domRestrict.2 (hf.continuous.congr fun z => (hg z z.2).symm)
  have hgi : InjOn g (closedBall 0 1) := fun z hz w hw h =>
    congrArg Subtype.val (hf.injective ((hg z hz).symm.trans (h.trans (hg w hw))))
  have hball := (Canon.isOpen_image_and_interior_of_injOn (I := 𝓡∂ 2)
    (by simp [Complex.finrank_real_complex]) isOpen_ball (hgc.mono ball_subset_closedBall)
    (hgi.mono ball_subset_closedBall)).2
  have hfint : ∀ z, (𝓡∂ 2).IsInteriorPoint (f z) := fun z => by
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hz | hz
    · exact hg z z.2 ▸ hball z (mem_ball_zero_iff.2 hz)
    · obtain ⟨t, ht⟩ := hfC.le (mem_image_of_mem f hz)
      exact ht ▸ hint t
  obtain ⟨Θ, hΘ, hi, hr⟩ := exists_plane_of_disc hf hfint
  obtain ⟨c, hc, hcγ⟩ := exists_isLoop_comp_eq hΘ hi hγ hper himm hinj
    (hfC.symm.subset.trans ((image_subset_range _ _).trans hr))
  obtain ⟨T, -, hT⟩ := hc.exists_motion_image_sphere
  let Φ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    ⟨⟨T.toFun 1, T.invFun 1, T.left_inv 1, T.right_inv 1⟩, T.contMDiff_toFun_apply 1,
      T.contMDiff_invFun_apply 1⟩
  have hΘΦ : range γ = (Θ ∘ Φ) '' sphere 0 1 := by
    rw [image_comp, show Φ '' sphere 0 1 = range c from hT, ← range_comp]
    exact congrArg range (funext hcγ).symm
  rw [hΘΦ]
  exact boundsSmoothDisk_image_sphere (fun z => (Φ.isLocalDiffeomorph z).comp (K := 𝓡∂ 2) (P := F)
    (hΘ (Φ z))) (hi.comp Φ.injective)

end Published.Links.SmoothDisc
