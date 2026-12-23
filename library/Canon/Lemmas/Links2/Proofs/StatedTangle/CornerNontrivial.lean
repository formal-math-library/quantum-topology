/-
The arc around a boundary puncture cuts off no half-disc, smooth or not.
-/
import Canon.Bridge.Proofs.MullerBasisProof.Bigon.CornerArcs
import Canon.Bridge.Proofs.MullerBasisProof.Corners.ArchNontrivial
import Canon.Bridge.Proofs.MullerBasisProof.Reduction.Assembly

/-!
# Corner arcs are not trivial

The official corner arcs of a surface are smooth arcs around a boundary puncture which cut off no
smooth half-disc.  On a punctured bordered surface they cut off no topological half-disc either, and
they are not homotopic into the boundary with fixed ends.

## Main results

* `Published2.Links.StatedTangle.not_isTrivialArc_of_isOrientedCorner`
-/

open Set Skein Surface
open scoped Manifold ContDiff

universe u

namespace Published2.Links.StatedTangle

section Transfer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {S' : Type*} [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) S'}

/-- An orientation preserving diffeomorphism carries corner charts to corner charts and trivial arcs
to trivial arcs. -/
theorem transfer_isOrientedCorner (Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S') (hΦ : o.Preserves o' Φ)
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedCorner o ψ)
    (h : IsTrivialArc (𝓡∂ 2) (ψ '' cornerCurve)) :
    IsOrientedCorner o' (Φ ∘ ψ) ∧ IsTrivialArc (𝓡∂ 2) ((Φ ∘ ψ) '' cornerCurve) := by
  have h₁ := IsMarkedEmbedding.of_inverse (j := Φ) (k := Φ.symm) Φ.symm_apply_apply
    Φ.apply_symm_apply Φ.contMDiff Φ.symm.contMDiff hΦ hΦ.diffeomorph_symm
  have h₂ := IsMarkedEmbedding.of_inverse (j := Φ.symm) (k := Φ) Φ.apply_symm_apply
    Φ.symm_apply_apply Φ.symm.contMDiff Φ.contMDiff hΦ.diffeomorph_symm hΦ
  refine ⟨hψ.mapEmbedding h₁ h₂ Φ.symm_apply_apply Φ.apply_symm_apply, ?_⟩
  obtain ⟨χ, hc, hi, hb, he⟩ := h
  refine ⟨Φ ∘ χ, Φ.continuous.comp hc, Φ.injective.comp_injOn hi, fun x =>
    h₁.mem_boundary_iff.trans (hb x), ?_⟩
  rw [image_comp, he, image_comp]

end Transfer

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- On a connected punctured bordered surface a corner arc cuts off no topological half-disc. -/
theorem not_isTrivialArc_of_connectedSpace [ConnectedSpace S] (hS : IsPuncturedBordered o)
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedCorner o ψ) :
    ¬ IsTrivialArc (𝓡∂ 2) (ψ '' cornerCurve) := by
  intro h
  have hbd : ((𝓡∂ 2).boundary S).Nonempty :=
    ⟨_, (hψ.2.2.2.1 _ (PuncturedHalfPlane.bd_ne_zero one_ne_zero)).2 (by
      rw [PuncturedHalfPlane.bd, PuncturedHalfPlane.pt_val_zero])⟩
  rcases hS.exists_idealTriangulation_isSmooth_or_halfPlane hbd
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) with
    ⟨F, E, lam, hlam⟩ | ⟨Φ, hΦ⟩ | ⟨V, Φ, hV, hΦ⟩
  · have : Fact (SideLeTwo lam.side) := ⟨lam.sideLeTwo⟩
    have := lam.finite_faces
    obtain ⟨Θ, hΘ, -⟩ := hlam.exists_diffeomorph_idealRealization_faceMap
    obtain ⟨h₁, h₂⟩ := transfer_isOrientedCorner Θ.symm hΘ.diffeomorph_symm hψ h
    obtain ⟨⟨f, -⟩, -⟩ := Quot.exists_rep (Θ.symm (ψ 0))
    have : Nonempty F := ⟨f⟩
    refine IsCornerChart.not_isTrivialArc_arch lam.side_surjective
      ⟨h₁.1.continuousOn, h₁.2.2.1, h₁.2.2.2.1⟩ ?_
    rwa [TwoPunctures.cornerCurve_eq_image_arch, ← image_comp] at h₂
  · exact not_isOrientedCorner_halfPlane _ (transfer_isOrientedCorner Φ hΦ hψ h).1
  · obtain rfl : V = puncturedHalfPlane := SetLike.coe_injective hV
    obtain ⟨h₁, h₂⟩ := transfer_isOrientedCorner Φ hΦ hψ h
    have hmem (b : ℝ) (hb : b ^ 2 = 1) : PuncturedHalfPlane.bd b ∈ cornerCurve := by
      simp [PuncturedHalfPlane.bd, hb]
    have hbd' (b : ℝ) (hb : b ≠ 0) :
        (Φ ∘ ψ) (PuncturedHalfPlane.bd b) ∈ (𝓡∂ 2).boundary puncturedHalfPlane :=
      (h₁.2.2.2.1 _ (PuncturedHalfPlane.bd_ne_zero hb)).2 (by simp [PuncturedHalfPlane.bd])
    refine PuncturedHalfPlane.not_pos_iff_pos_of_isClosedEmbedding h₁.2.2.1 h₁.2.2.2.1 ?_
    simpa [MullerBigon.coord_re] using MullerBigon.re_neg_iff_of_isTrivialArc h₂
      (mem_image_of_mem _ (hmem 1 (by norm_num))) (mem_image_of_mem _ (hmem (-1) (by norm_num)))
      (hbd' 1 one_ne_zero) (hbd' (-1) (by norm_num))

/-- **Corner arcs are not trivial.**  On a punctured bordered surface a corner arc cuts off no
topological half-disc. -/
theorem not_isTrivialArc_of_isOrientedCorner (hS : IsPuncturedBordered o)
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedCorner o ψ) :
    ¬ IsTrivialArc (𝓡∂ 2) (ψ '' cornerCurve) := by
  rintro ⟨χ, hc, hi, hb, he⟩
  obtain ⟨y, -, hy⟩ := he.ge (mem_image_of_mem ψ pt_mem_cornerCurve)
  let C : TopologicalSpace.Opens S := ⟨connectedComponent _,
    (isClopen_connectedComponent (ψ (PuncturedHalfPlane.pt (1 / 4) 0 (by norm_num)))).isOpen⟩
  have hC : IsClosed (C : Set S) := (isClopen_connectedComponent _).isClosed
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨r, hr⟩ := exists_isSummand_subtypeVal o C hC ⟨_, mem_connectedComponent⟩
  obtain ⟨h₁, h₂⟩ := hr.isOrientedCorner_retraction_comp hψ
    (by rw [Subtype.range_coe]; exact mem_connectedComponent)
  have hmem (x : EuclideanHalfSpace 2) : (r (χ x) : S) = χ x := by
    obtain ⟨z, hz⟩ : χ x ∈ range (Subtype.val : C → S) :=
      forall_mem_of_isClopen hc hr.isClopen_range (x₀ := y)
        (by rw [hy, Subtype.range_coe]; exact mem_connectedComponent) x
    rw [← hz, hr.leftInverse]
  refine not_isTrivialArc_of_connectedSpace (hS.restrictOpens_of_isClosed C hC
    ⟨χ 0, hmem 0 ▸ (r (χ 0)).2, (hb 0).2 rfl⟩) h₁
      ⟨r ∘ χ, hr.contMDiff_retraction.continuous.comp hc, fun a ha b hb e => hi ha hb ?_,
        fun x => ?_, ?_⟩
  · rw [← hmem a, ← hmem b]
    exact congrArg Subtype.val e
  · rw [← hr.mem_boundary_iff, ← hb x]
    exact iff_of_eq (congrArg (· ∈ (𝓡∂ 2).boundary S) (hmem x))
  · rw [image_comp, image_comp, he]

end Published2.Links.StatedTangle
