import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.InnerHomotopy
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.Transfer
import Canon.Lemmas.Manifold.RegularCut

/-!
# Pieces of marked surfaces

A closed part of a marked surface which is cut off along curves of the interior is a marked surface.
Arcs and homotopies of arcs in this part are arcs and homotopies of the new surface, and isotopic
diagrams of the new surface are isotopic in the whole one.

## Main definitions

* `Published.Links.IntegerLamination.IsPiece`: the inclusion of such a part.

## Main statements

* `Published.Links.IntegerLamination.exists_isPiece`
* `Published.Links.IntegerLamination.IsPiece.exists_arc`
* `Published.Links.IntegerLamination.IsPiece.exists_isInnerHomotopy`
* `Published.Links.IntegerLamination.IsPiece.isIsotopic`
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published.Links.IntegerLamination

open Canon.MarkedSurface

variable {F M : Canon.MarkedSurface} {f : F.carrier → M.carrier}

/-- The inclusion of a closed part of a marked surface, which is a marked surface itself. -/
structure IsPiece (f : F.carrier → M.carrier) : Prop where
  /-- The inclusion is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f
  /-- The part has the topology of a subspace. -/
  isEmbedding : IsEmbedding f
  /-- The inclusion is an immersion. -/
  injective_mfderiv : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x)
  /-- The part carries the orientation of the surface. -/
  isOrientationPreserving : Canon.IsOrientationPreserving F.orientation M.orientation f
  /-- A point is on the boundary of the part if it is on the old boundary or on the new one. -/
  isBoundaryPoint_iff : ∀ x, (𝓡∂ 2).IsBoundaryPoint x ↔
    (𝓡∂ 2).IsBoundaryPoint (f x) ∨ range f ∉ 𝓝 (f x)
  /-- The marked points are the old ones. -/
  mem_marked_iff : ∀ x, x ∈ F.marked ↔ f x ∈ M.marked
  /-- A curve in the part is smooth if it is a smooth curve of the surface. -/
  contMDiffWithinAt : ∀ {c : ℝ → F.carrier} {s : Set ℝ} {t : ℝ},
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun u ↦ f (c u)) s t →
      ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c s t

/-- **Cutting a marked surface.** A closed set which near each of its points contains everything or
is cut out by a regular inequality in the interior is a marked surface. -/
theorem exists_isPiece {K : Set M.carrier} (hK : IsClosed K)
    (hcut : ∀ x ∈ K, K ∈ 𝓝 x ∨ (𝓡∂ 2).IsInteriorPoint x ∧ ∃ (h : M.carrier → ℝ)
      (O : Set M.carrier), O ∈ 𝓝 x ∧ ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h O ∧ h x = 0 ∧
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x ≠ 0 ∧ ∀ y ∈ O, y ∈ K ↔ 0 ≤ h y) :
    ∃ (F : Canon.MarkedSurface) (f : F.carrier → M.carrier), IsPiece f ∧ range f = K := by
  classical
  obtain ⟨_, _, hval, hbij, hbd, hmaps⟩ := Manifold.exists_manifold_cut hcut
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  refine ⟨{ carrier := K
            orientation := M.orientation.comap Subtype.val (hval.of_le (by simp)) hbij
            marked := M.marked.subtype (· ∈ K) }, Subtype.val, ⟨hval, .subtypeVal,
    fun x ↦ (hbij x).1, M.orientation.isOrientationPreserving_comap _ (hval.of_le (by simp)) hbij,
    fun x ↦ ?_, fun x ↦ Finset.mem_subtype, fun h ↦ hmaps h⟩,
    Subtype.range_coe⟩
  rw [Subtype.range_coe]
  exact hbd x

namespace IsPiece

/-- The unmarked interior points of the part. -/
theorem mem_freePoints_iff (hf : IsPiece f) (x : F.carrier) :
    x ∈ F.freePoints ↔ f x ∈ M.freePoints ∧ range f ∈ 𝓝 (f x) := by
  rw [mem_freePoints, mem_freePoints, hf.mem_marked_iff,
    (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint, hf.isBoundaryPoint_iff, not_or, not_not,
    ← (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
  tauto

/-- Isotopic diagrams of the part are isotopic in the surface. -/
theorem isIsotopic (hf : IsPiece f) {E E' : CurveDiagram F} (h : E.IsIsotopic E')
    {D D' : CurveDiagram M} (hD : D.image = f '' E.image) (hD' : D'.image = f '' E'.image) :
    D.IsIsotopic D' := by
  refine isIsotopic_of_image_eq hf.contMDiff (fun n isArc c hc hend ↦
    isTransverseMulticurve_comp_of_injective hf.contMDiff hf.isEmbedding.injective
      hf.injective_mfderiv (fun x hx ↦ ((hf.mem_freePoints_iff x).1 hx).1) (fun x hx ↦ ?_) hc hend)
    h (fun x hx ↦ (hf.mem_marked_iff x).1 hx.2) hD hD'
  rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint] at hx ⊢
  exact fun h ↦ hx ((hf.isBoundaryPoint_iff x).2 (Or.inl h))

/-- An irreducible arc in the part is one of the new surface, provided that it ends at the new
boundary transversely. -/
theorem exists_arc (hf : IsPiece f) {D : CurveDiagram M} {i : Fin D.numCurves}
    (hD : IsSingleArc D i)
    (hin : ∀ t ∈ Ioo (0 : ℝ) 1, range f ∈ 𝓝 (D.curve i t))
    (hend : ∀ b, D.curve i (endParam b) ∈ range f)
    (hside : ∀ c : ℝ → F.carrier, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, f (c t) = D.curve i t) → ∀ b,
        range f ∉ 𝓝 (D.curve i (endParam b)) → (𝓡∂ 2).IsBoundaryPoint (c (endParam b)) →
          endVelocity F c b 0 ≠ 0) :
    ∃ (E : CurveDiagram F) (k : Fin E.numCurves), IsSingleArc E k ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f (E.curve k t) = D.curve i t) ∧ D.image = f '' E.image := by
  have hi := hD.isArc
  have hs : IsTransverseMulticurve M (fun _ : Fin 1 ↦ true) fun _ ↦ D.curve i := by
    have h := (D.single i).isTransverse
    simp only [CurveDiagram.single, hi] at h
    exact h
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, D.curve i t ∈ range f := fun t ht ↦ by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
    exacts [hend false, hend true, mem_of_mem_nhds (hin t ht)]
  choose c hc using fun t : ℝ ↦ hmem (projIcc 0 1 zero_le_one t) (Subtype.coe_prop _)
  have hce : ∀ t ∈ Icc (0 : ℝ) 1, f (c t) = D.curve i t := fun t ht ↦ by
    rw [hc, projIcc_of_mem _ ht]
  have hcs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (Icc 0 1) := fun t ht ↦
    hf.contMDiffWithinAt ((hs.contMDiffOn 0 t ht).congr hce (hce t ht))
  have hE : IsTransverseMulticurve F (fun _ : Fin 1 ↦ true) fun _ ↦ c := by
    refine isTransverseMulticurve_of_comp hf.contMDiff (fun _ h ↦ absurd h (by decide))
      (fun _ ↦ hcs) (fun _ t ht ↦ ?_) (fun _ _ b ↦ ⟨?_, fun hb ↦ ?_⟩)
      (isTransverseMulticurve_congr hs fun _ ↦ hce)
    · rw [hf.mem_freePoints_iff, hce t (Ioo_subset_Icc_self ht)]
      exact ⟨hs.mem_freePoints (i := 0) ht, hin t ht⟩
    · rw [hf.mem_marked_iff, hce _ (endParam_mem_paramDomain b)]
      exact hs.end_mem_marked (i := 0) rfl b
    · refine ((hf.isBoundaryPoint_iff _).1 hb).imp_right fun h ↦ hside c hcs hce b ?_ hb
      rwa [← hce _ (endParam_mem_paramDomain b)]
  have himg : D.component i = f '' (c '' Icc 0 1) := by
    rw [image_image, CurveDiagram.component, hi]
    exact (image_congr hce).symm
  refine ⟨⟨1, fun _ ↦ true, fun _ ↦ c, hE⟩, 0, ⟨fun j ↦ Subsingleton.elim j 0, rfl, ?_, ?_⟩,
    hce, ?_⟩
  · intro p q s hs' t ht e
    have e' := congrArg f e
    change f (c s) = f (c t) at e'
    rw [hce s (Ioo_subset_Icc_self hs'), hce t (Ioo_subset_Icc_self ht)] at e'
    exact ⟨Subsingleton.elim p q, (hD.isIrreducible.1 i i s (by rwa [hi]) t (by rwa [hi]) e').2⟩
  · rintro k ⟨g, hg, hgc, hgm⟩
    refine hD.isIrreducible.2 i ⟨f ∘ g, hf.isEmbedding.comp hg, ?_, ?_⟩
    · rw [image_comp, hgc, himg]
      rfl
    · rw [hi, image_comp]
      refine le_trans ?_ hgm
      rw [← ncard_image_of_injective _ hf.isEmbedding.injective]
      refine ncard_le_ncard ?_ ((F.marked.finite_toSet.inter_of_right _).image _)
      rintro _ ⟨⟨x, hx, rfl⟩, hxM⟩
      exact ⟨x, ⟨hx, (hf.mem_marked_iff x).2 hxM⟩, rfl⟩
  · rw [hD.image_eq, himg]
    congr 1
    exact (iUnion_const (ι := Fin 1) _).symm

/-- An inner homotopy of arcs which stays in the part is one of the new surface. -/
theorem exists_isInnerHomotopy (hf : IsPiece f) {γ γ' : ℝ → M.carrier} {H : ℝ × ℝ → M.carrier}
    (h : IsInnerHomotopy γ γ' H)
    (hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, range f ∈ 𝓝 (H (s, t)))
    {c c' : ℝ → F.carrier} (hc : ∀ t ∈ Icc (0 : ℝ) 1, f (c t) = γ t)
    (hc' : ∀ t ∈ Icc (0 : ℝ) 1, f (c' t) = γ' t) : ∃ K, IsInnerHomotopy c c' K := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H (s, t) ∈ range f := fun s hs t ht ↦ by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
    · exact ⟨c 0, (hc 0 h0).trans (h.fixed s hs false).symm⟩
    · exact ⟨c 1, (hc 1 h1).trans (h.fixed s hs true).symm⟩
    · exact mem_of_mem_nhds (hin s hs t ht)
  let P : ℝ → ℝ := fun t ↦ projIcc 0 1 zero_le_one t
  have hP : ∀ t, P t ∈ Icc (0 : ℝ) 1 := fun t ↦ Subtype.coe_prop _
  have hP' : ∀ t ∈ Icc (0 : ℝ) 1, P t = t := fun t ht ↦
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  choose K hK using fun q : ℝ × ℝ ↦ hmem (P q.1) (hP _) (P q.2) (hP _)
  have hKe : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f (K (s, t)) = H (s, t) :=
    fun s hs t ht ↦ by rw [hK, hP' s hs, hP' t ht]
  have hinj := hf.isEmbedding.injective
  refine ⟨K, (hf.isEmbedding.isInducing.continuous_iff.2 ?_).continuousOn, fun t ht ↦ hinj ?_,
    fun t ht ↦ hinj ?_, fun s hs b ↦ hinj ?_, fun s hs t ht ↦ ?_⟩
  · have hPc : Continuous P := continuous_subtype_val.comp continuous_projIcc
    exact (h.continuousOn.comp_continuous ((hPc.comp continuous_fst).prodMk
      (hPc.comp continuous_snd)) fun q ↦ ⟨hP _, hP _⟩).congr fun q ↦ (hK q).symm
  · rw [hKe 0 h0 t ht, h.zero t ht, hc t ht]
  · rw [hKe 1 h1 t ht, h.one t ht, hc' t ht]
  · have hb := endParam_mem_paramDomain b
    rw [hKe s hs _ hb, h.fixed s hs b, hc _ hb]
  · rw [hf.mem_freePoints_iff, hKe s hs t (Ioo_subset_Icc_self ht)]
    exact ⟨h.free s hs t ht, hin s hs t ht⟩

end IsPiece

end Published.Links.IntegerLamination
