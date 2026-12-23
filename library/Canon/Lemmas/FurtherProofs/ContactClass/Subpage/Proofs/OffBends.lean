/-
Bends off a closed set moved into a given piece of the surface.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Confluence
import Canon.Bridge.Proofs.Sutured.Moves.Basic
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BendOff
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.BorderedSides.BendClear

/-!
# Bends off a closed set

Off a closed set `A` of a manifold, the rest is an open manifold.  Charts, bends and compactly
supported moves pass between the two.  So a bend off `A` of a side whose frontier is connected off
`A` is moved, by an isotopy that rests on `A`, into any open piece of the frontier off `A`.

## Main results

* `FurtherProofs.ContactClass.exists_isotopy_of_isCompactlyMovable`: moves of an open part.
* `FurtherProofs.ContactClass.exists_clearBend_off`: the bend in an open piece of the frontier.
-/

open Set Metric Function Canon Canon.BirthModel Bridge.Stable TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {O : Opens M}

/-- The inverse of the inclusion of an open part is smooth. -/
theorem contMDiffOn_subtypeCoe_symm (hO : Nonempty O) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (O.openPartialHomeomorphSubtypeCoe hO).symm O := by
  intro x hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  refine (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : O))).1 ?_
  exact contMDiffAt_id.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z =>
    (O.openPartialHomeomorphSubtypeCoe hO).left_inv (mem_univ z))

variable [IsManifold (𝓡 3) ∞ M]

/-- A smooth chart restricts to the open part. -/
theorem subtypeRestr_mem_maximalAtlas (hO : Nonempty O) {ψ : OpenPartialHomeomorph M Space}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) :
    ψ.subtypeRestr hO ∈ IsManifold.maximalAtlas (𝓡 3) ∞ O := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact (contMDiffOn_of_mem_maximalAtlas hψ).comp contMDiff_subtype_val.contMDiffOn
      fun y hy => hy.2
  · refine (contMDiffOn_subtypeCoe_symm hO).comp ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mono
      fun y hy => hy.1) fun y hy => (O.openPartialHomeomorphSubtypeCoe_target hO).le hy.2

/-- A smooth chart of the open part is one of the manifold. -/
theorem subtypeCoe_symm_trans_mem_maximalAtlas (hO : Nonempty O) {φ : OpenPartialHomeomorph O Space}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ O) :
    (O.openPartialHomeomorphSubtypeCoe hO).symm.trans φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact (contMDiffOn_of_mem_maximalAtlas hφ).comp ((contMDiffOn_subtypeCoe_symm hO).mono
      fun y hy => (O.openPartialHomeomorphSubtypeCoe_target hO).le hy.1) fun y hy => hy.2
  · exact contMDiff_subtype_val.contMDiffOn.comp ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono
      fun y hy => hy.1) fun y hy => hy.2

/-- Moves with compact support in an open part extend to an isotopy that rests on the complement. -/
theorem exists_isotopy_of_isCompactlyMovable [T2Space M] {U V : Set O}
    (h : Sutured.Moves.IsCompactlyMovable U V) :
    ∃ H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × M => H a.1 a.2) ∧
      (∀ q, H 0 q = q) ∧ (∀ τ, ∀ q ∉ O, H τ q = q) ∧
      H 1 '' (Subtype.val '' U) = Subtype.val '' V := by
  induction h with
  | refl => exact ⟨fun _ => Diffeomorph.refl _ M ∞, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
      image_id _⟩
  | @tail A B _ hstep ih =>
    obtain ⟨H, hH, h0, hb, himg⟩ := ih
    obtain ⟨ψ, Y, K, hY, hψ, hK, hYK, rfl⟩ := hstep
    rcases isEmpty_or_nonempty O with hO | hO
    · exact ⟨H, hH, h0, hb, himg.trans (congrArg _ (Subsingleton.elim _ _))⟩
    obtain ⟨Φ, hΦ, hΦι, hΦid, hΦout⟩ := Manifold.exists_diffeomorph_family_extend
      (I := 𝓡 3) (J := 𝓡 3) O.isOpenEmbedding' contMDiff_subtype_val
      (fun y => by
        rw [Manifold.mfderiv_opens_subtype_val]
        exact bijective_id) hψ.contMDiff (fun s => (hψ.timeDiffeo s).bijective)
      (fun s y => ((hψ.timeDiffeo s).mfderivToContinuousLinearEquiv (by simp) y).bijective) hK
      (fun s y hy => hψ.eq_self_of_field_eq_zero hY (hYK y hy) s)
    refine ⟨fun t => (H t).trans (Φ t), hΦ.comp (contMDiff_fst.prodMk hH), fun q => ?_,
      fun τ q hq => ?_, ?_⟩
    · simp [h0, hΦid 0 (funext hψ.map_zero)]
    · simp [hb τ q hq, hΦout τ q fun ⟨y, _, hy⟩ => hq (hy ▸ y.2)]
    · rw [Diffeomorph.coe_trans, image_comp, himg, image_image, image_image]
      exact image_congr fun y _ => hΦι 1 y

/-- A locally flat set is locally flat in an open part. -/
theorem isLocallyFlat_preimage_subtypeVal {U : Set M} (hU : IsLocallyFlat U) :
    IsLocallyFlat (Subtype.val ⁻¹' U : Set O) := fun x hx => by
  have hO : Nonempty O := ⟨x⟩
  rw [← O.isOpenEmbedding'.isOpenMap.preimage_frontier_eq_frontier_preimage
    continuous_subtype_val] at hx
  obtain ⟨e, he, hxe, hex, h⟩ := hU x hx
  exact ⟨e.subtypeRestr hO, subtypeRestr_mem_maximalAtlas hO he,
    by rwa [OpenPartialHomeomorph.subtypeRestr_source], hex, fun y hy =>
      h y (by rwa [OpenPartialHomeomorph.subtypeRestr_source] at hy)⟩

/-- **Bends off a closed set move into any piece of the frontier.**  A bend off `A` of a side whose
frontier is an embedded surface, connected off `A`, is moved by an isotopy that rests on `A` to one
whose chart meets the surface in a given open piece off `A` only. -/
theorem exists_clearBend_off [T2Space M] {A : Set M} (hA : IsClosed A) {S : Type*}
    [TopologicalSpace S] {e : S → M} (he : Topology.IsEmbedding e) {U V : Set M}
    (hr : range e = frontier U) (hU : IsLocallyFlat U) (hS : IsPreconnected (e ⁻¹' A)ᶜ)
    (hUV : HandleCalculus.IsBendOff A U V) {W : Set S} (hW : IsOpen W) (hWn : W.Nonempty)
    (hWA : Disjoint W (e ⁻¹' A)) :
    ∃ (V' : Set M) (ψ : OpenPartialHomeomorph M Space) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
      (ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧ closedBall 0 128 ⊆ ψ.target ∧
        (∀ y ∈ ψ.source, (y ∈ U ↔ flat 1 (-1) (ψ y) < 0) ∧
          (y ∈ V' ↔ height 1 (-1) 0 (ψ y) < 0)) ∧
        (∀ y ∉ ψ.source, (y ∈ V' ↔ y ∈ U)) ∧ Disjoint ψ.source A) ∧
      (∀ a, e a ∈ ψ.source → a ∈ W) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × M => H a.1 a.2) ∧
      (∀ q, H 0 q = q) ∧ (∀ τ, ∀ q ∈ A, H τ q = q) ∧ H 1 '' V' = V := by
  let O : Opens M := ⟨Aᶜ, hA.isOpen_compl⟩
  obtain ⟨a₀, ha₀⟩ := hWn
  have hO : Nonempty O := ⟨e a₀, disjoint_left.1 hWA ha₀⟩
  -- the surface in the open part
  let S' : Set S := (e ⁻¹' A)ᶜ
  have : PreconnectedSpace S' := isPreconnected_iff_preconnectedSpace.1 hS
  let e' : S' → O := fun x => ⟨e x, x.2⟩
  have he' : Topology.IsEmbedding e' :=
    (he.comp Topology.IsEmbedding.subtypeVal).codRestrict O fun x => x.2
  have hr' : range e' = frontier (Subtype.val ⁻¹' U : Set O) := by
    rw [← O.isOpenEmbedding'.isOpenMap.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val, ← hr]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨⟨x, fun h => y.2 (hx ▸ h)⟩, Subtype.ext hx⟩
  obtain ⟨ψ, hψ, hψA, hball, hin, hout⟩ := hUV
  have hbend : IsBend (Subtype.val ⁻¹' U : Set O) (Subtype.val ⁻¹' V : Set O) := by
    refine ⟨ψ.subtypeRestr hO, subtypeRestr_mem_maximalAtlas hO hψ, fun y hy => ?_, fun x hx => ?_,
      fun x hx => ?_⟩
    · refine ⟨hball hy, (O.openPartialHomeomorphSubtypeCoe_target hO).ge ?_⟩
      exact disjoint_left.1 hψA (ψ.map_target (hball hy))
    · rw [OpenPartialHomeomorph.subtypeRestr_source] at hx
      exact hin x hx
    · rw [OpenPartialHomeomorph.subtypeRestr_source] at hx
      exact hout x hx
  obtain ⟨V', φ, hφ, hφb, hφin, hφout, hφW, hmov⟩ :=
    FloerTheory.BorderedSides.exists_clearBend' he' hr' (isLocallyFlat_preimage_subtypeVal hU) hbend
      (hW.preimage continuous_subtype_val) ⟨⟨a₀, disjoint_left.1 hWA ha₀⟩, ha₀⟩
  obtain ⟨H, hH, h0, hb, himg⟩ := exists_isotopy_of_isCompactlyMovable hmov
  set i := O.openPartialHomeomorphSubtypeCoe hO
  have hi : ∀ y : O, i.symm y = y := fun y => i.left_inv (mem_univ y)
  have hsrc : ∀ y : O, (y : M) ∈ (i.symm.trans φ).source ↔ y ∈ φ.source := fun y => by
    rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, hi]
    exact and_iff_right ((O.openPartialHomeomorphSubtypeCoe_target hO).ge y.2)
  have hsub : ∀ y ∈ (i.symm.trans φ).source, y ∉ A := fun y hy =>
    (O.openPartialHomeomorphSubtypeCoe_target hO).le hy.1
  have hV' : ∀ y : O, (y : M) ∈ Subtype.val '' V' ∪ U ∩ A ↔ y ∈ V' := fun y =>
    ⟨fun h => h.elim (fun ⟨z, hz, hzy⟩ => Subtype.ext hzy ▸ hz) fun h => absurd h.2 y.2,
      fun h => Or.inl ⟨y, h, rfl⟩⟩
  refine ⟨Subtype.val '' V' ∪ U ∩ A, i.symm.trans φ, H,
    ⟨subtypeCoe_symm_trans_mem_maximalAtlas hO hφ, fun y hy => ⟨hφb hy, mem_univ _⟩, fun y hy => ?_,
      fun y hy => ?_, disjoint_left.2 hsub⟩, fun a ha => ?_, hH, h0, fun τ q hq => hb τ q fun h =>
      h hq, ?_⟩
  · lift y to O using hsub y hy
    rw [hV', show (i.symm.trans φ) y = φ y from congrArg φ (hi y)]
    exact hφin y ((hsrc y).1 hy)
  · by_cases hyA : y ∈ A
    · exact ⟨fun h => h.elim (fun ⟨z, _, hzy⟩ => absurd (hzy ▸ hyA) z.2) fun h => h.1,
        fun h => Or.inr ⟨h, hyA⟩⟩
    · lift y to O using hyA
      rw [hV']
      exact hφout y fun h => hy ((hsrc y).2 h)
  · have hA' : a ∈ S' := hsub _ ha
    exact hφW ⟨a, hA'⟩ ((hsrc (e' ⟨a, hA'⟩)).1 ha)
  · rw [image_union, himg]
    have hfix : H 1 '' (U ∩ A) = U ∩ A :=
      (image_congr fun x hx => hb 1 x fun h => h hx.2).trans (image_id _)
    rw [hfix]
    ext y
    by_cases hyA : y ∈ A
    · refine ⟨fun h => h.elim (fun ⟨z, _, hzy⟩ => absurd (hzy ▸ hyA) z.2) fun h =>
        (hout y (disjoint_right.1 hψA hyA)).2 h.1, fun h =>
        Or.inr ⟨(hout y (disjoint_right.1 hψA hyA)).1 h, hyA⟩⟩
    · exact ⟨fun h => h.elim (fun ⟨z, hz, hzy⟩ => hzy ▸ hz) fun h => absurd h.2 hyA,
        fun h => Or.inl ⟨⟨y, hyA⟩, h, rfl⟩⟩

end FurtherProofs.ContactClass

end
