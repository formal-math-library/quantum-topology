import Canon.Lemmas.Links2.Proofs.Sutured.Sheet.Width
import Canon.Lemmas.Topology.FiniteUnionComponents
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Sutured.DecomposingSurface

/-!
# A sheet crosses narrow annuli in arcs

The boundary of a sheet crosses the sutures of the piece transversally. So in a copy of the piece
with narrow annuli it meets each annulus in arcs that run across it and meet the suture once.

## Main results

* `Published2.Links.Sutured.isCrossingArc_of_width_lt`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Canon Canon.Sutured

namespace Published2.Links.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : _root_.Sutured.SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N} {e : M → N} {δ : ℝ}
  {P : Piece N} {φ : N → ℂ}

/-- The part of the boundary of a sheet where the suture function is small consists of arcs on which
the suture function is the parameter, one for each common point with the sutures. -/
theorem exists_arcs (hc : γ.IsSideCopy o₀ P.height P.sign e) (C : CutCollar P φ) (hδ : 0 < δ)
    (hm : δ < C.margin) :
    ∃ κ : ↥(P.rim φ ∩ P.sutures) → Icc (-1 : ℝ) 1 → M, (∀ q, Continuous (κ q)) ∧
      (∀ q t, κ q t ∈ (𝓡∂ 3).boundary M ∧ φ (e (κ q t)) = 1 ∧ P.sign (e (κ q t)) = δ * t) ∧
      Pairwise (onFun Disjoint fun q => range (κ q)) ∧
      ∀ x ∈ (𝓡∂ 3).boundary M, φ (e x) = 1 → |P.sign (e x)| ≤ δ → ∃ q, x ∈ range (κ q) := by
  have hm0 := C.margin_pos
  have hmem : ∀ t : Icc (-1 : ℝ) 1, δ / C.margin * t.1 ∈ Ioo (-1 : ℝ) 1 := fun t => by
    refine abs_lt.1 ?_
    rw [abs_mul, abs_of_pos (div_pos hδ hm0)]
    exact (mul_le_of_le_one_right (div_pos hδ hm0).le (abs_le.2 t.2)).trans_lt
      ((div_lt_one hm0).2 hm)
  let b : ↥(P.rim φ ∩ P.sutures) → Icc (-1 : ℝ) 1 → P.edge := fun q t =>
    C.band (⟨q.1, q.2.2⟩, ⟨δ / C.margin * t.1, hmem t⟩)
  choose κ hκb hκ using fun (q : ↥(P.rim φ ∩ P.sutures)) t =>
    (hc.image_boundary.superset (b q t).2 : (b q t).1 ∈ e '' (𝓡∂ 3).boundary M)
  have hbc : ∀ q, Continuous (b q) := fun q =>
    C.isOpenEmbedding_band.continuous.comp (continuous_const.prodMk
      ((continuous_const.mul continuous_subtype_val).subtype_mk _))
  refine ⟨κ, fun q => hc.isEmbedding.continuous_iff.2 ?_, fun q t => ⟨hκb q t, ?_, ?_⟩, ?_, ?_⟩
  · exact (funext (hκ q) : e ∘ κ q = fun t => (b q t).1) ▸ continuous_subtype_val.comp (hbc q)
  · rw [hκ, C.apply_band _ _ (Or.inl ?_)]
    · exact q.2.1.2
    · have := q.2.1.2
      simp [this, C.width_pos]
  · rw [hκ, C.sign_band, ← mul_assoc, mul_div_cancel₀ _ hm0.ne']
  · intro q q' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    have h := C.isOpenEmbedding_band.injective (Subtype.ext ((hκ q' t').symm.trans
      ((congrArg e ht').trans (hκ q t))))
    exact hne (Subtype.ext (congrArg (fun p => (p.1 : N)) h).symm)
  · intro x hx h1 hs
    have h0 : e x ∈ P.edge := hc.image_boundary.subset (mem_image_of_mem e hx)
    obtain ⟨⟨q, s⟩, hq⟩ := C.mem_range_band ⟨e x, h0⟩ (hs.trans_lt hm)
    have hwin : C.band (q, s) ∈ range C.window :=
      ⟨(⟨e x, h0, h1⟩, ⟨0, by norm_num⟩), Subtype.ext ((C.window_zero _).trans
        (congrArg Subtype.val hq).symm)⟩
    have hq1 : φ q.1 = 1 := by
      rw [← C.apply_band q s (Or.inr hwin), hq]
      exact h1
    have hsign : P.sign (e x) = C.margin * s := by
      rw [← C.sign_band q s, hq]
    have ht : C.margin / δ * s.1 ∈ Icc (-1 : ℝ) 1 := by
      refine abs_le.1 ?_
      rw [div_mul_eq_mul_div, ← hsign, abs_div, abs_of_pos hδ]
      exact (div_le_one hδ).2 hs
    refine ⟨⟨q.1, ⟨q.2.1, hq1⟩, q.2⟩, ⟨_, ht⟩, hc.isEmbedding.injective ?_⟩
    have h : (⟨δ / C.margin * (C.margin / δ * s.1), hmem ⟨_, ht⟩⟩ : Ioo (-1 : ℝ) 1) = s :=
      Subtype.ext (by field_simp)
    rw [hκ]
    exact (congrArg (fun r => (C.band (q, r)).1) h).trans (congrArg Subtype.val hq)

/-- **The sheet crosses narrow annuli in arcs**: each component of its part in an annulus is an arc
that runs from edge to edge and meets the suture once. -/
theorem isCrossingArc_of_width_lt (hc : γ.IsSideCopy o₀ P.height P.sign e) (hφ : P.IsSheet φ)
    (C : CutCollar P φ) (hw : IsWidth γ P.sign e δ) (hm : δ < C.margin) (i : Fin γ.numAnnuli)
    {y : M} (hy : y ∈ e ⁻¹' P.sheet φ ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) :
    _root_.Sutured.IsCrossingArc γ i
      (connectedComponentIn (e ⁻¹' P.sheet φ ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y) := by
  have : ConnectedSpace (Icc (-1 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc (by norm_num))
  obtain ⟨κ, hκc, hκ, hκd, hκs⟩ := exists_arcs hc C hw.pos hm
  set A : Fin γ.numAnnuli → Set M := fun j => γ.collar j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
  have hA : ∀ j, IsClosed (A j) := fun j => by
    refine (IsCompact.image ?_ (γ.collar j).contMDiff.continuous).isClosed
    rw [show {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 by ext; simp]
    exact isCompact_univ.prod isCompact_Icc
  have hAb : ∀ j, A j ⊆ (𝓡∂ 3).boundary M := fun j =>
    (image_subset_range _ _).trans (γ.collar_subset j)
  have hAd : Pairwise (onFun Disjoint A) := fun j k hjk =>
    (γ.collar_disjoint hjk).mono (image_subset_range _ _) (image_subset_range _ _)
  have hκA : ∀ q, range (κ q) ⊆ ⋃ j, A j := fun q => range_subset_iff.2 fun t => by
    refine (hw.mem_annuli_iff hc (hκ q t).1).2 ?_
    rw [(hκ q t).2.2, abs_mul, abs_of_pos hw.pos]
    exact mul_le_of_le_one_right hw.pos.le (abs_le.2 t.2)
  have hsub : ∀ q, (range (κ q) ∩ A i).Nonempty → range (κ q) ⊆ A i := fun q h =>
    (isPreconnected_range (hκc q)).subset_of_subset_iUnion_of_pairwise_disjoint hA hAd (hκA q) h
  have hQ : Finite ↥(P.rim φ ∩ P.sutures) := hφ.finite_rim_inter_sutures
  have hK : e ⁻¹' P.sheet φ ∩ A i =
      ⋃ q : {q // (range (κ q) ∩ A i).Nonempty}, range (κ q.1) := by
    ext x
    constructor
    · rintro ⟨⟨-, hx⟩, hxA⟩
      obtain ⟨q, hq⟩ := hκs x (hAb i hxA) hx
        ((hw.mem_annuli_iff hc (hAb i hxA)).1 (mem_iUnion.2 ⟨i, hxA⟩))
      exact mem_iUnion.2 ⟨⟨q, x, hq, hxA⟩, hq⟩
    · intro hx
      obtain ⟨q, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨⟨hc.range_eq.subset (mem_range_self _), (hκ q.1 t).2.1⟩, hsub q.1 q.2 ⟨t, rfl⟩⟩
  obtain ⟨q, hq⟩ := mem_iUnion.1 (hK ▸ hy)
  rw [show connectedComponentIn (e ⁻¹' P.sheet φ ∩ A i) y = range (κ q.1) by
    rw [hK]
    exact connectedComponentIn_iUnion_eq_of_pairwise_disjoint
      (K := fun q : {q // (range (κ q) ∩ A i).Nonempty} => range (κ q.1))
      (fun q => isConnected_range (hκc q.1)) (fun q => (isCompact_range (hκc q.1)).isClosed)
      (fun q q' h => hκd fun h' => h (Subtype.ext h')) hq]
  have hinj : Injective (κ q.1) := fun t t' h => by
    have := congrArg (fun x => P.sign (e x)) h
    simp only [(hκ _ _).2.2] at this
    exact Subtype.ext (mul_left_cancel₀ hw.pos.ne' this)
  -- a point of the arc in the coordinates of the annulus
  have hcoord : ∀ t, ∃ z, κ q.1 t = γ.collar i (z, t.1) := fun t => by
    obtain ⟨⟨z, r⟩, hr, hzr⟩ := hsub q.1 q.2 ⟨t, rfl⟩
    have h1 := (hκ q.1 t).2.2
    rw [← hzr, hw.apply_collar i z r hr] at h1
    exact ⟨z, by rw [← hzr, ← mul_left_cancel₀ hw.pos.ne' h1]⟩
  let h : unitInterval ≃ₜ range (κ q.1) :=
    (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm.trans
      ((hκc q.1).isClosedEmbedding hinj).isEmbedding.toHomeomorph
  have hh : ∀ s, (h s : M) = κ q.1 ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm s) := fun s => rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz⟩ := hcoord ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm 0)
    obtain ⟨z', hz'⟩ := hcoord ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm 1)
    refine ⟨h, z, z', ?_, ?_⟩
    · rw [hh, hz]
      simp
    · rw [hh, hz']
      norm_num
  · obtain ⟨z, hz⟩ := hcoord ⟨0, by norm_num⟩
    refine ⟨z, ⟨_, hz⟩, ?_⟩
    rintro z' ⟨t, ht⟩
    have h0 : δ * t.1 = δ * 0 := by
      rw [← (hκ q.1 t).2.2, ht]
      exact hw.apply_collar i z' 0 (by norm_num)
    have ht0 : t = ⟨0, by norm_num⟩ := Subtype.ext (mul_left_cancel₀ hw.pos.ne' h0)
    rw [ht0, hz] at ht
    exact (congrArg Prod.fst ((γ.collar_isEmbedding i).injective ht)).symm

end Published2.Links.Sutured

end
