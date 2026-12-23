/-
Local pieces beside a wall.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.JoinMap
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.SandwichPieces

/-!
# Realised pieces beside a web

A piece in a disc right of the axis, put between two products, is realised between the unions of
its webs with one web left of the axis: by the foam beside a wall over that web.  So the map of
every realisation of the piece between such unions is the map of the piece beside the identity.

## Main results

* `FurtherProofs.SplitProduct.exists_isRealizedBy_beside`: the realisation.
* `FurtherProofs.SplitProduct.foamMap_joinMap_of_isRealizedBy`: **every realisation in a union
  keeps joins**, acting on the right factor by the map of the piece.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set
open FloerLinks.TangleMaps

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {Γ₀ Δ Δ' Θ Θ' : PlaneWeb} {U : Set (ℝ × ℝ)}

/-- Between two products the collars have heights a twelfth and a twenty-fourth. -/
theorem collars_sandwichFoam (W : FoamBetween Δ Δ') :
    (sandwichFoam W).toFoam.HasLowerCollar Δ (1 / 12) ∧
      (sandwichFoam W).toFoam.HasUpperCollar Δ' (1 / 24) := by
  have h := FloerLinks.TangleMaps.hasLowerCollar_stack _ (W.stack (FloerLinks.productFoam Δ'))
    (FloerLinks.TangleMaps.hasLowerCollar_stack _ (IsSubdivision.refl Δ).downFoam
      (collars_downFoam Δ).1)
  have h' := FloerLinks.TangleMaps.hasUpperCollar_stack (FloerLinks.productFoam Δ) _
    (FloerLinks.TangleMaps.hasUpperCollar_stack W (FloerLinks.productFoam Δ')
      (FloerLinks.TangleMaps.hasUpperCollar_stack (IsSubdivision.refl Δ').downFoam _
        (collars_downFoam Δ').2))
  rw [show (1 : ℝ) / 3 / 2 / 2 = 1 / 12 by norm_num] at h
  rw [show (1 : ℝ) / 3 / 2 / 2 / 2 = 1 / 24 by norm_num] at h'
  exact ⟨h, h'⟩

theorem webSupport_subset_half {σ : ℝ} {Γ : PlaneWeb}
    (h : ∀ e, 0 < σ * (Γ.tail e).1 ∧ 0 < σ * (Γ.head e).1) :
    webSupport Γ ⊆ {p | 0 < σ * p.1} := fun p hp => by
  obtain ⟨e, he⟩ := mem_iUnion.1 hp
  exact (convex_halfSpace_gt (σ • LinearMap.fst ℝ ℝ ℝ).isLinear 0).segment_subset
    (h e).1 (h e).2 he

/-- A piece over a half plane and walls over it lie over it. -/
theorem inHalf_of_isRealizedBy {σ : ℝ} (hU : U ⊆ {p | 0 < σ * p.1})
    (h : ∀ e, 0 < σ * (Δ.tail e).1 ∧ 0 < σ * (Δ.head e).1) {T : LocalTerm N}
    {W : FoamBetween Δ Δ'} (hT : T.IsRealizedBy U W) : InHalf σ W := by
  intro v hv
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  by_cases hall : ∀ i, (W.vertex t i).1 ∈ U
  · exact hU (hall k)
  · exact webSupport_subset_half h
      (hT.2.1 t (not_forall.1 hall) (subset_convexHull ℝ _ (mem_range_self k))).1.1

/-- The points of a union of webs. -/
theorem WebUnion.webSupport_eq (V : WebUnion Γ₀ Δ Θ) :
    webSupport Θ = webSupport Γ₀ ∪ webSupport Δ := by
  ext p
  simp only [webSupport, mem_iUnion, mem_union]
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨x | x, rfl⟩ := V.edge.surjective e <;> rw [V.tail_eq, V.head_eq] at he
    exacts [.inl ⟨x, he⟩, .inr ⟨x, he⟩]
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · exact ⟨V.edge (.inl x), by rwa [V.tail_eq, V.head_eq]⟩
    · exact ⟨V.edge (.inr x), by rwa [V.tail_eq, V.head_eq]⟩

variable (hright : U ⊆ {p | 0 < p.1})
include hright

theorem WebUnion.notMem_left (V : WebUnion Γ₀ Δ Θ) {p : ℝ × ℝ} (hp : p ∈ webSupport Γ₀) :
    p ∉ U := fun h => by
  have := webSupport_subset_half (σ := -1) (fun e => by simpa using V.left e) hp
  have := hright h
  simp at *
  linarith

/-- A union has in the disc the segments of its right web. -/
theorem WebUnion.innerSegments_eq (V : WebUnion Γ₀ Δ Θ) :
    innerSegments U Θ = innerSegments U Δ := by
  ext s
  constructor
  · rintro ⟨e, h₁, h₂, rfl⟩
    obtain ⟨x | x, rfl⟩ := V.edge.surjective e <;>
      simp only [V.tail_eq, V.head_eq, V.thickness_eq, Sum.elim_inl, Sum.elim_inr] at h₁ h₂ ⊢
    · exact absurd h₁ (V.notMem_left hright (mem_iUnion.2 ⟨x, left_mem_segment ℝ _ _⟩))
    · exact ⟨x, h₁, h₂, rfl⟩
  · rintro ⟨x, h₁, h₂, rfl⟩
    exact ⟨V.edge (.inr x), by rwa [V.tail_eq], by rwa [V.head_eq],
      by rw [V.tail_eq, V.head_eq, V.thickness_eq]; rfl⟩

/-- Its segments are clear of the disc if those of the right web are. -/
theorem WebUnion.isClearOutside (V : WebUnion Γ₀ Δ Θ) (h : IsClearOutside U Δ) :
    IsClearOutside U Θ := by
  intro e
  obtain ⟨x | x, rfl⟩ := V.edge.surjective e <;> rw [V.tail_eq, V.head_eq]
  · have hout : ∀ q ∈ segment ℝ (Γ₀.tail x) (Γ₀.head x), q ∉ U :=
      fun q hq => V.notMem_left hright (mem_iUnion.2 ⟨x, hq⟩)
    exact .inr ⟨eq_empty_iff_forall_notMem.2 fun q hq => hout q hq.1 (interior_subset hq.2),
      .inr ⟨hout _ (left_mem_segment ℝ _ _), hout _ (right_mem_segment ℝ _ _)⟩⟩
  · exact h x

/-- Unions of one web with webs that agree outside the disc agree outside it. -/
theorem WebUnion.outerSegments_eq (V : WebUnion Γ₀ Δ Θ) (V' : WebUnion Γ₀ Δ' Θ')
    (h : outerSegments U Δ = outerSegments U Δ') : outerSegments U Θ = outerSegments U Θ' := by
  have key : ∀ {A B : PlaneWeb}, WebUnion Γ₀ A B → outerSegments U B =
      {s | ∃ x, s = (Γ₀.tail x, Γ₀.head x)} ∪ outerSegments U A := fun {A B} X => by
    ext s
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨x | x, rfl⟩ := X.edge.surjective e <;> rw [X.tail_eq, X.head_eq] at he ⊢
      exacts [.inl ⟨x, rfl⟩, .inr ⟨x, he, rfl⟩]
    · rintro (⟨x, rfl⟩ | ⟨x, hx, rfl⟩)
      · refine ⟨X.edge (.inl x), .inl ?_, by rw [X.tail_eq, X.head_eq]; rfl⟩
        rw [X.tail_eq]
        exact X.notMem_left hright (mem_iUnion.2 ⟨x, left_mem_segment ℝ _ _⟩)
      · exact ⟨X.edge (.inr x), by rwa [X.tail_eq, X.head_eq],
          by rw [X.tail_eq, X.head_eq]; rfl⟩
  rw [key V, key V', h]

/-- A realisation beside an undecorated wall realises the piece. -/
theorem isRealizedBy_sideBySide {T : LocalTerm N} {F : FoamBetween Γ₀ Γ₀}
    {G : FoamBetween Δ Δ'} {hF : InHalf (-1) F} {hG : InHalf 1 G} (V : WebUnion Γ₀ Δ Θ)
    (V' : WebUnion Γ₀ Δ' Θ')
    (hl : ∃ ε ∈ Ioo (0 : ℝ) 1, F.toFoam.HasLowerCollar Γ₀ ε ∧ G.toFoam.HasLowerCollar Δ ε)
    (hu : ∃ ε ∈ Ioo (0 : ℝ) 1, F.toFoam.HasUpperCollar Γ₀ ε ∧ G.toFoam.HasUpperCollar Δ' ε)
    (hFu : IsUndecorated F) (hFs : foamSupport F = webSupport Γ₀ ×ˢ Icc (0 : ℝ) 1)
    (hT : T.IsRealizedBy U G) :
    T.IsRealizedBy U (sideBySide F G hF hG V V' hl hu) := by
  classical
  set M := sideBySide F G hF hG V V' hl hu
  set P : Union M.toFoam F.toFoam G.toFoam := sideBySideUnion V V' hl hu
  obtain ⟨hTp, hTw, hTc, hTi, site, hsite, hdec⟩ := hT
  have hvL : ∀ u, M.vertex (P.left u) = F.vertex u := fun u =>
    funext fun i => P.transL.vertex_eq u i
  have hvR : ∀ u, M.vertex (P.right u) = G.vertex u := fun u =>
    funext fun i => P.transR.vertex_eq u i
  have hsuppM : foamSupport M = webSupport Γ₀ ×ˢ Icc (0 : ℝ) 1 ∪ foamSupport G := by
    rw [← hFs]
    exact foamSupport_sideBySide V V' hl hu
  have hleft : ∀ u i, (F.vertex u i).1 ∉ U := fun u i h => by
    have := hright h
    have := hF.vertex u i
    simp at *
    linarith
  refine ⟨?_, fun t ht => ?_, ?_, hTi, fun j => P.symm.facetL (site j), fun j => ⟨?_, ?_⟩,
    fun f => ?_⟩
  · rw [hTp]
    ext p
    constructor
    · rintro ⟨u, r, hu', e, e'⟩
      exact ⟨P.right u, r, by rwa [hvR], by rwa [hvR], e'.trans (P.thicknessR u).symm⟩
    · rintro ⟨t, r, ht, e, e'⟩
      rcases P.cover t with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact absurd (ht 0) (by rw [hvL]; exact hleft u 0)
      · rw [hvR] at ht e
        exact ⟨u, r, ht, e, e'.trans (P.thicknessR u)⟩
  · rcases P.cover t with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [hvL]
      intro x hx
      have hx' : x ∈ webSupport Γ₀ ×ˢ Icc (0 : ℝ) 1 := hFs ▸ mem_iUnion.2 ⟨u, hx⟩
      exact ⟨⟨V.webSupport_eq ▸ .inl hx'.1,
        fun h => V.notMem_left hright hx'.1 (interior_subset h)⟩, hx'.2⟩
    · rw [hvR] at ht ⊢
      exact (hTw u ht).trans (prod_mono (sdiff_subset_sdiff_left
        (V.webSupport_eq ▸ subset_union_right)) subset_rfl)
  · rw [V.webSupport_eq, hsuppM]
    rintro x ⟨⟨hx | hx, hxU⟩, hz⟩
    exacts [.inl ⟨hx, hz⟩, .inr (hTc ⟨⟨hx, hxU⟩, hz⟩)]
  · exact hsuppM ▸ .inr (hsite j).1
  · intro t ht
    rcases P.cover t with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [hvL] at ht
      have hmem : T.dots[j].1 ∈ foamSupport F := mem_iUnion.2 ⟨u, ht⟩
      rw [hFs] at hmem
      exact absurd (interior_subset (hTi _ (List.getElem_mem _)))
        (V.notMem_left hright hmem.1)
    · rw [hvR] at ht
      show _ = P.symm.facetL (site j)
      rw [← (hsite j).2 u ht]
      exact (P.symm.facetL_facet u).symm
  · have cast : ∀ {m l : ℕ} (h : m = l) (S : Finset (Fin T.dots.length))
        (p : MvPolynomial.symmetricSubalgebra (Fin m) ℤ),
        (p : MvPolynomial (Fin m) ℤ) = ∏ j ∈ S, MvPolynomial.esymm (Fin m) ℤ T.dots[j].2 →
        (castDecoration h p : MvPolynomial (Fin l) ℤ) =
          ∏ j ∈ S, MvPolynomial.esymm (Fin l) ℤ T.dots[j].2 := by
      intro m l h S p hp
      subst h
      exact hp
    have hdecM : M.decoration = joinDecoration (P := F.toDecoratedFoam)
      (Q := G.toDecoratedFoam) P := rfl
    obtain ⟨g | g, rfl⟩ := P.facetEquiv.surjective f
    · show (M.decoration (P.facetL g)).1 = _
      rw [hdecM, joinDecoration_facetL, hFu g]
      refine cast (P.thickness_facetL g) _ 1 (Finset.prod_eq_one fun j hj => ?_).symm
      exact absurd (P.facetEquiv.injective (a₁ := .inr (site j)) (a₂ := .inl g)
        (Finset.mem_filter.1 hj).2) Sum.inr_ne_inl
    · show (M.decoration (P.symm.facetL g)).1 = _
      rw [hdecM, joinDecoration_facetR]
      refine cast (P.symm.thickness_facetL g) _ _ ((hdec g).trans
        (Finset.prod_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl))
      exact ⟨fun h => congrArg P.symm.facetL h, fun h => Sum.inr_injective
        (P.facetEquiv.injective (a₁ := .inr (site j)) (a₂ := .inr g) h)⟩

/-- **A piece between two products is realised beside a wall**, keeping joins. -/
theorem exists_isRealizedBy_beside (hU : StrictConvex ℝ U) (hc : IsClearOutside U Δ)
    (hc' : IsClearOutside U Δ') (hout : outerSegments U Δ = outerSegments U Δ')
    (V : WebUnion Γ₀ Δ Θ) (V' : WebUnion Γ₀ Δ' Θ') {T : LocalTerm N} {W : FoamBetween Δ Δ'}
    (hT : T.IsRealizedBy U W) :
    ∃ M : FoamBetween Θ Θ', (sandwichTerm U Δ Δ' (innerTerm U T)).IsRealizedBy U M ∧
      ∀ (hΓ : HasIntegralSplitting N Γ₀) (hΔ : HasIntegralSplitting N Δ)
        (hΔ' : HasIntegralSplitting N Δ') (x : StateSpace N ℤ Γ₀) (y : StateSpace N ℤ Δ),
        StateSpace.foamMap N ℤ M (joinMap V hΓ hΔ x y) =
          joinMap V' hΓ hΔ' x (StateSpace.foamMap N ℤ W y) := by
  have hS := isRealizedBy_sandwich hU.convex hc hc' hout (isRealizedBy_innerTerm hU hT)
    (hasInnerDots_innerTerm U T)
  set F := sandwichFoam (FloerLinks.productFoam Γ₀)
  have hFs : foamSupport F = webSupport Γ₀ ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨q, t⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨δ, hδ, hband⟩ := FloerLinks.EventValues.exists_productBands
        (FloerLinks.productFoam Γ₀)
      rw [FloerLinks.EventValues.mem_sandwichFoam_iff hδ hband ht,
        FloerLinks.foamSupport_productFoam]
      refine ⟨fun h => ⟨h.1, ht⟩, fun h => ⟨h.1, ?_⟩⟩
      obtain ⟨h₀, h₁⟩ := FloerLinks.EventValues.sandwichLevel_ends hδ
      have hm := (FloerLinks.EventValues.strictMono_sandwichLevel hδ.1).monotone
      exact ⟨h₀ ▸ hm ht.1, h₁ ▸ hm ht.2⟩
    · exact iff_of_false (fun h => ht (FloerLinks.FlatMap.snd_mem_of_mem _ h))
        fun h => ht h.2
  have hFu : IsUndecorated F := isUndecorated_stack (FloerLinks.isUndecorated_productFoam _)
    (isUndecorated_stack (FloerLinks.isUndecorated_productFoam _)
      (FloerLinks.isUndecorated_productFoam _))
  have hF : InHalf (-1) F := fun v hv => by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    have hmem : F.vertex t k ∈ webSupport Γ₀ ×ˢ Icc (0 : ℝ) 1 :=
      hFs ▸ mem_iUnion.2 ⟨t, subset_convexHull ℝ _ (mem_range_self k)⟩
    exact webSupport_subset_half (fun e => by simpa using V.left e) hmem.1
  have hG : InHalf 1 (sandwichFoam W) :=
    inHalf_of_isRealizedBy (fun p hp => by simpa using hright hp)
      (fun e => by simpa using V.right e) hS
  obtain ⟨hFl, hFh⟩ := collars_sandwichFoam (FloerLinks.productFoam Γ₀)
  obtain ⟨hGl, hGh⟩ := collars_sandwichFoam W
  have hl : ∃ ε ∈ Ioo (0 : ℝ) 1, F.toFoam.HasLowerCollar Γ₀ ε ∧
      (sandwichFoam W).toFoam.HasLowerCollar Δ ε := ⟨1 / 12, by norm_num, hFl, hGl⟩
  have hu : ∃ ε ∈ Ioo (0 : ℝ) 1, F.toFoam.HasUpperCollar Γ₀ ε ∧
      (sandwichFoam W).toFoam.HasUpperCollar Δ' ε := ⟨1 / 24, by norm_num, hFh, hGh⟩
  refine ⟨sideBySide F _ hF hG V V' hl hu,
    isRealizedBy_sideBySide hright V V' hl hu hFu hFs hS, fun hΓ hΔ hΔ' x y => ?_⟩
  rw [foamMap_joinMap V hΓ hΔ V' hΓ hΔ' (U := sideBySideUnion V V' hl hu)
    (isPlaced_sideBySideUnion V V' hl hu) (multiplies_sideBySideUnion V V' hl hu) x y,
    foamMap_sandwich, foamMap_sandwich, FloerLinks.foamMap_productFoam, LinearMap.id_apply]

/-- **Every realisation in a union acts on the right factor alone**, by the map of the piece. -/
theorem foamMap_joinMap_of_isRealizedBy (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (hc : IsClearOutside U Δ) (hc' : IsClearOutside U Δ')
    (hout : outerSegments U Δ = outerSegments U Δ') (V : WebUnion Γ₀ Δ Θ)
    (V' : WebUnion Γ₀ Δ' Θ') {T : LocalTerm N} {W : FoamBetween Δ Δ'}
    (hT : T.IsRealizedBy U W) {M : FoamBetween Θ Θ'} (hM : T.IsRealizedBy U M)
    (hΓ : HasIntegralSplitting N Γ₀) (hΔ : HasIntegralSplitting N Δ)
    (hΔ' : HasIntegralSplitting N Δ') (x : StateSpace N ℤ Γ₀) (y : StateSpace N ℤ Δ) :
    StateSpace.foamMap N ℤ M (joinMap V hΓ hΔ x y) =
      joinMap V' hΓ hΔ' x (StateSpace.foamMap N ℤ W y) := by
  obtain ⟨M₀, hM₀, hjoin⟩ := exists_isRealizedBy_beside hright hU hc hc' hout V V' hT
  have hcΘ := V.isClearOutside hright hc
  have hcΘ' := V'.isClearOutside hright hc'
  have hSM := isRealizedBy_sandwich hU.convex hcΘ hcΘ' (V.outerSegments_eq hright V' hout)
    (isRealizedBy_innerTerm hU hM) (hasInnerDots_innerTerm U T)
  rw [sandwichTerm_congr hcΘ hc hcΘ' hc' (V.innerSegments_eq hright)
    (V'.innerSegments_eq hright)] at hSM
  rw [← foamMap_sandwich, foamMap_eq_of_isRealizedBy hU hUc hSM hM₀]
  exact hjoin hΓ hΔ hΔ' x y

end FurtherProofs.SplitProduct

end
