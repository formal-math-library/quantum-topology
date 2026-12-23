/-
The fibres at the Seifert vertices of the tree of a least cut.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.CommonFibre
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.KleinNormal
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.LeastCut
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.SeifertPieces
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.KleinSlope

/-!
# The fibres of a least cut

The fibre of a Seifert vertex of the tree of a least cut is the fibre of each fibration of its
piece.  So the fibres of two neighbouring Seifert vertices have no common power: their tori would be
superfluous.  The same is true for the two neighbours of a Klein vertex.  A common power would span
a normal subgroup of the group of the twisted line bundle over the Klein bottle, and this piece has
a fibration with that fibre.

## Main results

* `UniversalPairing.mk_eq_of_isVertexFibre`: the fibre of a Seifert vertex.
* `UniversalPairing.IsLeastCut.mk_ne_mk_of_adj`: neighbouring Seifert vertices.
* `UniversalPairing.IsLeastCut.mk_ne_mk_of_isKleinVertex`: the neighbours of a Klein vertex.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open Manifold3 (IsTorusDecomposition SeifertFibration)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers

namespace UniversalPairing

section Leaves

variable {M : Type} [TopologicalSpace M] {C : TwoSidedCut M} {x₀ : M}
  {hB : torusBoundary M ⊆ C.surfaceᶜ}
  (hT : IsTorusTree (FundamentalGroup M x₀) (torusTree C x₀ hB))
  {v : Piece x₀ C.surfaceᶜ ⊕ Piece x₀ (torusBoundary M)}
include hT

/-- A Seifert vertex is not over a boundary torus. -/
theorem IsSeifertVertex.exists_inl {t : FundamentalGroup M x₀}
    (hv : IsSeifertVertex (torusTree C x₀ hB) v t) : ∃ v₀, v = .inl v₀ := by
  rcases v with v | b
  · exact ⟨v, rfl⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := hv.exists_not_commute
  have hfix : ∀ g : FundamentalGroup M x₀, g • (.inr b : Piece x₀ C.surfaceᶜ ⊕ _) = .inr b →
      g • (.inl (leafVertex x₀ hB b) : _ ⊕ Piece x₀ (torusBoundary M)) =
        .inl (leafVertex x₀ hB b) := fun g hg => by
    rw [Sum.smul_inl, ← leafVertex_smul, show g • b = b from Sum.inr_injective hg]
  exact (hxy (hT.isCommutativeTree.commute (a := .inr b) (b := .inl (leafVertex x₀ hB b)) rfl x y
    hx (hfix x hx) hy (hfix y hy))).elim

/-- A Klein vertex is not over a boundary torus. -/
theorem IsKleinVertex.exists_inl
    (hv : IsKleinVertex (FundamentalGroup M x₀) (torusTree C x₀ hB) v) : ∃ v₀, v = .inl v₀ := by
  rcases v with v | b
  · exact ⟨v, rfl⟩
  obtain ⟨k, a, hk, ha, hka, -⟩ := hv
  have hka' := hT.smul_adj k ha
  rw [hk] at hka'
  have hone : ∀ {a}, (torusTree C x₀ hB).Adj (.inr b) a → a = .inl (leafVertex x₀ hB b) := by
    rintro (a | a) ha
    exacts [congrArg Sum.inl (Eq.symm ha), ha.elim]
  exact (hka ((hone hka').trans (hone ha).symm)).elim

end Leaves

section Fibre

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {C : TwoSidedCut M} {F : FibrationChoice M} {x₀ : M}
  {𝒯 : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (hC : C.surface = ⋃₀ 𝒯)
  (hint : range C.collar ⊆ (𝓡∂ 3).interior M) {hB : torusBoundary M ⊆ C.surfaceᶜ}
  (hT : IsTorusTree (FundamentalGroup M x₀) (torusTree C x₀ hB))
  (hP : ∀ {x : M}, x ∈ cutSet C.collar → IsTorusPiece C x)
include h hC hint hT hP

/-- **The fibre of a Seifert vertex** is that of each fibration of its piece, up to powers. -/
theorem mk_eq_of_isVertexFibre {v : Piece x₀ C.surfaceᶜ} {t t' : FundamentalGroup M x₀}
    (hv : IsSeifertVertex (torusTree C x₀ hB) (.inl v) t) (ht' : IsVertexFibre C F v t') :
    PowerClass.mk t' = .mk t := by
  obtain ⟨x, hx, γ, ⟨S⟩, u, rfl, hu, rfl⟩ := ht'
  have hPx := hP hx
  obtain ⟨hX, hbd⟩ := hPx.isToralPiece_of_boundary h hC hint hx
    (hPx.subset_torusBoundary h hC hint hx S)
  have hf := exists_torusTree_planes hPx hint hx γ
  rw [← hbd] at hf
  obtain ⟨f, hadj, hinj, hsurj, hequiv⟩ := hf
  rcases isSeifertVertex_or_isKleinVertex hX hu (hPx.pieceHom_injective hx γ)
    (range_pieceHom_inl hx γ) hadj hinj hsurj hequiv with hv' | hv' | hcomm
  · exact hv'.mk_eq hv
  · obtain ⟨c, -⟩ := hv.exists_fibreClass
    exact ((hv'.isEmpty_fibreClass hT).false c).elim
  · obtain ⟨a, b, ha, hb, hab⟩ := hv.exists_not_commute
    rw [← mem_stabilizer_iff, ← range_pieceHom_inl hx γ] at ha hb
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact (hab ((hcomm a b).map _)).elim

/-- A Seifert vertex has a fibre for each choice of fibrations. -/
theorem exists_isVertexFibre {v : Piece x₀ C.surfaceᶜ} {t : FundamentalGroup M x₀}
    (hv : IsSeifertVertex (torusTree C x₀ hB) (.inl v) t) (F : FibrationChoice M) :
    ∃ t', IsVertexFibre C F v t' ∧ PowerClass.mk t' = .mk t := by
  obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
  have hS := (hP hx).nonempty_seifertFibration hx γ hT (.inl ⟨t, hv⟩)
  have := (hP hx).compactSpace
  have := (hP hx).connectedSpace
  obtain ⟨u, hu⟩ := exists_isOrbitClass (F _ hS) (pieceBase hx)
  have ht : IsVertexFibre C F (Piece.of (cutSet_subset_compl C hx) (qmk γ)) (pieceHom hx γ u) :=
    ⟨x, hx, γ, hS, u, rfl, hu, rfl⟩
  exact ⟨_, ht, mk_eq_of_isVertexFibre h hC hint hT hP hv ht⟩

/-- **A normal subgroup at a Klein vertex** is spanned by the fibre of a fibration, up to powers. -/
theorem exists_isVertexFibre_of_normal {s v : Piece x₀ C.surfaceᶜ}
    (hs : IsKleinVertex (FundamentalGroup M x₀) (torusTree C x₀ hB) (.inl s))
    (hsv : (C.graph x₀).Adj s v) {a : FundamentalGroup M x₀} (ha : a ≠ 1) (has : a • s = s)
    (hfix : ∀ z, (torusTree C x₀ hB).Adj (.inl s) z → a • z = z)
    (hn : ∀ g, g • s = s → g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a⁻¹) :
    ∃ (F : FibrationChoice M) (t : FundamentalGroup M x₀),
      IsVertexFibre C F s t ∧ PowerClass.mk t = .mk a := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨d, r, hr, hr0, rfl⟩ : ∃ (d : Piece x₀ C.surface) (r : ℝ) (_ : r = 1 ∨ r = -1)
      (hr0 : r ≠ 0), C.side hr0 d = s := by
    rcases (C.graph_adj_iff exists_nhds_loops_null).1 hsv with ⟨d, hd, -⟩ | ⟨d, -, hd⟩
    exacts [⟨d, -1, .inr rfl, by norm_num, hd⟩, ⟨d, 1, .inl rfl, one_ne_zero, hd⟩]
  obtain ⟨y, hy, p, rfl⟩ := d.exists_of
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  set z := C.collar (⟨y, hy⟩, r) with hz
  have hzc : z ∈ cutSet C.collar := mem_cutSet_end C.isOpenEmbedding ⟨y, hy⟩ hr
  set γ : Path x₀ z :=
    q.trans ((C.fibrePath ⟨y, hy⟩ 0 r).cast (C.collar_zero ⟨y, hy⟩).symm rfl)
  have hrep : C.side hr0 (Piece.of hy (qmk q)) =
      Piece.of (cutSet_subset_compl C hzc) (qmk γ) := by
    rw [C.side_of, C.out_eq, ← Path.Homotopic.Quotient.mk_trans]
  rw [hrep] at hs has hfix hn ⊢
  have hPz := hP hzc
  obtain ⟨S₀⟩ := hPz.nonempty_seifertFibration hzc γ hT (.inr hs)
  obtain ⟨hX, hbd⟩ := hPz.isToralPiece_of_boundary h hC hint hzc
    (hPz.subset_torusBoundary h hC hint hzc S₀)
  have hb : pieceBase hzc ∈ Canon.manifoldBoundary 3 ↥(piece C z) := by
    rw [hbd]
    exact .inl ⟨(⟨y, hy⟩, r), hr, rfl⟩
  have hf := exists_torusTree_planes hPz hint hzc γ
  rw [← hbd] at hf
  obtain ⟨f, hadj, hinj, -, hequiv⟩ := hf
  have hφ := hPz.pieceHom_injective hzc γ
  let w := Piece.of hb (qmk (Path.refl (pieceBase hzc)))
  -- the group of the boundary torus has finite index
  obtain ⟨k, b, hk, -, -, hall, c, hc, -, hck⟩ := hs
  have : Finite (Piece (pieceBase hzc) (Canon.manifoldBoundary 3 ↥(piece C z))) :=
    Finite.of_injective (fun w => (⟨f w, hall _ (hadj w)⟩ : ({b, k • b} : Set _)))
      fun w w' e => hinj (congrArg Subtype.val e)
  have : Finite (FundamentalGroup ↥(piece C z) (pieceBase hzc) ⧸ stabilizer _ w) :=
    Finite.of_injective _ (MulAction.orbitEquivQuotientStabilizer _ w).symm.injective
  have hvb : IsVirtuallyBoundary ↥(piece C z) :=
    isVirtuallyBoundary_of_finiteIndex w Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨k, rfl⟩ := exists_pieceHom_eq hzc (Sum.inl_injective hk)
  obtain ⟨c, rfl⟩ := exists_pieceHom_eq hzc (Sum.inl_injective hc)
  obtain ⟨a, rfl⟩ := exists_pieceHom_eq hzc has
  have haw : a • w = w := hinj (by rw [hequiv, hfix _ (hadj w)])
  rw [Piece.smul_mk_eq_iff] at haw
  obtain ⟨α, hα⟩ := haw
  have hmem : a ∈ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(Canon.manifoldBoundary 3 ↥(piece C z), ↥(piece C z))) ⟨pieceBase hzc, hb⟩).range := by
    refine ⟨α, ?_⟩
    rw [← hα, MonoidHom.comp_apply]
    exact ((MulEquiv.symm_apply_eq _).2
      (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).symm).symm
  obtain ⟨S, u, i, j, hu, hi, hj, hrel⟩ := exists_seifertFibration_of_normal_plane hX
    S₀.isOrientableManifold hvb ⟨pieceBase hzc, hb⟩ ⟨c, k, fun hck' => hck (hck'.map _).eq⟩ (a := a)
    (fun hf => hT.not_isOfFinOrder ha ((pieceHom hzc γ).isOfFinOrder hf)) hmem
    fun g => (hn _ (pieceHom_smul hzc γ g)).imp
      (fun e => hφ (by rw [map_mul, map_mul, map_inv]; exact e))
      fun e => hφ (by rw [map_mul, map_mul, map_inv, map_inv]; exact e)
  refine ⟨fun P hP => if e : piece C z = P then e ▸ S else hP.some, pieceHom hzc γ u,
    ⟨z, hzc, γ, ⟨S⟩, u, rfl, ?_, rfl⟩, PowerClass.mk_eq_mk.2 ⟨j, i, hj, hi, ?_⟩⟩
  · simp only [dif_pos]
    exact hu
  · rw [← map_zpow, hrel, map_zpow]

end Fibre

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {C : TwoSidedCut M} {x₀ : M} (h : IsLeastCut C)
  (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
  (hinj : Canon.IsPi1Injective (Canon.manifoldBoundary 3 M))
  {hB : torusBoundary M ⊆ C.surfaceᶜ} [Infinite (FundamentalGroup M x₀)]
  {s v w : Piece x₀ C.surfaceᶜ ⊕ Piece x₀ (torusBoundary M)} {t t' : FundamentalGroup M x₀}
include h hM hirr hinj

omit [Infinite (FundamentalGroup M x₀)] in
/-- The pieces of a least cut with two neighbouring vertices. -/
theorem IsLeastCut.isTorusPiece_of_adj (hvw : (torusTree C x₀ hB).Adj v w) {x : M}
    (hx : x ∈ cutSet C.collar) : IsTorusPiece C x ∧
      (Nonempty (SeifertFibration ↥(piece C x)) → IsToralPiece ↥(piece C x)) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hint := h.range_subset_interior
  obtain ⟨𝒯, h, -, hC⟩ := h
  have hne : (C.surface ∪ Canon.manifoldBoundary 3 M).Nonempty := by
    have hleaf : Piece x₀ (torusBoundary M) →
        (C.surface ∪ Canon.manifoldBoundary 3 M).Nonempty := fun b =>
      have ⟨y, hy, _⟩ := b.exists_of
      ⟨y, .inr hy.1⟩
    rcases v with v | b
    · rcases w with w | b
      · obtain ⟨d⟩ : Nonempty (Piece x₀ C.surface) := by
          rcases (C.graph_adj_iff exists_nhds_loops_null).1 hvw with ⟨d, -⟩ | ⟨d, -⟩ <;>
            exact ⟨d⟩
        obtain ⟨y, hy, -⟩ := d.exists_of
        exact ⟨y, .inl hy⟩
      · exact hleaf b
    · exact hleaf b
  have hP := UniversalPairing.isTorusPiece hM hirr hinj h hne hC hint hx
  exact ⟨hP, fun ⟨S⟩ => (hP.isToralPiece_of_boundary h hC hint hx
    (hP.subset_torusBoundary h hC hint hx S)).1⟩

/-- **Neighbouring Seifert vertices** of a least cut have different fibres. -/
theorem IsLeastCut.mk_ne_mk_of_adj (hvw : (torusTree C x₀ hB).Adj v w)
    (hv : IsSeifertVertex (torusTree C x₀ hB) v t)
    (hw : IsSeifertVertex (torusTree C x₀ hB) w t') : PowerClass.mk t ≠ .mk t' := fun e => by
  have hint := h.range_subset_interior
  have hP := fun {x : M} => h.isTorusPiece_of_adj (x := x) hM hirr hinj hvw
  obtain ⟨𝒯, h, hleast, hC⟩ := h
  have hT := isTorusTree_torusTree hM hirr hinj h hC hB x₀
  obtain ⟨v, rfl⟩ := hv.exists_inl hT
  obtain ⟨w, rfl⟩ := hw.exists_inl hT
  have hP' := fun {x : M} (hx : x ∈ cutSet C.collar) => (hP hx).1
  let F : FibrationChoice M := fun _ h => h.some
  obtain ⟨τ, hτ, hτt⟩ := exists_isVertexFibre h hC hint hT hP' hv F
  obtain ⟨τ', hτ', hτt'⟩ := exists_isVertexFibre h hC hint hT hP' hw F
  obtain ⟨m, n, hm, hn, hmn⟩ := PowerClass.mk_eq_mk.1 e
  have hfix : ∀ {u : Piece x₀ C.surfaceᶜ} {s : FundamentalGroup M x₀} (i : ℤ),
      IsSeifertVertex (torusTree C x₀ hB) (.inl u) s → s ^ i • u = u := fun i hu =>
    mem_stabilizer_iff.1 (zpow_mem (mem_stabilizer_iff.2 (Sum.inl_injective hu.smul_eq)) i)
  refine hT.not_isOfFinOrder hv.ne_one (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, ?_⟩)
  exact eq_one_of_isVertexFibre hM h hleast hC hP' (fun hx => (hP hx).2) hvw (hfix m hv)
    (hmn ▸ hfix n hw) hτ hτ' (hτt.trans (PowerClass.mk_zpow _ hm).symm)
    (hτt'.trans (e.symm.trans (PowerClass.mk_zpow _ hm).symm))

/-- **The neighbours of a Klein vertex** of a least cut have different fibres. -/
theorem IsLeastCut.mk_ne_mk_of_isKleinVertex
    (hs : IsKleinVertex (FundamentalGroup M x₀) (torusTree C x₀ hB) s)
    (hsv : (torusTree C x₀ hB).Adj s v) (hsw : (torusTree C x₀ hB).Adj s w) (hvw : v ≠ w)
    (hv : IsSeifertVertex (torusTree C x₀ hB) v t)
    (hw : IsSeifertVertex (torusTree C x₀ hB) w t') : PowerClass.mk t ≠ .mk t' := fun e => by
  have hint := h.range_subset_interior
  have hP := fun {x : M} => h.isTorusPiece_of_adj (x := x) hM hirr hinj hsv
  obtain ⟨𝒯, h, hleast, hC⟩ := h
  have hT := isTorusTree_torusTree hM hirr hinj h hC hB x₀
  obtain ⟨s, rfl⟩ := hs.exists_inl hT
  obtain ⟨v, rfl⟩ := hv.exists_inl hT
  obtain ⟨w, rfl⟩ := hw.exists_inl hT
  have hP' := fun {x : M} (hx : x ∈ cutSet C.collar) => (hP hx).1
  obtain ⟨a, ha, hat, has, hav, haw, hn⟩ := hs.exists_normal hT hsv hsw hvw hv.smul_eq hw.smul_eq
    hv.ne_one e fun g hg => by
      obtain ⟨τ, hτ, hτt⟩ := exists_isVertexFibre h hC hint hT hP' hv fun _ h => h.some
      have hτg := hτ.smul g
      rw [show g • v = w from Sum.inl_injective hg] at hτg
      rw [← mk_eq_of_isVertexFibre h hC hint hT hP' hw hτg, ← PowerClass.smul_mk,
        ← PowerClass.smul_mk, hτt]
  have hfix : ∀ z, (torusTree C x₀ hB).Adj (.inl s) z → a • z = z := fun z hz => by
    rcases (hs.exists_swap hT hsv hsw hvw).2 z hz with rfl | rfl
    exacts [hav, haw]
  obtain ⟨F, σ, hσ, hσa⟩ := exists_isVertexFibre_of_normal h hC hint hT hP' hs hsv ha
    (Sum.inl_injective has) hfix fun g hg => hn g (congrArg Sum.inl hg)
  obtain ⟨τ, hτ, hτt⟩ := exists_isVertexFibre h hC hint hT hP' hv F
  exact ha (eq_one_of_isVertexFibre hM h hleast hC hP' (fun hx => (hP hx).2) hsv
    (Sum.inl_injective has) (Sum.inl_injective hav) hσ hτ hσa (hτt.trans hat.symm))

end UniversalPairing
