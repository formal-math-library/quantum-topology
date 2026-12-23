/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.HQFT.UnderlyingBordism
import Canon.Lemmas.Manifold.SeamDiffeomorph
import Canon.Lemmas.HQFT.SeamCollar

/-!
# A gluing of X-cobordisms as a gluing of collared bordisms

The collared bordism of a glued X-cobordism, its ends read through the diffeomorphisms of the
gluing, is a gluing of the bordisms of the pieces.  The two inclusions can be taken equal to those
of the given gluing near any closed set of interior points of the first piece.

## Main definitions

* `ShortProofs.SurgeryHQFT.attachedBordism`: the bordism of the second piece, attached.
* `ShortProofs.SurgeryHQFT.gluedBordism`: the bordism of the composite, its ends read on the
  pieces.

## Main results

* `ShortProofs.SurgeryHQFT.exists_bordismGluing`: the gluing of collared bordisms.
-/

open Set Topology Filter Function Manifold HQFT DefectTQFT DefectTQFT.SurgeryHQFT
open scoped Manifold ContDiff

universe v

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- An X-homeomorphism preserves the orientations of the closed surfaces. -/
theorem preserves_xHomeomorph {M N : XManifold.{0} X x 2} (f : M.XHomeomorph N) :
    (toClosedSurface M).orientation.Preserves (toClosedSurface N).orientation f.toDiffeomorph :=
  (ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 f.isPreserving

/-- The points of the bottom of a collar are those of the form `(0, y)`. -/
theorem image_collar_bottom {N Z : Type*} {c : EuclideanHalfSpace 1 × N → Z} {i : N → Z}
    (hc : ∀ y, c (halfLineMk 0, y) = i y) : c '' {p | p.1.1 0 = 0} = range i := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [eq_halfLineMk_zero_prod hp]
    exact ⟨p.2, (hc _).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(halfLineMk 0, y), by simp [halfLineMk], hc y⟩

variable {W₀ W₁ W : XCobordism.{0} X x 2} {f : W₀.xBase₁.XHomeomorph W₁.xBase₀}

/-- The bordism of the second piece with its incoming end read on the first piece. -/
def attachedBordism (f : W₀.xBase₁.XHomeomorph W₁.xBase₀) :
    BordismB (toClosedSurface W₀.xBase₁) (toClosedSurface W₁.xBase₁) :=
  BordismB.relabelIn (M' := toClosedSurface W₀.xBase₁) (cobordismBordism W₁) f.toDiffeomorph
    (preserves_xHomeomorph f)

variable (g : XCobordism.Gluing W₀ W₁ W f)

/-- The bordism of the composite with its ends read on the pieces. -/
def gluedBordism :
    BordismB (toClosedSurface W₀.xBase₀) (toClosedSurface W₁.xBase₁) :=
  ((cobordismBordism W).relabelIn g.base₀.toDiffeomorph
      (preserves_xHomeomorph g.base₀)).relabelOut g.base₁.toDiffeomorph.symm
    ((preserves_xHomeomorph g.base₁).diffeomorph_symm)

/-- The incoming end of the glued bordism is that of the first piece, carried. -/
theorem gluedBordism_inCollar (y : W₀.xBase₀.M) :
    (gluedBordism g).inCollar (halfLineMk 0, y) = g.j₀ (W₀.incl₀ y) :=
  (cobordismBordism_inCollar W _).trans (g.incl₀_comp y).symm

/-- The outgoing end of the glued bordism is that of the second piece, carried. -/
theorem gluedBordism_outCollar (y : W₁.xBase₁.M) :
    (gluedBordism g).outCollar (halfLineMk 0, y) = g.j₁ (W₁.incl₁ y) :=
  (cobordismBordism_outCollar W _).trans (g.incl₁_comp y).symm

/-- Off the seam the first inclusion is an orientation preserving local diffeomorphism. -/
theorem isLocalDiffeomorphAt_gluing₀ {w : W₀.W} (hw : w ∉ range W₀.incl₁) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ g.j₀ w ∧
      W₀.orientation.toOrientation.PreservesAt W.orientation.toOrientation g.j₀ w := by
  refine ⟨isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary g.contMDiff₀
    ⟨injective_mfderiv_of_isPreserving g.isPreserving₀ w, ?_⟩ ?_,
    (ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 g.isPreserving₀ w⟩
  · exact LinearMap.surjective_of_injective
      (f := (show EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) from
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g.j₀ w).toLinearMap)
      (injective_mfderiv_of_isPreserving g.isPreserving₀ w)
  · filter_upwards [W₀.isClosedEmbedding₁.isClosed_range.isOpen_compl.mem_nhds hw] with y hy hb
    obtain ⟨m, rfl⟩ := (W₀.range_union.symm.subset hb).resolve_right hy
    exact W.range_union.subset (Or.inl ⟨_, (g.incl₀_comp m).symm⟩)

/-- Off the seam the second inclusion is an orientation preserving local diffeomorphism. -/
theorem isLocalDiffeomorphAt_gluing₁ {w : W₁.W} (hw : w ∉ range W₁.incl₀) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ g.j₁ w ∧
      W₁.orientation.toOrientation.PreservesAt W.orientation.toOrientation g.j₁ w := by
  refine ⟨isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary g.contMDiff₁
    ⟨injective_mfderiv_of_isPreserving g.isPreserving₁ w, ?_⟩ ?_,
    (ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 g.isPreserving₁ w⟩
  · exact LinearMap.surjective_of_injective
      (f := (show EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) from
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g.j₁ w).toLinearMap)
      (injective_mfderiv_of_isPreserving g.isPreserving₁ w)
  · filter_upwards [W₁.isClosedEmbedding₀.isClosed_range.isOpen_compl.mem_nhds hw] with y hy hb
    obtain ⟨m, rfl⟩ := (W₁.range_union.symm.subset hb).resolve_left hy
    exact W.range_union.subset (Or.inr ⟨_, (g.incl₁_comp m).symm⟩)

include g in
/-- Collars of the middle bases whose images fit into a smooth two-sided collar. -/
theorem exists_fitting_collars :
    ∃ (c₀ : EuclideanHalfSpace 1 × W₀.xBase₁.M → W₀.W)
      (c₁ : EuclideanHalfSpace 1 × W₀.xBase₁.M → W₁.W),
      (IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c₀ ∧ Injective c₀ ∧
        ∀ y, c₀ (halfLineMk 0, y) = W₀.incl₁ y) ∧
      (IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c₁ ∧ Injective c₁ ∧
        ∀ y, c₁ (halfLineMk 0, y) = W₁.incl₀ (f.toDiffeomorph y)) ∧
      ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
        (fun p : ℝ × W₀.xBase₁.M => if p.1 ≤ 0 then g.j₀ (c₀ (halfLineMk (-p.1), p.2))
          else g.j₁ (c₁ (halfLineMk p.1, p.2))) (0, y) := by
  by_cases hne : Nonempty W₀.base₁.M
  · obtain ⟨b, c₀, c₁, hb, h₀, i₀, h₁, i₁, e₀, e₁, hh⟩ := exists_seamBicollar g
    refine ⟨c₀, c₁, ⟨h₀, i₀, e₀⟩, ⟨h₁, i₁, e₁⟩, fun y => ?_⟩
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hb (0, y)) (Eventually.of_forall ?_)
    rintro ⟨t, z⟩
    by_cases ht : t ≤ 0
    · exact ((hh z t).1 ht).trans (if_pos ht).symm
    · exact ((hh z t).2 (not_le.1 ht).le).trans (if_neg ht).symm
  · let V := attachedBordism f
    exact ⟨(cobordismBordism W₀).outCollar, V.inCollar,
      ⟨(cobordismBordism W₀).isLocalDiffeomorph_outCollar,
        (cobordismBordism W₀).injective_outCollar, cobordismBordism_outCollar W₀⟩,
      ⟨V.isLocalDiffeomorph_inCollar, V.injective_inCollar,
        fun y => cobordismBordism_inCollar W₁ _⟩,
      fun y => (hne ⟨y⟩).elim⟩

/-- The pieces carried by diffeomorphisms that fix the middle bases meet in the seam. -/
theorem gluing_eq_iff (φ₀ : W₀.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W₀.W)
    (φ₁ : W₁.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W₁.W)
    (h₀ : ∀ y, φ₀ (W₀.incl₁ y) = W₀.incl₁ y)
    (h₁ : ∀ y, φ₁ (W₁.incl₀ y) = W₁.incl₀ y) (w₀ : W₀.W) (w₁ : W₁.W) :
    g.j₀ (φ₀ w₀) = g.j₁ (φ₁ w₁) ↔
      ∃ y, w₀ = W₀.incl₁ y ∧ w₁ = W₁.incl₀ (f.toDiffeomorph y) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := g.range_inter.subset ⟨⟨_, rfl⟩, ⟨_, h.symm⟩⟩
    exact ⟨y, φ₀.injective ((g.isClosedEmbedding₀.injective hy).symm.trans (h₀ y).symm),
      φ₁.injective ((g.isClosedEmbedding₁.injective (h.symm.trans (hy.symm.trans (g.glue y)))).trans
        (h₁ _).symm)⟩
  · rintro ⟨y, rfl, rfl⟩
    exact (congrArg g.j₀ (h₀ y)).trans ((g.glue y).trans (congrArg g.j₁ (h₁ _).symm))

/-- A collar of a closed face is straightened onto another by a diffeomorphism of the manifold
which preserves the orientation and is the identity near a closed set off the face. -/
theorem exists_diffeomorph_straightening_collar {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [CompactSpace N]
    [BoundarylessManifold J N]
    {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I 1 Y] [T2Space Y]
    {c c' : EuclideanHalfSpace 1 × N → Y}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hcinj : Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c') (hc'inj : Injective c')
    (h0 : ∀ y, c (halfLineMk 0, y) = c' (halfLineMk 0, y))
    {oY : Orientation I Y} {oP : Orientation ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N)}
    (hco : oP.Preserves oY c') {K : Set Y} (hK : IsClosed K)
    (hK0 : ∀ y, c' (halfLineMk 0, y) ∉ K) :
    ∃ Φ : Y ≃ₘ^∞⟮I, I⟯ Y, oY.Preserves oY Φ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N,
        halfLineCoord p.1 < ε → Φ (c p) = c' p) ∧
      ∀ w ∈ K, (Φ : Y → Y) =ᶠ[𝓝 w] id := by
  have hcont : Continuous c' := hc'.contMDiff.continuous
  obtain ⟨δ, hδ, hδK⟩ := exists_forall_halfLineCoord_lt_mem
    (hK.isOpen_compl.preimage hcont) hK0
  have hδ' : 0 < δ / 2 := half_pos hδ
  have hA : IsClosed (c' '' ({p | halfLineCoord p ≤ δ / 2} ×ˢ univ)) :=
    (((isCompact_halfLineCoord_le _).prod isCompact_univ).image hcont).isClosed
  obtain ⟨Φ, ε, hε, hnear, hout, hor⟩ := exists_diffeomorph_comp_collar_eq hc hcinj
    (isLocalDiffeomorph_shrunkCollar hc' hδ') (injective_shrunkCollar hc'inj hδ') fun y => by
      refine (h0 y).trans (shrunkCollar_of_lt (p := (halfLineMk 0, y)) hδ' ?_).symm
      show halfLineCoord (halfLineMk 0) < δ / 2 / 4
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      linarith
  refine ⟨Φ, hor oY oP (hco.shrunkCollar hc' hδ'), ⟨min ε (δ / 2 / 4),
    lt_min hε (by linarith), fun p hp => (hnear p (hp.trans_le (min_le_left _ _))).trans
      (shrunkCollar_of_lt hδ' (hp.trans_le (min_le_right _ _)))⟩, fun w hw => ?_⟩
  filter_upwards [hA.isOpen_compl.mem_nhds fun ⟨p, ⟨hp, _⟩, e⟩ =>
    hδK p (lt_of_le_of_lt hp (by linarith)) (e.symm ▸ hw)] with z hz
  refine hout z fun ⟨q, hq⟩ => hz ⟨_, ⟨?_, mem_univ _⟩, hq⟩
  exact (halfLineCoord_halfLineMap_shrink_lt hδ' q.1).le

/-- **The gluing of the collared bordisms** of a gluing of X-cobordisms: its first inclusion
agrees with the given one near a closed set of interior points. -/
theorem exists_bordismGluing {K : Set W₀.W} (hK : IsClosed K)
    (hK' : Disjoint K ((𝓡∂ (2 + 1)).boundary W₀.W)) :
    ∃ (j₀ : W₀.W → W.W) (j₁ : W₁.W → W.W),
      BordismB.IsGluing (cobordismBordism W₀)
        (attachedBordism f)
        (gluedBordism g) j₀ j₁ ∧ ∀ w ∈ K, j₀ =ᶠ[𝓝 w] g.j₀ := by
  obtain ⟨c₀, c₁, ⟨hc₀, hi₀, he₀⟩, ⟨hc₁, hi₁, he₁⟩, hseam⟩ := exists_fitting_collars g
  set V₀ := cobordismBordism W₀
  set V₁ := attachedBordism f
  set V := gluedBordism g
  have hd₀ : ∀ y, W₀.incl₁ y ∉ K := fun y h =>
    disjoint_left.1 hK' h (W₀.range_union.subset (Or.inr ⟨y, rfl⟩))
  -- straighten the middle collars of the two pieces
  obtain ⟨Φ₀, hΦ₀, ⟨ε₀, hε₀, hn₀⟩, hf₀⟩ := exists_diffeomorph_straightening_collar
    hc₀ hi₀ V₀.isLocalDiffeomorph_outCollar V₀.injective_outCollar
    (fun y => (he₀ y).trans (cobordismBordism_outCollar W₀ y).symm) (Manifold.Orientation.neg_preserves_iff.2 V₀.reverses_outCollar)
    (hK.union W₀.isClosedEmbedding₀.isClosed_range) (fun y h =>
      h.elim (fun h => hd₀ y (cobordismBordism_outCollar W₀ y ▸ h)) fun ⟨m, hm⟩ =>
        disjoint_left.1 W₀.disjoint_range
          ⟨m, hm.trans (cobordismBordism_outCollar W₀ y)⟩ ⟨y, rfl⟩)
  obtain ⟨Φ₁, hΦ₁, ⟨ε₁, hε₁, hn₁⟩, hf₁⟩ := exists_diffeomorph_straightening_collar
    hc₁ hi₁ V₁.isLocalDiffeomorph_inCollar V₁.injective_inCollar
    (fun y => (he₁ y).trans (cobordismBordism_inCollar W₁ (f.toDiffeomorph y)).symm) V₁.preserves_inCollar W₁.isClosedEmbedding₁.isClosed_range
    (fun y h => by
      obtain ⟨m, hm⟩ := h
      exact disjoint_left.1 W₁.disjoint_range ⟨_, rfl⟩
        ⟨m, hm.trans (cobordismBordism_inCollar W₁ (f.toDiffeomorph y))⟩)
  have hbot₀ : ∀ y, Φ₀ (W₀.incl₁ y) = W₀.incl₁ y := fun y =>
    (congrArg Φ₀ (he₀ y).symm).trans
      ((hn₀ (halfLineMk 0, y) (by rwa [halfLineCoord_mk_of_nonneg le_rfl])).trans
        (cobordismBordism_outCollar W₀ y))
  have hbot₁ : ∀ y, Φ₁ (W₁.incl₀ y) = W₁.incl₀ y := fun y => by
    obtain ⟨y, rfl⟩ := f.toDiffeomorph.surjective y
    have h := hn₁ (halfLineMk 0, y) (by rwa [halfLineCoord_mk_of_nonneg le_rfl])
    rw [he₁] at h
    exact h.trans (cobordismBordism_inCollar W₁ _)
  have hs₀ : ∀ y, Φ₀.symm (W₀.incl₁ y) = W₀.incl₁ y := fun y => by
    conv_lhs => rw [← hbot₀ y]
    exact Φ₀.symm_apply_apply _
  have hs₁ : ∀ y, Φ₁.symm (W₁.incl₀ y) = W₁.incl₀ y := fun y => by
    conv_lhs => rw [← hbot₁ y]
    exact Φ₁.symm_apply_apply _
  let k₀ : W₀.W → W.W := g.j₀ ∘ Φ₀.symm
  let k₁ : W₁.W → W.W := g.j₁ ∘ Φ₁.symm
  have hk₀ : ∀ w, w ∉ range W₀.incl₁ →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ k₀ w ∧
        W₀.orientation.toOrientation.PreservesAt W.orientation.toOrientation k₀ w := fun w hw => by
    have hw' : Φ₀.symm w ∉ range W₀.incl₁ := fun ⟨y, hy⟩ => hw ⟨y, by
      rw [← Φ₀.apply_symm_apply w, ← hy, hbot₀]⟩
    obtain ⟨h, h'⟩ := isLocalDiffeomorphAt_gluing₀ g hw'
    exact ⟨IsLocalDiffeomorphAt.comp _ _ (Φ₀.symm.isLocalDiffeomorph w) h,
      h'.comp (hΦ₀.diffeomorph_symm w)
        (h.mdifferentiableAt (by simp)) (Φ₀.symm.mdifferentiable (by simp) w)⟩
  have hk₁ : ∀ w, w ∉ range W₁.incl₀ →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ k₁ w ∧
        W₁.orientation.toOrientation.PreservesAt W.orientation.toOrientation k₁ w := fun w hw => by
    have hw' : Φ₁.symm w ∉ range W₁.incl₀ := fun ⟨y, hy⟩ => hw ⟨y, by
      rw [← Φ₁.apply_symm_apply w, ← hy, hbot₁]⟩
    obtain ⟨h, h'⟩ := isLocalDiffeomorphAt_gluing₁ g hw'
    exact ⟨IsLocalDiffeomorphAt.comp _ _ (Φ₁.symm.isLocalDiffeomorph w) h,
      h'.comp (hΦ₁.diffeomorph_symm w) (h.mdifferentiableAt (by simp))
        (Φ₁.symm.mdifferentiable (by simp) w)⟩
  -- the ends of the whole
  set S : Set W.W := g.j₀ '' K ∪ range (g.j₀ ∘ W₀.incl₁)
  have hScl : IsClosed S := (g.isClosedEmbedding₀.isClosedMap _ hK).union
    (g.isClosedEmbedding₀.comp W₀.isClosedEmbedding₁).isClosed_range
  have hSin : ∀ y, g.j₀ (W₀.incl₀ y) ∉ S := by
    rintro y (⟨w, hw, e⟩ | ⟨m, e⟩)
    · rw [g.isClosedEmbedding₀.injective e] at hw
      exact disjoint_left.1 hK' hw (W₀.range_union.subset (Or.inl ⟨y, rfl⟩))
    · exact disjoint_left.1 W₀.disjoint_range ⟨y, rfl⟩ ⟨m, g.isClosedEmbedding₀.injective e⟩
  have hne₁ : ∀ (w : W₀.W) y, g.j₁ (W₁.incl₁ y) ≠ g.j₀ w := fun w y e => by
    obtain ⟨m, hm⟩ := g.range_inter.subset ⟨⟨w, e.symm⟩, ⟨_, rfl⟩⟩
    exact disjoint_left.1 W₁.disjoint_range ⟨_, rfl⟩
      ⟨y, g.isClosedEmbedding₁.injective (hm.symm.trans (g.glue m))⟩
  obtain ⟨Ψ₀, hΨ₀, ⟨δ₀, hδ₀, hm₀⟩, hg₀⟩ := exists_diffeomorph_straightening_collar
    (c := k₀ ∘ V₀.inCollar) (c' := V.inCollar)
    (fun p => IsLocalDiffeomorphAt.comp _ _ (V₀.isLocalDiffeomorph_inCollar p) (hk₀ _
      fun ⟨y, hy⟩ => disjoint_left.1 V₀.disjoint_range ⟨p, rfl⟩
        ⟨(halfLineMk 0, y), (cobordismBordism_outCollar W₀ y).trans hy⟩).1)
    ((g.isClosedEmbedding₀.injective.comp Φ₀.symm.injective).comp V₀.injective_inCollar)
    V.isLocalDiffeomorph_inCollar V.injective_inCollar (fun y =>
      (congrArg k₀ (cobordismBordism_inCollar W₀ y)).trans
        ((congrArg g.j₀ (Φ₀.toEquiv.symm_apply_eq.2
          (hf₀ _ (Or.inr ⟨y, rfl⟩)).eq_of_nhds.symm)).trans
          (gluedBordism_inCollar g y).symm)) V.preserves_inCollar
    (hScl.union (g.isClosedEmbedding₁.comp W₁.isClosedEmbedding₁).isClosed_range)
    (fun y h => h.elim (fun h => hSin y (gluedBordism_inCollar g y ▸ h))
      fun ⟨m, hm⟩ => hne₁ _ m (hm.trans (gluedBordism_inCollar g y)))
  have hΨ₀S : ∀ w ∈ S, (Ψ₀ : W.W → W.W) =ᶠ[𝓝 w] id := fun w hw =>
    hg₀ w (Or.inl hw)
  have hSout : ∀ y, g.j₁ (W₁.incl₁ y) ∉ S := by
    rintro y (⟨w, -, e⟩ | ⟨m, e⟩)
    · exact hne₁ w y e.symm
    · exact hne₁ _ y e.symm
  have hΨ₀out : ∀ y, Ψ₀ (g.j₁ (W₁.incl₁ y)) = g.j₁ (W₁.incl₁ y) := fun y =>
    (hg₀ _ (Or.inr ⟨y, rfl⟩)).eq_of_nhds
  have hk₁out : ∀ y, k₁ (W₁.incl₁ y) = g.j₁ (W₁.incl₁ y) := fun y =>
    congrArg g.j₁ (Φ₁.toEquiv.symm_apply_eq.2 (hf₁ _ ⟨y, rfl⟩).eq_of_nhds.symm)
  have hV₁out : ∀ y, V₁.outCollar (halfLineMk 0, y) = W₁.incl₁ y := cobordismBordism_outCollar W₁
  obtain ⟨Ψ₁, hΨ₁, ⟨δ₁, hδ₁, hm₁⟩, hg₁⟩ := exists_diffeomorph_straightening_collar
    (c := Ψ₀ ∘ k₁ ∘ V₁.outCollar) (c' := V.outCollar)
    (fun p => IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (V₁.isLocalDiffeomorph_outCollar p) (hk₁ _ fun ⟨y, hy⟩ => by
        obtain ⟨y, rfl⟩ := f.toDiffeomorph.surjective y
        exact disjoint_left.1 V₁.disjoint_range
          ⟨(halfLineMk 0, y), (cobordismBordism_inCollar W₁ _).trans hy⟩ ⟨p, rfl⟩).1)
      (Ψ₀.isLocalDiffeomorph _))
    (Ψ₀.injective.comp
      ((g.isClosedEmbedding₁.injective.comp Φ₁.symm.injective).comp V₁.injective_outCollar))
    V.isLocalDiffeomorph_outCollar V.injective_outCollar
    (fun y => (congrArg (Ψ₀ ∘ k₁) (hV₁out y)).trans ((congrArg Ψ₀ (hk₁out y)).trans
      ((hΨ₀out y).trans (gluedBordism_outCollar g y).symm))) (Manifold.Orientation.neg_preserves_iff.2 V.reverses_outCollar)
    (hScl.union (g.isClosedEmbedding₀.comp W₀.isClosedEmbedding₀).isClosed_range)
    (fun y h => h.elim (fun h => hSout y (gluedBordism_outCollar g y ▸ h))
      fun ⟨m, hm⟩ => hne₁ _ y ((gluedBordism_outCollar g y).symm.trans hm.symm))
  let j₀ : W₀.W → W.W := Ψ₁ ∘ Ψ₀ ∘ k₀
  let j₁ : W₁.W → W.W := Ψ₁ ∘ Ψ₀ ∘ k₁
  have hnear : ∀ w ∈ S, (Ψ₁ ∘ Ψ₀ : W.W → W.W) =ᶠ[𝓝 w] id := fun w hw => by
    have h : ∀ᶠ z in 𝓝 w, Ψ₁ z = z := hg₁ w (Or.inl hw)
    filter_upwards [hΨ₀S w hw, h] with z hz hz'
    simp only [Function.comp_apply, hz, id_eq, hz']
  refine ⟨j₀, j₁, BordismB.IsGluing.mk
    ((Ψ₁.continuous.comp Ψ₀.continuous).comp (g.isClosedEmbedding₀.continuous.comp
      Φ₀.symm.continuous))
    ((Ψ₁.continuous.comp Ψ₀.continuous).comp (g.isClosedEmbedding₁.continuous.comp
      Φ₁.symm.continuous))
    ((Ψ₁.injective.comp Ψ₀.injective).comp (g.isClosedEmbedding₀.injective.comp
      Φ₀.symm.injective))
    ((Ψ₁.injective.comp Ψ₀.injective).comp (g.isClosedEmbedding₁.injective.comp
      Φ₁.symm.injective))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, fun w hw => ?_⟩
  · have h₀ : range k₀ = range g.j₀ := Φ₀.symm.surjective.range_comp g.j₀
    have h₁ : range k₁ = range g.j₁ := Φ₁.symm.surjective.range_comp g.j₁
    show range ((Ψ₁ ∘ Ψ₀) ∘ k₀) ∪ range ((Ψ₁ ∘ Ψ₀) ∘ k₁) = univ
    rw [range_comp (Ψ₁ ∘ Ψ₀) k₀, range_comp (Ψ₁ ∘ Ψ₀) k₁, h₀, h₁, ← image_union, g.range_union,
      image_univ]
    exact (Ψ₁.surjective.comp Ψ₀.surjective).range_eq
  · intro w₀ w₁
    refine ((Ψ₁.injective.comp Ψ₀.injective).eq_iff.trans
      (gluing_eq_iff g Φ₀.symm Φ₁.symm hs₀ hs₁ w₀ w₁)).trans ?_
    exact exists_congr fun y => and_congr
      ⟨fun h => h.trans (cobordismBordism_outCollar W₀ y).symm,
        fun h => h.trans (cobordismBordism_outCollar W₀ y)⟩
      ⟨fun h => h.trans (cobordismBordism_inCollar W₁ _).symm,
        fun h => h.trans (cobordismBordism_inCollar W₁ _)⟩
  · intro w hw
    exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (hk₀ w fun h => hw
      ((image_collar_bottom (cobordismBordism_outCollar W₀)).symm ▸ h)).1
      (Ψ₀.isLocalDiffeomorph _)) (Ψ₁.isLocalDiffeomorph _)
  · intro w hw
    obtain ⟨h, h'⟩ := hk₀ w fun h => hw
      ((image_collar_bottom (cobordismBordism_outCollar W₀)).symm ▸ h)
    exact ((hΨ₀.diffeomorph_trans hΨ₁) _).comp h'
      ((Ψ₀.trans Ψ₁).mdifferentiable (by simp) _) (h.mdifferentiableAt (by simp))
  · intro w hw
    exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (hk₁ w fun ⟨y, hy⟩ => hw (by
      obtain ⟨y, rfl⟩ := f.toDiffeomorph.surjective y
      exact ⟨(halfLineMk 0, y), by simp [halfLineMk],
        (cobordismBordism_inCollar W₁ _).trans hy⟩)).1
      (Ψ₀.isLocalDiffeomorph _)) (Ψ₁.isLocalDiffeomorph _)
  · intro w hw
    obtain ⟨h, h'⟩ := hk₁ w fun ⟨y, hy⟩ => hw (by
      obtain ⟨y, rfl⟩ := f.toDiffeomorph.surjective y
      exact ⟨(halfLineMk 0, y), by simp [halfLineMk], (cobordismBordism_inCollar W₁ _).trans hy⟩)
    exact ((hΨ₀.diffeomorph_trans hΨ₁) _).comp h'
      ((Ψ₀.trans Ψ₁).mdifferentiable (by simp) _) (h.mdifferentiableAt (by simp))
  · intro y
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hseam y) ?_
    have hmem : g.j₀ (W₀.incl₁ y) ∈ S := Or.inr ⟨y, rfl⟩
    have hat := hnear _ hmem
    have ht : Tendsto (fun p : ℝ × W₀.xBase₁.M => if p.1 ≤ 0 then g.j₀ (c₀ (halfLineMk (-p.1), p.2))
        else g.j₁ (c₁ (halfLineMk p.1, p.2))) (𝓝 (0, y)) (𝓝 (g.j₀ (W₀.incl₁ y))) := by
      have h := (hseam y).contMDiffAt.continuousAt.tendsto
      simp only [le_refl, if_true, neg_zero] at h
      exact (congrArg g.j₀ (he₀ y)) ▸ h
    have hsmall : ∀ᶠ p : ℝ × W₀.xBase₁.M in 𝓝 (0, y), |p.1| < min ε₀ ε₁ :=
      (continuous_abs.comp continuous_fst).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simpa using ⟨hε₀, hε₁⟩))
    filter_upwards [ht.eventually hat, hsmall] with p hp hs
    refine hp.symm.trans ?_
    obtain ⟨t, z⟩ := p
    rcases le_or_gt t 0 with h | h
    · refine Eq.trans ?_ (if_pos h).symm
      simp only [Function.comp_apply, if_pos h]
      have hc : halfLineCoord (halfLineMk (-t)) < ε₀ := by
        rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 h)]
        exact (neg_le_abs t).trans_lt (hs.trans_le (min_le_left _ _))
      exact congrArg (fun w => Ψ₁ (Ψ₀ (g.j₀ w)))
        (Φ₀.toEquiv.symm_apply_eq.2 (hn₀ (halfLineMk (-t), z) hc).symm).symm
    · refine Eq.trans ?_ (if_neg (not_le.2 h)).symm
      simp only [Function.comp_apply, if_neg (not_le.2 h)]
      have hc : halfLineCoord (halfLineMk t) < ε₁ := by
        rw [halfLineCoord_mk_of_nonneg h.le]
        exact (le_abs_self t).trans_lt (hs.trans_le (min_le_right _ _))
      exact congrArg (fun w => Ψ₁ (Ψ₀ (g.j₁ w)))
        (Φ₁.toEquiv.symm_apply_eq.2 (hn₁ (halfLineMk t, z) hc).symm).symm
  · have hO : ∀ y, ∀ᶠ z in 𝓝 (V.inCollar (halfLineMk 0, y)), Ψ₁ z = z := fun y =>
      hg₁ _ (Or.inr ⟨y, (gluedBordism_inCollar g y).symm⟩)
    obtain ⟨O, hO', hyO⟩ : ∃ O : Set W.W, IsOpen O ∧ ∀ z, (∀ᶠ z' in 𝓝 z, Ψ₁ z' = z') ↔ z ∈ O :=
      ⟨_, isOpen_setOfPred_eventually_nhds, fun _ => Iff.rfl⟩
    obtain ⟨δ, hδ, hδO⟩ := exists_forall_halfLineCoord_lt_mem
      (hO'.preimage V.isLocalDiffeomorph_inCollar.contMDiff.continuous) fun y => (hyO _).1 (hO y)
    refine ⟨min δ₀ δ, lt_min hδ₀ hδ, fun p hp => ?_⟩
    show Ψ₁ (Ψ₀ (k₀ (V₀.inCollar p))) = _
    have e : Ψ₀ (k₀ (V₀.inCollar p)) = V.inCollar p := hm₀ p (hp.trans_le (min_le_left _ _))
    rw [e]
    exact ((hyO _).2 (hδO p (hp.trans_le (min_le_right _ _)))).self_of_nhds
  · exact ⟨δ₁, hδ₁, fun p hp => hm₁ p hp⟩
  · have h₀ : ∀ᶠ z in 𝓝 w, Φ₀ z = z := hf₀ w (Or.inl hw)
    have hS' : g.j₀ w ∈ S := Or.inl ⟨w, hw, rfl⟩
    filter_upwards [h₀, (g.isClosedEmbedding₀.continuous.tendsto w).eventually (hnear _ hS')]
      with z hz hz'
    show Ψ₁ (Ψ₀ (g.j₀ (Φ₀.symm z))) = g.j₀ z
    rw [show Φ₀.symm z = z from Φ₀.toEquiv.symm_apply_eq.2 hz.symm]
    exact hz'

end ShortProofs.SurgeryHQFT

end
