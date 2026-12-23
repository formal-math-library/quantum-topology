/-
The seam of the half-solution on the side of the sphere.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.CutPart
import Canon.Lemmas.Knot.Solvable.CapSurgery
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.TopManifold.GlueCobordism
import Canon.Lemmas.TopManifold.TwoPieceChart

/-!
# A band that ends on the tube of a knot is flat

A band `Z × ℝ` of a compact surface `Z` in the exterior of a knot that ends, over the boundary
circle, in the arc of the framing torus cuts out, over `[-1, 1]`, a closed set of the 3-sphere
with flat frontier.  Off the torus the band itself gives the product coordinates; at the torus a
collar of `Z` and the radial coordinate of the tube make them.

## Main definitions and results

* `Knot.HalfSolvable.halfDiscHomeomorph`: the right half of the disc in radius and slope.
* `Knot.HalfSolvable.isFlatSideAt_bandPart`: the frontier of the band is flat.
-/

open Set Metric Topology
open scoped NNReal Manifold

noncomputable section

namespace Knot.HalfSolvable

open CappedTube (Sphere₃)
open SliceBoundary (re_arcPoint im_arcPoint)

/-- The points of the closed unit disc of positive real part are the points
`(1 / (1 + u)) exp (i · arctan s)`. -/
def halfDiscHomeomorph : ℝ≥0 × ℝ ≃ₜ {w : closedBall (0 : ℂ) 1 // 0 < (w : ℂ).re} where
  toFun p := ⟨⟨((1 + (p.1 : ℝ))⁻¹ : ℝ) * (SliceBoundary.arcPoint p.2 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right p.1.2)⟩, by
    show 0 < ((((1 + (p.1 : ℝ))⁻¹ : ℝ) : ℂ) * (SliceBoundary.arcPoint p.2 : ℂ)).re
    rw [Complex.re_ofReal_mul, re_arcPoint]
    positivity⟩
  invFun w := (⟨‖(w.1 : ℂ)‖⁻¹ - 1, by
      have hne : (w.1 : ℂ) ≠ 0 := fun h => by simpa [h] using w.2
      have h1 := one_le_inv₀ (norm_pos_iff.2 hne) |>.2 (mem_closedBall_zero_iff.1 w.1.2)
      linarith⟩, (w.1 : ℂ).im / (w.1 : ℂ).re)
  left_inv p := by
    obtain ⟨u, s⟩ := p
    have hu : (0 : ℝ) < 1 + u := by positivity
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ‖(((1 + (u : ℝ))⁻¹ : ℝ) : ℂ) * (SliceBoundary.arcPoint s : ℂ)‖⁻¹ - 1 = u
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (by positivity), inv_inv]
      ring
    · show ((((1 + (u : ℝ))⁻¹ : ℝ) : ℂ) * (SliceBoundary.arcPoint s : ℂ)).im /
        ((((1 + (u : ℝ))⁻¹ : ℝ) : ℂ) * (SliceBoundary.arcPoint s : ℂ)).re = s
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, re_arcPoint, im_arcPoint]
      field_simp
  right_inv w := by
    obtain ⟨⟨w, hw1⟩, hw⟩ := w
    have hw : 0 < w.re := hw
    have hne : w ≠ 0 := fun h => by simp [h] at hw
    refine Subtype.ext (Subtype.ext ?_)
    show (((1 + (‖w‖⁻¹ - 1))⁻¹ : ℝ) : ℂ) * (SliceBoundary.arcPoint (w.im / w.re) : ℂ) = w
    have hsq : √(1 + (w.im / w.re) ^ 2) = ‖w‖ / w.re := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq, div_pow, div_pow,
        Complex.sq_norm, Complex.normSq_apply]
      field_simp
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hne
    rw [add_sub_cancel, inv_inv]
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, re_arcPoint, hsq]
      field_simp
    · rw [Complex.im_ofReal_mul, im_arcPoint, hsq]
      field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (Complex.continuous_ofReal.comp ?_).mul
      (continuous_subtype_val.comp (SliceBoundary.continuous_arcPoint.comp continuous_snd))
    exact (continuous_const.add (NNReal.continuous_coe.comp continuous_fst)).inv₀
      fun p => (add_pos_of_pos_of_nonneg one_pos p.1.2).ne'
  continuous_invFun := by
    have hc : Continuous fun w : {w : closedBall (0 : ℂ) 1 // 0 < (w : ℂ).re} => (w.1 : ℂ) := by
      fun_prop
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
      ((Complex.continuous_im.comp hc).div (Complex.continuous_re.comp hc) fun w => w.2.ne')
    refine ((hc.norm).inv₀ fun w => ?_).sub continuous_const
    exact norm_ne_zero_iff.2 fun h => by simpa [h] using w.2

variable {L : Link (𝓡 3) Sphere₃ 1} (T : Tube L) {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]

/-- The band over `[-1, 1]`. -/
def bandPart (β : C(Z × ℝ, T.exterior)) : Set Sphere₃ :=
  (fun q => (β q).1) '' (univ ×ˢ Icc (-1) 1)

variable {T} {β : C(Z × ℝ, T.exterior)}

/-- **The band over `[-1, 1]` has a flat frontier in the sphere.** -/
theorem isFlatSideAt_bandPart (hZ : TopManifold.IsTopologicalManifold 2 Z)
    (hβ : IsOpenEmbedding β) (r : TopManifold.boundary 2 Z ≃ₜ Circle)
    (hrim : ∀ z s, β (z.1, s) = T.framingTorus (r z, SliceBoundary.arcPoint s))
    (htor : ∀ q, β q ∈ range T.framingTorus → q.1 ∈ TopManifold.boundary 2 Z) :
    ∀ x ∈ frontier (bandPart T β), TopManifold.IsFlatSideAt 2 (bandPart T β) x := by
  intro x hx
  have hcl : IsClosed (bandPart T β) :=
    ((isCompact_univ.prod isCompact_Icc).image
      (continuous_subtype_val.comp β.continuous)).isClosed
  obtain ⟨⟨z, s⟩, ⟨-, hs⟩, rfl⟩ := hcl.frontier_subset hx
  change TopManifold.IsFlatSideAt 2 _ (β (z, s)).1
  change (β (z, s)).1 ∈ _ at hx
  have hinj : ∀ q q', (β q).1 = (β q').1 → q = q' := fun q q' h =>
    hβ.injective (Subtype.ext h)
  have hval : ∀ q, (β q).1 ∈ T.boundaryTorus 0 ↔ β q ∈ range T.framingTorus := fun q => by
    rw [T.range_framingTorus, mem_preimage]
  by_cases hz : z ∈ TopManifold.boundary 2 Z
  · -- at the torus
    obtain ⟨c, hc, hc0, hcb⟩ := TopManifold.exists_collar_of_isEmbedding hZ
      (M₀ := TopManifold.boundary 2 Z) TopManifold.exists_chart_boundary (j₀ := Subtype.val)
      IsEmbedding.subtypeVal Subtype.range_coe.subset
    let R : ℝ≥0 × (TopManifold.boundary 2 Z × ℝ) ≃ₜ (ℝ≥0 × TopManifold.boundary 2 Z) × ℝ :=
      (Homeomorph.prodAssoc _ _ _).symm
    have hc₁ : IsOpenEmbedding fun p : ℝ≥0 × (TopManifold.boundary 2 Z × ℝ) =>
        β (c (p.1, p.2.1), p.2.2) :=
      (hβ.comp (hc.prodMap IsOpenEmbedding.id)).comp R.isOpenEmbedding
    let R' : ℝ≥0 × (TopManifold.boundary 2 Z × ℝ) ≃ₜ (ℝ≥0 × ℝ) × Circle :=
      ((Homeomorph.refl _).prodCongr ((Homeomorph.prodComm _ _).trans
        ((Homeomorph.refl ℝ).prodCongr r))).trans (Homeomorph.prodAssoc _ _ _).symm
    have hhalf : IsOpen {w : closedBall (0 : ℂ) 1 | 0 < (w : ℂ).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
    have hc₂ : IsOpenEmbedding fun p : ℝ≥0 × (TopManifold.boundary 2 Z × ℝ) =>
        (((halfDiscHomeomorph (p.1, p.2.2)).1 : closedBall (0 : ℂ) 1), r p.2.1) :=
      ((hhalf.isOpenEmbedding_subtypeVal.comp halfDiscHomeomorph.isOpenEmbedding).prodMap
        IsOpenEmbedding.id).comp R'.isOpenEmbedding
    have hA : IsClosedEmbedding (Subtype.val : T.exterior → Sphere₃) :=
      T.isClosed_exterior.isClosedEmbedding_subtypeVal
    have hB := T.isClosedEmbedding_solidTorusMap 0
    have hcov : range (Subtype.val : T.exterior → Sphere₃) ∪ range (T.solidTorusMap 0) = univ := by
      refine eq_univ_of_forall fun y => ?_
      rcases (T.exterior_union_closedTube.symm ▸ mem_univ y : y ∈ T.exterior ∪ T.closedTube) with
        h | h
      · exact Or.inl ⟨⟨y, h⟩, rfl⟩
      · rw [← T.iUnion_range_solidTorusMap, mem_iUnion] at h
        obtain ⟨i, hi⟩ := h
        rw [Subsingleton.elim i 0] at hi
        exact Or.inr hi
    obtain ⟨φ, hφ, hφ₁, hφ₂⟩ := TopManifold.exists_bicollar_of_two_pieces hA hB hcov hc₁ hc₂
      (fun p => by
        have h1 : c (0, p.1) = p.1.1 := hc0 p.1
        show (β (c (0, p.1), p.2)).1 = _
        rw [h1, hrim]
        show T.solidTorusMap 0 _ = T.solidTorusMap 0 _
        refine congrArg (T.solidTorusMap 0) (Prod.ext (Subtype.ext ?_) rfl)
        show (SliceBoundary.arcPoint p.2 : ℂ) =
          (((1 + ((0 : ℝ≥0) : ℝ))⁻¹ : ℝ) : ℂ) * (SliceBoundary.arcPoint p.2 : ℂ)
        simp)
      (fun p h => by
        have hb : (β (c (p.1, p.2.1), p.2.2)).1 ∈ T.boundaryTorus 0 := by
          have := (T.exterior_inter_range_solidTorusMap 0).subset
            ⟨(β (c (p.1, p.2.1), p.2.2)).2, h⟩
          exact this
        exact hcb _ (htor _ ((hval _).1 hb)))
      (fun p ⟨e, he⟩ => by
        have he' : T.solidTorusMap 0 ((halfDiscHomeomorph (p.1, p.2.2)).1, r p.2.1) ∈
            T.exterior := he ▸ e.2
        have h1 : 1 ≤ ‖(((halfDiscHomeomorph (p.1, p.2.2)).1 : closedBall (0 : ℂ) 1) : ℂ)‖ :=
          T.apply_mem_exterior_iff.1 he'
        change 1 ≤ ‖(((1 + (p.1 : ℝ))⁻¹ : ℝ) : ℂ) * (SliceBoundary.arcPoint p.2.2 : ℂ)‖ at h1
        rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (by positivity)] at h1
        have h2 : (1 + (p.1 : ℝ)) ≤ 1 := (one_le_inv₀ (by positivity)).1 h1
        exact NNReal.coe_eq_zero.1 (le_antisymm (by linarith) p.1.2))
    have hz0 : φ ((⟨z, hz⟩, s), 0) = (β (z, s)).1 := by
      have := hφ₁ 0 (⟨z, hz⟩, s)
      rw [NNReal.coe_zero, neg_zero] at this
      rw [this]
      exact congrArg (fun w => (β (w, s)).1) (hc0 ⟨z, hz⟩)
    have hpre : φ ⁻¹' bandPart T β = (univ ×ˢ Icc (-1) 1) ×ˢ Iic (0 : ℝ) := by
      ext ⟨⟨b, t⟩, v⟩
      rcases le_total v 0 with hv | hv
      · obtain ⟨u, rfl⟩ : ∃ u : ℝ≥0, v = -(u : ℝ) :=
          ⟨⟨-v, neg_nonneg.2 hv⟩, (neg_neg v).symm⟩
        rw [mem_preimage, hφ₁]
        constructor
        · rintro ⟨q, ⟨-, hq⟩, he⟩
          obtain rfl := hinj _ _ he
          exact ⟨⟨mem_univ _, hq⟩, hv⟩
        · exact fun h => ⟨_, ⟨mem_univ _, h.1.2⟩, rfl⟩
      · obtain ⟨u, rfl⟩ : ∃ u : ℝ≥0, v = (u : ℝ) := ⟨⟨v, hv⟩, rfl⟩
        rw [mem_preimage, hφ₂]
        rcases eq_or_ne u 0 with rfl | hu
        · rw [← hφ₂, NNReal.coe_zero, ← neg_zero, ← NNReal.coe_zero, hφ₁]
          constructor
          · rintro ⟨q, ⟨-, hq⟩, he⟩
            obtain rfl := hinj _ _ he
            exact ⟨⟨mem_univ _, hq⟩, by simp⟩
          · exact fun h => ⟨_, ⟨mem_univ _, h.1.2⟩, rfl⟩
        · refine iff_of_false (fun ⟨q, _, he⟩ => hu ?_) fun h =>
            hu (NNReal.coe_eq_zero.1 (le_antisymm h.2 hv))
          have he' : T.solidTorusMap 0 ((halfDiscHomeomorph (u, t)).1, r b) ∈ T.exterior :=
            he ▸ (β q).2
          have h1 : 1 ≤ ‖(((halfDiscHomeomorph (u, t)).1 : closedBall (0 : ℂ) 1) : ℂ)‖ :=
            T.apply_mem_exterior_iff.1 he'
          change 1 ≤ ‖(((1 + (u : ℝ))⁻¹ : ℝ) : ℂ) * (SliceBoundary.arcPoint t : ℂ)‖ at h1
          rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
            Real.norm_of_nonneg (by positivity)] at h1
          have h2 : (1 + (u : ℝ)) ≤ 1 := (one_le_inv₀ (by positivity)).1 h1
          exact NNReal.coe_eq_zero.1 (le_antisymm (by linarith) u.2)
    rw [← hz0]
    refine TopManifold.IsFlatSideAt.of_isOpenEmbedding hφ ?_
    rw [hpre]
    have hch : ∀ y : TopManifold.boundary 2 Z, ∃ ψ : OpenPartialHomeomorph
        (TopManifold.boundary 2 Z) (EuclideanSpace ℝ (Fin 1)), y ∈ ψ.source :=
      TopManifold.exists_chart_boundary
    refine TopManifold.isFlatSideAt_prod (n := 1)
      (fun p => TopManifold.exists_chart_prod (hch p.1) (exists_chart_line p.2))
      exists_chart_line (isClosed_univ.prod isClosed_Icc) isClosed_Iic
      (TopManifold.isFlatSideAt_prod (n := 0) hch exists_chart_line isClosed_univ isClosed_Icc
        (fun y hy => by simp at hy) (TopManifold.isFlatSideAt_Icc (by norm_num)))
      (fun v hv => ?_) _ ?_
    · obtain rfl : v = 0 := by simpa using hv
      refine ((TopManifold.isFlatSideAt_Icc (show (-1 : ℝ) < 0 by norm_num)) 0 ?_).of_eq_near
        isOpen_Ioi (show (0 : ℝ) ∈ Ioi (-1) by norm_num) fun w hw => ?_
      · rw [frontier_Icc (by norm_num)]
        exact Or.inr rfl
      · exact ⟨fun h => h.2, fun h => ⟨(mem_Ioi.1 hw).le, h⟩⟩
    · rw [← hpre, ← hφ.isOpenMap.preimage_frontier_eq_frontier_preimage hφ.continuous,
        mem_preimage, hz0]
      exact hx
  · -- off the torus
    let U : Set (Z × ℝ) := (TopManifold.boundary 2 Z)ᶜ ×ˢ univ
    have hU : IsOpen U :=
      (TopManifold.isClosed_boundary_of_forall_exists_chart
        hZ.exists_halfSpace_chart).isOpen_compl.prod isOpen_univ
    let U' : Set Z := (TopManifold.boundary 2 Z)ᶜ
    have hU' : IsOpen U' :=
      (TopManifold.isClosed_boundary_of_forall_exists_chart
        hZ.exists_halfSpace_chart).isOpen_compl
    have hf : IsOpenEmbedding fun q : U' × ℝ => (β (q.1.1, q.2)).1 := by
      have he : IsEmbedding fun q : U' × ℝ => (β (q.1.1, q.2)).1 :=
        IsEmbedding.subtypeVal.comp (hβ.isEmbedding.comp
          (IsEmbedding.subtypeVal.prodMap IsEmbedding.id))
      refine ⟨he, ?_⟩
      have hrange : range (fun q : U' × ℝ => (β (q.1.1, q.2)).1) =
          Subtype.val '' (β '' U) := by
        rw [← image_comp]
        ext y
        constructor
        · rintro ⟨q, rfl⟩
          exact ⟨(q.1.1, q.2), ⟨q.1.2, mem_univ _⟩, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨(⟨q.1, hq.1⟩, q.2), rfl⟩
      rw [hrange]
      obtain ⟨V, hV, hVe⟩ := IsInducing.subtypeVal.isOpen_iff.1 (hβ.isOpenMap U hU)
      have : Subtype.val '' (β '' U) = V ∩ T.closedTubeᶜ := by
        ext y
        constructor
        · rintro ⟨w, ⟨q, hq, rfl⟩, rfl⟩
          refine ⟨hVe.symm.subset ⟨q, hq, rfl⟩, fun ht => hq.1 (htor q ((hval q).1 ?_))⟩
          have := T.exterior_inter_closedTube.subset ⟨(β q).2, ht⟩
          obtain ⟨i, hi⟩ := mem_iUnion.1 this
          rwa [Subsingleton.elim i 0] at hi
        · rintro ⟨hy, hyc⟩
          have hye : y ∈ T.exterior :=
            (T.exterior_union_closedTube.symm.subset (mem_univ y)).resolve_right hyc
          exact ⟨⟨y, hye⟩, hVe.subset hy, rfl⟩
      rw [this]
      exact hV.inter T.isCompact_closedTube.isClosed.isOpen_compl
    show TopManifold.IsFlatSideAt 2 _ ((fun q : U' × ℝ => (β (q.1.1, q.2)).1) (⟨z, hz⟩, s))
    refine TopManifold.IsFlatSideAt.of_isOpenEmbedding hf ?_
    have hpre : (fun q : U' × ℝ => (β (q.1.1, q.2)).1) ⁻¹' bandPart T β = univ ×ˢ Icc (-1) 1 := by
      ext q
      constructor
      · rintro ⟨q', hq', he⟩
        obtain rfl := hinj _ _ he
        exact ⟨mem_univ _, hq'.2⟩
      · exact fun h => ⟨(q.1.1, q.2), ⟨mem_univ _, h.2⟩, rfl⟩
    rw [hpre]
    have hch : ∀ y : U', ∃ ψ : OpenPartialHomeomorph U' (EuclideanSpace ℝ (Fin 2)),
        y ∈ ψ.source := fun y => by
      have hv : IsOpenEmbedding (Subtype.val : U' → Z) := hU'.isOpenEmbedding_subtypeVal
      rcases hZ.2.2 y.1 with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, h0⟩
      · have : Nonempty U' := ⟨y⟩
        exact ⟨(hv.toOpenPartialHomeomorph _).trans Φ, mem_univ _, hΦ⟩
      · exact absurd ⟨Φ, hΦ, h0⟩ y.2
    refine TopManifold.isFlatSideAt_prod (n := 1) hch
      exists_chart_line isClosed_univ isClosed_Icc (fun y hy => by simp at hy)
      (TopManifold.isFlatSideAt_Icc (by norm_num)) _ ?_
    rw [← hpre, ← hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous]
    exact hx

end Knot.HalfSolvable

end
