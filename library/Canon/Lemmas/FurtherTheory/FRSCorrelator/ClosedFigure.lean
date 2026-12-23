/-
The figure of a network in a planar chart is the figure of its drawing.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.PieceDiagram
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SpaceMap

/-!
# Drawings of closed networks

A network which lies in the unit square of a chart of the world sheet, with upright coupons, is
drawn in the cube, in the plane of the centres.  Its ribbons and coupons are the images of those of
the drawing.

## Main definitions

* `FurtherTheory.FRSCorrelator.closedPiece`: the drawing.

## Main results

* `FurtherTheory.FRSCorrelator.strandFigure_eq`, `FurtherTheory.FRSCorrelator.couponFigure_eq`.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Function DefectTQFT.FRS
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {Γ : ColumnChart X}
  {N : Network X}

omit [RightRigidCategory C] in
/-- A point with two vectors and a colour is known by them. -/
theorem point_ext {p p' : X.carrier × ℝ} {v v' w w' : EuclideanSpace ℝ (Fin 2) × ℝ} {c : C}
    (hp : p = p') (hv : v = v') (hw : w = w') :
    (⟨p, v, w, c⟩ : Σ y : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y × C) = ⟨p', v', w', c⟩ := by
  subst hp hv hw
  rfl

variable (h : IsStripPart Γ N (n := 0) (m := 0) Fin.elim0 Fin.elim0) (hup : IsUprightIn Γ N)

/-- The drawing of a network without lines over the edges of the square. -/
abbrev closedPiece := pieceDiagram h hup (cola := Fin.elim0) (εa := Fin.elim0) (colb := Fin.elim0)
  (εb := Fin.elim0) (fun i => i.elim0) fun i => i.elim0

/-- **The ribbons of a network in a chart are those of its drawing.** -/
theorem strandFigure_eq {δ : ℝ} (hδ : 0 < δ) (hT : N.trace ⊆ Γ '' openSquare)
    {hgt : X.carrier → ℝ} (hpos : ∀ q ∈ Γ.dom, 0 < hgt (Γ q)) :
    N.strandFigure hgt = (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (spaceMap Γ δ)
      (closedPiece h hup).figure).1 := by
  have hδ2 : 0 < 2 * δ := by linarith
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨r, s, hs, -, α, hα, β, hβ, c, rfl⟩
    obtain ⟨q, hq, hqe⟩ := hT (Or.inr (mem_iUnion.2 ⟨r, s, hs, rfl⟩))
    have hqe' : (N.strand r s).1 = Γ q := hqe.symm
    have hqS : q ∈ unitSquare := ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
    have hqR := unitSquare_subset_columnRect hqS
    have hqd := Γ.rect_subset hqR
    obtain ⟨h0, hν⟩ := h.slice r s hs (hqe' ▸ mem_image_of_mem Γ hqR)
    obtain ⟨αp, βp, hpc, hsI⟩ := exists_isPiece h hs (hqe' ▸ mem_image_of_mem Γ hqS)
    set P : StripPiece Γ N (n := 0) (m := 0) Fin.elim0 Fin.elim0 := ⟨(r, αp, βp), hpc⟩
    have hL : 0 < βp - αp := pieceLength_pos P
    set u := (s - αp) / (βp - αp) with hu_def
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hsI.1]) hL.le,
      (div_le_one hL).2 (by linarith [hsI.2])⟩
    have hs' : pieceParam P u = s := by
      show αp + u * (βp - αp) = s
      rw [hu_def, div_mul_cancel₀ _ hL.ne']
      ring
    obtain ⟨-, -, hG, -, hvel⟩ := pieceCoord_spec h P hu
    rw [hs', show P.1.1 = r from rfl] at hG hvel
    rw [hqe', Γ.inv_apply hqd] at hG
    rw [hG] at hvel
    have hP : pieceStrand h P u = (1 / 2, q) := by
      rw [pieceStrand, hs', hG]
    refine ⟨(pieceStrand h P u, (α / pieceLength P) • deriv (pieceStrand h P) u,
      (β / (2 * δ)) • ((1, 0, 0) : ℝ × ℝ × ℝ) +
        (c / pieceLength P) • deriv (pieceStrand h P) u, N.colouring.ribbon r),
      ⟨pieceEquiv h P, u, hu, α / pieceLength P, div_pos hα hL, β / (2 * δ),
        div_pos hβ hδ2, c / pieceLength P, ?_⟩, ?_⟩
    · simp [closedPiece, pieceDiagram, pieceColouring, DefectTQFT.FRS.pieceColour, outward, P]
    · have hL' := (pieceLength_pos P).ne'
      have hvd : ∀ e : ℝ, (Γ.diff q ((e / pieceLength P) •
          (pieceLength P • deriv (pieceCoord h P) (pieceParam P u))), (0 : ℝ)) =
            e • curveVelocity (N.strand r) s := fun e => by
        rw [hvel, smul_smul, div_mul_cancel₀ _ hL', hs', map_smul, Prod.smul_mk, smul_zero]
      refine point_ext ?_ ?_ ?_
      · rw [hP, spaceMap]
        exact Prod.ext hqe (by simp [h0])
      · rw [mfderiv_spaceMap (by rw [hP]; exact hqd), hP, deriv_pieceStrand, ← hvd]
        simp
      · rw [mfderiv_spaceMap (by rw [hP]; exact hqd), hP, deriv_pieceStrand, ← hvd, hν]
        simp
        field_simp
        simp [Prod.mk_zero_zero]
  · rintro ⟨w, ⟨r, u, hu, α, hα, β, hβ, c, rfl⟩, rfl⟩
    set P := (pieceEquiv h).symm r with hP
    have hL := pieceLength_pos P
    obtain ⟨hS, hst, hG, -, hvel⟩ := pieceCoord_spec h P hu
    have hR := unitSquare_subset_columnRect hS
    obtain ⟨h0, hν⟩ := h.slice P.1.1 _ (pieceParam_mem_Icc P hu)
      (by rw [hst]; exact mem_image_of_mem Γ hR)
    refine ⟨P.1.1, pieceParam P u, pieceParam_mem_Icc P hu, ?_, α * pieceLength P,
      mul_pos hα hL, 2 * δ * β, by positivity, c * pieceLength P, ?_⟩
    · rw [hst, zero_pow two_ne_zero]
      exact hpos _ (Γ.rect_subset hR)
    have hd : (pieceStrand h P u).2 ∈ Γ.dom := Γ.rect_subset hR
    show _ = (⟨_, _, _, N.colouring.ribbon P.1.1⟩ : Σ x : X.carrier × ℝ,
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C)
    refine point_ext ?_ ?_ ?_
    · show spaceMap Γ δ (pieceStrand h P u) = _
      rw [hst, spaceMap, pieceStrand]
      simp
    · show mfderiv _ _ (spaceMap Γ δ) (pieceStrand h P u)
        ((α * outward true) • deriv (pieceStrand h P) u) = _
      rw [mfderiv_spaceMap hd, deriv_pieceStrand, hvel]
      simp [outward, pieceStrand, smul_smul, mul_comm]
      rfl
    · show mfderiv _ _ (spaceMap Γ δ) (pieceStrand h P u)
        (β • ((1, 0, 0) : ℝ × ℝ × ℝ) + c • deriv (pieceStrand h P) u) = _
      rw [mfderiv_spaceMap hd, deriv_pieceStrand, hvel, hν]
      simp [pieceStrand, smul_smul]
      simp [Prod.mk_zero_zero, mul_comm]
      exact Prod.ext rfl (show δ * (β * 2) = β * (δ * 2) by ring)

/-- **The coupons of a network in a chart are those of its drawing.** -/
theorem couponFigure_eq (δ : ℝ) (hT : N.trace ⊆ Γ '' openSquare) :
    N.couponFigure = (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (spaceMap Γ δ)
      (closedPiece h hup).figure).2 := by
  have hmap : ∀ c : InnerCoupon Γ N, (fun q : unitSquare => (N.plaque c.1 (q : ℝ × ℝ), (0 : ℝ))) =
      spaceMap Γ δ ∘ unitSquare.domRestrict (piecePlaque hup c) := fun c => funext fun q => by
    obtain ⟨l, r, b, t, -, -, hP, hQ⟩ := exists_piecePlaque hup c
    rw [(hQ q q.2).2]
    simp [spaceMap, hP]
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨c, hwc, hsame⟩
    have hsub : N.plaque c '' unitSquare ⊆ Γ '' openSquare :=
      (fun x hx => hT (Or.inl (mem_iUnion.2 ⟨c, hx⟩)))
    refine ⟨_, ⟨innerEquiv Γ N ⟨c, hsub⟩, rfl⟩, ?_, ?_⟩
    · refine hwc.trans ?_
      show _ = Arrow.mk ((pieceColouring h).coupon _)
      rw [pieceColouring, DefectTQFT.FRS.arrow_mk_eqToHom_comp, Equiv.symm_apply_apply]
    · show IsSameCoupon (spaceMap Γ δ ∘ unitSquare.domRestrict
        (piecePlaque hup ((innerEquiv Γ N).symm (innerEquiv Γ N ⟨c, hsub⟩)))) w.1
      rw [Equiv.symm_apply_apply, ← hmap]
      exact hsame
  · rintro ⟨w₀, ⟨c, rfl⟩, hw2, hsame⟩
    set c₀ := (innerEquiv Γ N).symm c with hc₀
    have hsame' : IsSameCoupon (spaceMap Γ δ ∘ unitSquare.domRestrict (piecePlaque hup c₀)) w.1 :=
      hsame
    refine ⟨c₀.1, hw2.trans ?_, by rw [hmap c₀]; exact hsame'⟩
    show Arrow.mk ((pieceColouring h).coupon c) = _
    rw [pieceColouring, DefectTQFT.FRS.arrow_mk_eqToHom_comp]

end FurtherTheory.FRSCorrelator

end
