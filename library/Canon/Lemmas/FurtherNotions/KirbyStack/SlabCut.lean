/-
Cutting a picture at a horizontal plane.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Pieces
import Canon.Lemmas.FurtherNotions.KirbyStack.Slab
import Canon.Lemmas.FurtherNotions.KirbyStack.VerticalCut

/-!
# Cutting a picture at a horizontal plane

A ribbon diagram that is the picture in a slab is cut at a plane which its ribbons cross vertically
and which no coupon meets.  The two parts are the pictures in the two slabs, and the value of the
diagram is the composite of theirs.

## Main results

* `FurtherNotions.RelativeHandlebody.fderiv_toSlab_apply`: the differential of the coordinates.
* `FurtherNotions.RelativeHandlebody.exists_slab_cut`: the cut.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB DefectTQFT.FrobeniusNetwork Topology
open scoped ContDiff Real

universe v u

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The differential of the coordinates of a slab. -/
theorem fderiv_toSlab_apply (a h : ℝ) (p v : Space) : fderiv ℝ (toSlab a h) p v =
    (-(1 / (1 + (-p 1) ^ 2) / π * v 1), 1 / (1 + p 0 ^ 2) / π * v 0, v 2 / h) := by
  have hp : ∀ i, HasFDerivAt (fun p : Space => p i) (EuclideanSpace.proj i : Space →L[ℝ] ℝ) p :=
    fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  have h1 := ((hasDerivAt_toUnitInterval (-p 1)).comp_hasFDerivAt p (hp 1).neg).prodMk
    (((hasDerivAt_toUnitInterval (p 0)).comp_hasFDerivAt p (hp 0)).prodMk
      (((hp 2).sub_const a).mul_const h⁻¹))
  have h2 := h1.congr_of_eventuallyEq (f₁ := toSlab a h) (.of_forall fun p => by
    simp [toSlab, div_eq_mul_inv])
  rw [h2.fderiv]
  simp [div_eq_mul_inv, mul_comm]

/-- In the plane of the picture, a framing that points to the viewer, up to tangent vectors, does so
in the coordinates of the slab. -/
theorem exists_framing_eq (a h : ℝ) {p τ : Space} (hp : p 1 = 0) (x : ℝ) {y b r : ℝ} (hy : 0 < y)
    (hb : 0 < b) (hr : r ≠ 0) (k : ℝ) : ∃ b' > (0 : ℝ), ∃ k' : ℝ,
    b • fderiv ℝ (toSlab a h) p (x • τ - EuclideanSpace.single 1 y) +
      k • fderiv ℝ (toSlab a h) p τ =
        b' • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + k' • r • fderiv ℝ (toSlab a h) p τ := by
  have hπ := Real.pi_pos
  refine ⟨b * (1 / π * y), mul_pos hb (mul_pos (by positivity) hy), (b * x + k) / r, ?_⟩
  have h1 : fderiv ℝ (toSlab a h) p (EuclideanSpace.single 1 y) =
      -((1 / π * y) • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) := by
    simp [fderiv_toSlab_apply, hp]
  rw [map_sub, map_smul, h1, smul_smul _ r, div_mul_cancel₀ _ hr]
  module

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B X Y : Boundary C} {P : Space → Space → Space → Prop} {Z : C}
  {F : Set ((ℝ × ℝ → Space) × Arrow C)} {a h c d : ℝ}

/-- A piece of the picture in a slab is the picture in a smaller slab. -/
theorem figure_eq_slabFigure_of_isPiece {D : Diagram A B} {T : Diagram X Y} (hh : 0 < h)
    (hac : a ≤ c) (hcd : c < d) (hd : d ≤ a + h) (hD : D.figure = slabFigure a h P Z F)
    (hT : IsPiece T D ((c - a) / h) ((d - a) / h)) : T.figure = slabFigure c (d - c) P Z F := by
  have hmap : ∀ p, scaleHeight ((c - a) / h) ((d - a) / h) (toSlab a h p) = toSlab c (d - c) p :=
    fun p => by
      have h1 : d - c ≠ 0 := (sub_pos.2 hcd).ne'
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [scaleHeight, toSlab]
      have h2 : (d - a) / h - (c - a) / h = (d - c) / h := by ring
      rw [h2]
      field_simp
      ring
  have hder : ∀ p v, slabDeriv ((c - a) / h) ((d - a) / h) (fderiv ℝ (toSlab a h) p v) =
      fderiv ℝ (toSlab c (d - c)) p v := fun p v => by
    have h1 : d - c ≠ 0 := (sub_pos.2 hcd).ne'
    rw [fderiv_toSlab_apply, fderiv_toSlab_apply, slabDeriv_apply]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have h2 : (d - a) / h - (c - a) / h = (d - c) / h := by ring
    simp only [h2]
    field_simp
  have hmem : ∀ x : ℝ, (x - a) / h ∈ Icc ((c - a) / h) ((d - a) / h) ↔ x ∈ Icc c (c + (d - c)) :=
    fun x => by
      rw [add_sub_cancel, mem_Icc, mem_Icc, div_le_div_iff_of_pos_right hh,
        div_le_div_iff_of_pos_right hh, sub_le_sub_iff_right, sub_le_sub_iff_right]
  refine Prod.ext ?_ ?_
  · ext z
    rw [hT.mem_figure_iff, hD]
    constructor
    · rintro ⟨_, ⟨p, τ, ν, hp, -, r, hr, b, hb, k, rfl⟩, hz, rfl⟩
      refine ⟨p, τ, ν, hp, (hmem _).1 hz, r, hr, b, hb, k, ?_⟩
      simp only [map_add, map_smul, hder, hmap]
    · rintro ⟨p, τ, ν, hp, hz, r, hr, b, hb, k, rfl⟩
      rw [add_sub_cancel] at hz
      refine ⟨_, ⟨p, τ, ν, hp, ⟨hac.trans hz.1, hz.2.trans hd⟩, r, hr, b, hb, k, rfl⟩,
        (hmem _).2 (by rwa [add_sub_cancel]), ?_⟩
      simp only [map_add, map_smul, hder, hmap]
  · ext w
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨i', ⟨q, hq, hq'⟩, e1, e2⟩ := hT.exists_coupon i
      have h1 : (unitSquare.domRestrict (D.plaque i'), Arrow.mk (D.colouring.coupon i')) ∈
          D.figure.2 := ⟨i', rfl⟩
      rw [hD] at h1
      obtain ⟨x, hx, -, e⟩ := h1
      obtain ⟨e3, e4⟩ := Prod.mk.inj e
      have e5 : ∀ q ∈ unitSquare, D.plaque i' q = toSlab a h (x.1 q) := fun q hq =>
        congrFun e3 ⟨q, hq⟩
      refine ⟨x, hx, ⟨q, hq, (hmem _).1 ?_⟩, Prod.ext (funext fun q => ?_) (e2.trans e4)⟩
      · rwa [e5 q hq] at hq'
      · show T.plaque i q = _
        rw [e1 q q.2, e5 q q.2, hmap]
        rfl
    · rintro ⟨x, hx, ⟨q, hq, hq'⟩, rfl⟩
      have h1 : (unitSquare.domRestrict fun q => toSlab a h (x.1 q), x.2) ∈ D.figure.2 := by
        rw [hD]
        rw [add_sub_cancel] at hq'
        exact ⟨x, hx, ⟨q, hq, hac.trans hq'.1, hq'.2.trans hd⟩, rfl⟩
      obtain ⟨i', e⟩ := h1
      obtain ⟨e3, e4⟩ := Prod.mk.inj e
      have e5 : ∀ q ∈ unitSquare, D.plaque i' q = toSlab a h (x.1 q) := fun q hq =>
        congrFun e3 ⟨q, hq⟩
      obtain ⟨i, e1, e2⟩ := hT.exists_of_coupon i' hq (by
        rw [e5 q hq]
        exact (hmem _).2 hq')
      refine ⟨i, Prod.ext (funext fun q => ?_) (e2.trans e4)⟩
      show T.plaque i q = _
      rw [e1 q q.2, e5 q q.2, hmap]
      rfl

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Cutting a picture at a horizontal plane** which the ribbons cross vertically and which no
coupon meets. -/
theorem exists_slab_cut (hθ : TensorCat.IsRibbon θ) (D : Diagram A B)
    (hD : D.figure = slabFigure a h P Z F) (hc : c ∈ Ioo a (a + h)) (hv : IsVerticalAt P c)
    (hF : ∀ x ∈ F, ∀ q ∈ unitSquare, x.1 q 2 ≠ c) (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ (Y : Boundary C) (hY : Y.IsCentred) (D₁ : Diagram A Y) (D₂ : Diagram Y B),
      D₁.figure = slabFigure a (c - a) P Z F ∧ D₂.figure = slabFigure c (a + h - c) P Z F ∧
      D.presentedVal hθ hA hB = D₁.presentedVal hθ hA hY ≫ D₂.presentedVal hθ hY hB := by
  have hh : 0 < h := by linarith [hc.1, hc.2]
  have ht : (c - a) / h ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hc.1]) hh, (div_lt_one hh).2 (by linarith [hc.2])⟩
  obtain ⟨δ, hδ, G, hG, hv⟩ := hv
  obtain ⟨Y, hY, -, -, hcut, hsec⟩ := KirbyStack.exists_isCut D (X := Z) (t := (c - a) / h)
    (F := toUnitInterval '' G) (fun z hz => by
      rw [hD] at hz
      obtain ⟨p, τ, ν, -, -, r, -, b, -, k, rfl⟩ := hz
      rfl) ht (hG.image _) (by
      refine Metric.eventually_nhds_iff.2 ⟨δ / h, div_pos hδ hh, fun u hu z hz e => ?_⟩
      rw [hD] at hz
      obtain ⟨p, τ, ν, hp, -, r, hr, b, hb, k, rfl⟩ := hz
      have h1 : |p 2 - c| < δ := by
        subst e
        have h2 : (p 2 - a) / h - (c - a) / h = (p 2 - c) / h := by ring
        rw [Real.dist_eq] at hu
        simp only [toSlab, h2, abs_div, abs_of_pos hh] at hu
        exact (div_lt_div_iff_of_pos_right hh).1 hu
      obtain ⟨h3, h4, x, y, hy, rfl⟩ := hv p τ ν hp h1
      exact ⟨by simp [toSlab, h3, toUnitInterval], ⟨_, h4, rfl⟩,
        exists_framing_eq a h h3 x hy hb hr.ne' k⟩)
    (by
      rw [hD]
      rintro _ ⟨x, hx, -, rfl⟩ q e
      refine hF x hx q q.2 ?_
      have h1 : (x.1 q 2 - a) / h = (c - a) / h := e
      rw [div_left_inj' hh.ne'] at h1
      linarith)
  have hcut₀ : D.toSurface.IsCut 0 := by simpa [level] using D.toSurface.isCut_level false
  have hcut₁ : D.toSurface.IsCut 1 := by simpa [level] using D.toSurface.isCut_level true
  have hsec₀ : A.toSurface.IsSection D.toSurface.figure 0 := by
    simpa [level] using D.toSurface.isSection_level false
  have hsec₁ : B.toSurface.IsSection D.toSurface.figure 1 := by
    simpa [level] using D.toSurface.isSection_level true
  obtain ⟨D₁, h₁⟩ := D.exists_piece hcut₀ hcut le_rfl ht.1 ht.2.le hsec₀ hsec
  obtain ⟨D₂, h₂⟩ := D.exists_piece hcut hcut₁ ht.1.le ht.2 le_rfl hsec hsec₁
  have hD' : IsPiece D D 0 1 := by
    rw [IsPiece, ← D.figure_toSurface, SurfaceDiagram.slabPart_figure]
  have h₁' := figure_eq_slabFigure_of_isPiece (c := a) (d := c) hh le_rfl hc.1 hc.2.le hD
    (by rwa [sub_self, zero_div])
  have h₂' := figure_eq_slabFigure_of_isPiece (c := c) (d := a + h) hh hc.1.le hc.2 le_rfl hD
    (by rwa [add_sub_cancel_left, div_self hh.ne'])
  refine ⟨Y, hY, D₁, D₂, h₁', h₂', ?_⟩
  have h3 := IsPiece.planarValue_comp hθ ht.1 ht.2 h₁ h₂ hD' hA hY hB
  refine (cancel_mono B.evalObjIso.hom).1 ?_
  simpa [planarValue] using h3

end FurtherNotions.RelativeHandlebody

end
