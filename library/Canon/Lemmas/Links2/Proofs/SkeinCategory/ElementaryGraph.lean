import Canon.Bridge.Proofs.Skein.Ribbon.Labels
import Canon.Bridge.Proofs.Skein.Ribbon.SpaceLift
import Canon.Lemmas.RibbonGraph.HeightProfiles
import Canon.Other.Proofs.Lemmas.Skein.SlabDiagram
import Canon.RibbonGraph.ElementaryGraph

/-!
# A coupon between two strands over the plane

The proofs draw a coupon between two vertical strands over the middle of the plane,
`Canon.Skein.SlabDiagram.strandCoupon`.  Officially a coupon with straight vertical ribbons on its
bases is an elementary ribbon graph over the square, `RibbonGraphB.Diagram.IsElementaryGraph`.  In
the coordinates of the cube over the square the first is such a graph, with the same colours.

## Main definitions and results

* `Published2.Links.SkeinCategory.HasSlabPicture`: a diagram over the square has the points, bands,
  directions, coupons and colours of a picture over the plane.
* `Published2.Links.SkeinCategory.exists_isElementaryGraph`: an elementary ribbon graph has the
  picture of a coupon between two strands.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinCategory

open Canon (CouponColour)
open Canon.Skein (RibbonPicture)
open Canon.Skein.SlabDiagram
open RibbonGraphB (Boundary Diagram det3)
open RibbonSkein.OtherBridge (labelArrow labelColour unitSquare_eq)

/-- The coordinates in the cube over the square of a point over the plane.  A viewer sees the first
coordinate of the plane and the second one of the square grow to the right; the second coordinate
of the plane grows away from the viewer, the first one of the square towards the viewer. -/
def cubePoint (z : Plane × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - z.1 1) / 2, (1 + z.1 0) / 2, z.2)

/-- The change of coordinates on tangent vectors. -/
theorem fderiv_cubePoint (z w : Plane × ℝ) :
    fderiv ℝ cubePoint z w = (-(w.1 1) / 2, w.1 0 / 2, w.2) := by
  have h (i : Fin 2) : HasFDerivAt (fun z : Plane × ℝ => z.1 i)
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ Plane ℝ)) z :=
    ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ Plane ℝ)).hasFDerivAt
  have h' := (((h 1).const_sub 1).mul_const (2⁻¹ : ℝ)).prodMk
    ((((h 0).const_add 1).mul_const (2⁻¹ : ℝ)).prodMk (hasFDerivAt_snd (p := z)))
  have e : cubePoint = fun z : Plane × ℝ => ((1 - z.1 1) * 2⁻¹, (1 + z.1 0) * 2⁻¹, z.2) := by
    funext z
    simp [cubePoint, div_eq_mul_inv]
  rw [e, h'.fderiv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The ribbon diagram `D` over the square **has the picture** `P` over the plane: its coupons are
the squares of `P` with the same colours, and its ribbons have the points, directions and colours of
those of `P`, with normals that complete the direction and the framing to a positive frame. -/
structure HasSlabPicture {A B : Boundary V} (D : Diagram A B)
    (P : RibbonPicture V (CouponColour V) ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ)) : Prop where
  coupons_eq : D.couponFigure = (fun w => (fun q : RibbonGraphB.unitSquare =>
    cubePoint (w.1 ⟨q, unitSquare_eq ▸ q.2⟩), labelArrow w.2)) '' P.coupons
  exists_ribbon : ∀ z ∈ D.strandFigure, ∃ d ∈ P.ribbons, cubePoint d.direction.1 = z.1 ∧
    fderiv ℝ cubePoint d.direction.1 d.direction.2 = z.2.1 ∧ d.colour = z.2.2.2 ∧
      0 < det3 z.2.1 (fderiv ℝ cubePoint d.framed.1 d.framed.2) z.2.2.1
  exists_strand : ∀ d ∈ P.ribbons, ∃ n, (cubePoint d.direction.1,
    fderiv ℝ cubePoint d.direction.1 d.direction.2, n, d.colour) ∈ D.strandFigure

/-- Every morphism colours the coupon of an elementary ribbon graph over the square with one upward
ribbon on each base.  Here the coupon fills the middle half of the heights. -/
theorem exists_isElementaryGraph_of_hom {X Y : V} (g : X ⟶ Y) :
    ∃ (A B : Boundary V) (D : Diagram A B) (c : Fin D.graph.coupons), D.IsElementaryGraph c ∧
      D.couponFigure = {(fun q => (1 / 2, 1 / 4 + q.1.1 / 2, 1 / 4 + q.1.2 / 2), Arrow.mk g)} ∧
      ∀ z, z ∈ D.strandFigure ↔ ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k t : ℝ,
        z.1 = (1 / 2, 1 / 2, t) ∧ z.2.1 = (0, 0, x) ∧ z.2.2.1 = (y, 0, k) ∧
          (t ∈ Icc 0 (1 / 4) ∧ z.2.2.2 = X ∨ t ∈ Icc (3 / 4) 1 ∧ z.2.2.2 = Y) := by
  obtain ⟨h, hh, hd, -, -, hmid, hmono, hsurj, h0, h1⟩ := RibbonGraphB.exists_height_profile
    (a := 3 / 2) (b := -1 / 4) (p := 1 / 3) (q := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  let D := (Diagram.elementary g).mapHeight hh hd h0 h1
  have hs (r : Fin 2) (s : ℝ) : D.strand r s = (1 / 2, 1 / 2, h (![0, 2 / 3] r + 1 / 3 * s)) := by
    show RibbonGraphB.heightMap h (Diagram.legStrand r s) = _
    fin_cases r
    · simp [Diagram.legStrand_zero_apply, RibbonGraphB.heightMap]
    · simp [Diagram.legStrand_one_apply, RibbonGraphB.heightMap]
  have hf (r : Fin 2) (s : ℝ) : D.framing r s = (1, 0, 0) := by
    show RibbonGraphB.heightLin _ (1, 0, 0) = _
    simp [RibbonGraphB.heightLin_apply]
  have hv (r : Fin 2) (s : ℝ) : deriv (D.strand r) s =
      (0, 0, deriv h (![0, 2 / 3] r + 1 / 3 * s) * (1 / 3)) := by
    have hl : HasDerivAt (fun s : ℝ => ![0, 2 / 3] r + 1 / 3 * s) (1 / 3) s := by
      simpa using ((hasDerivAt_id s).const_mul (1 / 3 : ℝ)).const_add (![0, 2 / 3] r)
    rw [show D.strand r = _ from funext (hs r)]
    exact ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
      (((hh.differentiable (by simp) _).hasDerivAt).comp s hl))).deriv
  have hend : ∀ r : Fin 2, ∃ e top, (r, e) ∈ D.graph.legs (0 : Fin 1) top ∧
      (D.strand r (RibbonGraphB.level !e)).2.2 = RibbonGraphB.level top := by
    refine Fin.forall_fin_two.2 ⟨⟨true, false, List.mem_singleton_self _, ?_⟩,
      ⟨false, true, List.mem_singleton_self _, ?_⟩⟩
    · rw [hs]
      simpa [RibbonGraphB.level] using h0
    · rw [hs]
      norm_num [RibbonGraphB.level, h1]
  refine ⟨_, _, D, (0 : Fin 1), ⟨rfl, hend, 1 / 2, fun r => ⟨1 / 2, fun s _ => ?_⟩,
    fun q _ => rfl⟩, ?_, fun z => ?_⟩
  · rw [hs r s, hf r s]
    exact ⟨rfl, rfl, rfl⟩
  · have hp : RibbonGraphB.unitSquare.domRestrict (D.plaque (0 : Fin 1)) =
        fun q => (1 / 2, 1 / 4 + q.1.1 / 2, 1 / 4 + q.1.2 / 2) := by
      funext q
      obtain ⟨-, hq⟩ := q.2
      have := (hmid (1 / 3 + 1 / 3 * q.1.2) ⟨by linarith [hq.1], by linarith [hq.2]⟩).1
      show RibbonGraphB.heightMap h (Diagram.midPlaque q) = _
      rw [Diagram.midPlaque_apply, RibbonGraphB.heightMap, this]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring
    rw [← hp]
    show range (fun _ : Fin 1 => (RibbonGraphB.unitSquare.domRestrict (D.plaque (0 : Fin 1)),
      Arrow.mk g)) = _
    rw [range_const]
  · have e1 : h (1 / 3) = 1 / 4 := by
      rw [(hmid _ ⟨le_rfl, by norm_num⟩).1]
      norm_num
    have e2 : h (2 / 3) = 3 / 4 := by
      rw [(hmid _ ⟨by norm_num, le_rfl⟩).1]
      norm_num
    have i0 (u : ℝ) : h u ∈ Icc 0 (1 / 4) ↔ u ∈ Icc 0 (1 / 3) := by
      rw [mem_Icc, mem_Icc, ← hmono.le_iff_le (a := 0) (b := u),
        ← hmono.le_iff_le (a := u) (b := 1 / 3), h0, e1]
    have i1 (u : ℝ) : h u ∈ Icc (3 / 4) 1 ↔ u ∈ Icc (2 / 3) 1 := by
      rw [mem_Icc, mem_Icc, ← hmono.le_iff_le (a := 2 / 3) (b := u),
        ← hmono.le_iff_le (a := u) (b := 1), h1, e2]
    constructor
    · rintro ⟨r, s, hs01, x, hx, y, hy, k, rfl⟩
      change Fin 2 at r
      have hpos := hd (![0, 2 / 3] r + 1 / 3 * s)
      refine ⟨x * (deriv h (![0, 2 / 3] r + 1 / 3 * s) * (1 / 3)), by positivity, y, hy,
        k * (deriv h (![0, 2 / 3] r + 1 / 3 * s) * (1 / 3)), h (![0, 2 / 3] r + 1 / 3 * s),
        hs r s, ?_, ?_, ?_⟩
      · show (x * RibbonGraphB.outward true) • deriv (D.strand r) s = _
        rw [hv]
        simp [RibbonGraphB.outward]
      · show y • D.framing r s + k • deriv (D.strand r) s = _
        rw [hf, hv]
        simp
      · obtain ⟨hs0, hs1⟩ := hs01
        fin_cases r
        · exact .inl ⟨(i0 _).2 ⟨by simp; linarith, by simp; linarith⟩, rfl⟩
        · exact .inr ⟨(i1 _).2 ⟨by simp; linarith, by simp; linarith⟩, rfl⟩
    · obtain ⟨p, v, n, Z⟩ := z
      rintro ⟨x, hx, y, hy, k, t, rfl, rfl, rfl, ht⟩
      obtain ⟨u, rfl⟩ := hsurj t
      have hpos := hd u
      rw [i0, i1] at ht
      obtain ⟨r, hr, rfl⟩ : ∃ r : Fin 2,
          3 * (u - ![0, 2 / 3] r) ∈ Icc (0 : ℝ) 1 ∧ Z = ![X, Y] r := by
        obtain ⟨⟨hu0, hu1⟩, rfl⟩ | ⟨⟨hu0, hu1⟩, rfl⟩ := ht
        · exact ⟨0, ⟨by simp; linarith, by simp; linarith⟩, rfl⟩
        · exact ⟨1, ⟨by simp; linarith, by simp; linarith⟩, rfl⟩
      have hu : ![0, 2 / 3] r + 1 / 3 * (3 * (u - ![0, 2 / 3] r)) = u := by ring
      refine ⟨r, 3 * (u - ![0, 2 / 3] r), hr, x / (deriv h u * (1 / 3)), by positivity, y, hy,
        k / (deriv h u * (1 / 3)), ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
      · rw [hs, hu]
      · show _ = (x / (deriv h u * (1 / 3)) * RibbonGraphB.outward true) • deriv (D.strand r) _
        rw [hv, hu]
        simp [RibbonGraphB.outward]
        field_simp
      · show _ = y • D.framing r _ + (k / (deriv h u * (1 / 3))) • deriv (D.strand r) _
        rw [hf, hv, hu]
        simp
        field_simp

/-- **A coupon between two strands is an elementary ribbon graph.** -/
theorem exists_isElementaryGraph {a b : V} (f : CouponColour V [(a, true)] [(b, true)]) :
    ∃ (A B : Boundary V) (D : Diagram A B) (c : Fin D.graph.coupons), D.IsElementaryGraph c ∧
      HasSlabPicture D (strandCoupon f).picture := by
  obtain ⟨A, B, D, c, hc, h1, h2⟩ := exists_isElementaryGraph_of_hom
    (X := a) (Y := b) (labelColour ⟨[(a, true)], [(b, true)], f⟩)
  have hP : (strandCoupon f).picture = _ := strandGraph_picture f
  have hp (t : ℝ) : cubePoint (middlePoint.proj, t) = (1 / 2, 1 / 2, t) := by
    simp [cubePoint, middlePoint]
  have hd (t x : ℝ) : fderiv ℝ cubePoint (middlePoint.proj, t) ((0 : Plane), x) = (0, 0, x) := by
    simp [fderiv_cubePoint]
  refine ⟨A, B, D, c, hc, ?_, ?_, ?_⟩
  · rw [h1, hP]
    refine Eq.trans ?_ (image_singleton (f := _) (a := _)).symm
    refine congrArg singleton (Prod.ext (funext fun q => ?_) rfl)
    show _ = cubePoint (middleSquare q)
    rw [middleSquare_apply]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp [cubePoint]
    · simp [cubePoint]
      ring
  · intro z hz
    obtain ⟨x, hx, y, hy, k, t, e1, e2, e3, ht⟩ := (h2 z).1 hz
    refine ⟨(⟨(middlePoint.proj, t), (middlePoint.2, (0 : ℝ))⟩,
      ⟨(middlePoint.proj, t), ((0 : Plane), x)⟩, z.2.2.2), ?_, ?_, ?_, rfl, ?_⟩
    · rw [hP]
      obtain ⟨ht, hc⟩ | ⟨ht, hc⟩ := ht
      · exact .inl ⟨t, ht, x, hx, by rw [hc]⟩
      · exact .inr ⟨t, ht, x, hx, by rw [hc]⟩
    · exact (hp t).trans e1.symm
    · exact (hd t x).trans e2.symm
    · have hf : fderiv ℝ cubePoint (middlePoint.proj, t) (middlePoint.2, (0 : ℝ)) =
          (0, -1 / 2, 0) := by
        rw [fderiv_cubePoint]
        simp [middlePoint]
      show 0 < det3 z.2.1 (fderiv ℝ cubePoint (middlePoint.proj, t) (middlePoint.2, (0 : ℝ))) _
      rw [hf, e2, e3]
      have := mul_pos hx hy
      norm_num [det3]
      linarith
  · rw [hP]
    rintro _ (⟨t, ht, x, hx, rfl⟩ | ⟨t, ht, x, hx, rfl⟩)
    · exact ⟨(1, 0, 0), (h2 _).2 ⟨x, hx, 1, one_pos, 0, t, hp t, hd t x, rfl, .inl ⟨ht, rfl⟩⟩⟩
    · exact ⟨(1, 0, 0), (h2 _).2 ⟨x, hx, 1, one_pos, 0, t, hp t, hd t x, rfl, .inr ⟨ht, rfl⟩⟩⟩

end Published2.Links.SkeinCategory

end
