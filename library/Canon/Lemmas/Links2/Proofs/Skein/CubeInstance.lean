/-
Instances of the skein relation in a coordinate cube as tangles cut out of closed graphs.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.BoxedDiagram
import Canon.Lemmas.Links2.Proofs.Skein.CubeEmbedding
import Canon.Lemmas.Links2.Proofs.Skein.CubePicture
import Canon.Lemmas.Links2.Proofs.Skein.CutOutPicture
import Canon.Lemmas.Links2.Proofs.Skein.GluedCube
import Canon.Lemmas.Links2.Proofs.Skein.PrescribedBands
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.UprightFigure

/-!
# Instances of the skein relation as tangles cut out of closed graphs

An instance of the skein relation of a ribbon category is given by ribbon graphs of an oriented
3-manifold that agree outside an oriented coordinate cube and are drawn in the cube by expressions
in elementary graphs (`RibbonSkein.IsRelationInstance`).  These ribbon graphs are the pictures of
closed graphs, given by framed curves and squares, that agree outside the cube of a positive
embedding of space (`Canon.Skein.IsPositiveEmbedding`), and tangles with the same ends are cut out
of the closed graphs there.

## Main results

* `Published2.Links.RibbonSkein.exists_cutOut`: for diagrams over the square.
* `Published2.Links.RibbonSkein.exists_cutOut_of_isRelationInstance`: for instances of the skein
  relation.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonSkein

open Canon Canon.Skein Canon.Skein.RibbonTangle
open _root_.RibbonSkein.OtherBridge
open Published2.Links.RibbonGraph (SlabMatch hasPicture_ofGraph_iff collarRibbons)
open RibbonGraphB (ManifoldFigure level outward)
open RibbonGraphB.Diagram (depth)

section Segments

variable {C : Type u} {A B : RibbonGraphB.Boundary C} {η : ℝ}

/-- The vertical segments of length `η` over the points of two boundaries. -/
def collarSegments (A B : RibbonGraphB.Boundary C) (η : ℝ) : Set (ℝ × ℝ × ℝ) :=
  ⋃ top : Bool, ⋃ a ∈ (if top then B else A).pts,
    (fun h : ℝ => (a.1.1, a.1.2, level top - outward top * h)) '' Icc 0 η

/-- The segments over the boundaries are compact. -/
theorem isCompact_collarSegments : IsCompact (collarSegments A B η) :=
  isCompact_iUnion fun top => (if top then B else A).finite.isCompact_biUnion fun a _ =>
    isCompact_Icc.image (by fun_prop)

/-- The points of the segments over the boundaries. -/
theorem mem_collarSegments_iff {p : ℝ × ℝ × ℝ} : p ∈ collarSegments A B η ↔ ∃ top : Bool,
    ∃ a ∈ (if top then B else A).pts, p.1 = a.1.1 ∧ p.2.1 = a.1.2 ∧ depth top p ∈ Icc 0 η := by
  simp only [collarSegments, mem_iUnion, exists_prop]
  refine exists_congr fun top => exists_congr fun a => and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨h, hh, rfl⟩
    refine ⟨rfl, rfl, ?_⟩
    cases top <;> simpa [depth, level, outward] using hh
  · refine ⟨_, h.2.2, Prod.ext h.1.symm (Prod.ext h.2.1.symm ?_)⟩
    cases top <;> simp [depth, level, outward]

end Segments

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : Space → M}
  {A B : RibbonGraphB.Boundary V} {E : RibbonGraphB.Diagram A B} {η : ℝ}
  {G : Tangle V (CouponColour V)} {w : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **A ribbon graph that is a diagram in a cube, with the bands of a tangle near the faces.**  The
ribbon graph is the picture of a closed graph whose ribbons in the collars of the cube are those of
the tangle that the diagram is. -/
theorem exists_collars (hφ : IsPositiveEmbedding o.toOther φ) {T' : RibbonGraphB.InManifold V o}
    (m : SlabMatch (-1) 1 G E) (hη : η < 1 / 2) (hG : IsBoxed G (2 * η)) (hw : ContDiff ℝ ∞ w)
    (hcol : ∀ d, d ∈ (RibbonPicture.ofGraph G).ribbons ∧ 1 - 2 * η ≤ |d.framed.proj 1| ↔
      d ∈ collarRibbons A B w η)
    (hin : ManifoldFigure.part T'.figure (φ '' closedBox) =
      RibbonGraphB.Figure.image (𝓡 3) (φ ∘ slabChart (-1) 1) E.figure) :
    ∃ T₁ : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M, IsPictureOf T₁ T' ∧
      (∀ z ∈ closedBox, φ z ∈ (RibbonPicture.ofGraph T₁.1).ribbonSet → |z 0| < 1 ∧ |z 2| < 1) ∧
      (∀ c, (∀ p ∈ Icc (0 : ℝ × ℝ) 1, T₁.1.coupon c p ∈
          φ '' {z ∈ modelBox | |z 1| < 1 - 2 * η}) ∨
        ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T₁.1.coupon c p ∉ φ '' closedBox) ∧
      ∀ q : RibbonPoint V (𝓡 3) M, q.framed.proj ∈ φ '' {z ∈ closedBox | 1 - 2 * η ≤ |z 1|} →
        (q ∈ (RibbonPicture.ofGraph T₁.1).ribbons ↔ q ∈ ((RibbonPicture.ofGraph G).map φ :
          RibbonPicture V (CouponColour V) (𝓡 3) M).ribbons) := by
  have h1 : (-1 : ℝ) < 1 := by norm_num
  have hinj := hφ.1.injective
  have hK : ∀ p ∈ collarSegments A B η, slabChart (-1) 1 p ∈ closedBox ∧
      1 - 2 * η ≤ |slabChart (-1) 1 p 1| := fun p hp => by
    obtain ⟨top, a, ha, h2, h3, h4⟩ := mem_collarSegments_iff.1 hp
    refine ⟨?_, (RibbonGraph.one_sub_le_abs_iff _).2
      ⟨top, by rw [slabInv_slabChart h1.ne]; exact h4.2⟩⟩
    rw [closedBox_eq_columnBox, ← image_slabChart_Icc h1]
    refine mem_image_of_mem _ ?_
    obtain ⟨⟨h5, h5'⟩, h6, h6'⟩ := (if top then B else A).mem_openSquare a ha
    have h7 : p.2.2 ∈ Icc (0 : ℝ) 1 := by
      cases top <;> simp only [depth, level, outward, mem_Icc] at h4 <;> simp at h4 <;>
        constructor <;> linarith [h4.1, h4.2]
    exact ⟨⟨h2 ▸ h5.le, h3 ▸ h6.le, h7.1⟩, h2 ▸ h5'.le, h3 ▸ h6'.le, h7.2⟩
  have hseg : ∀ d ∈ (RibbonPicture.ofGraph G).ribbons, 1 - 2 * η ≤ |d.framed.proj 1| →
      ∃ p ∈ collarSegments A B η,
        d.framed = ⟨slabChart (-1) 1 p, slabLinear (-1) 1 (w p)⟩ := fun d hd h => by
    obtain ⟨top, a, ha, p, c, -, h2, h3, h4, rfl⟩ := (hcol d).1 ⟨hd, h⟩
    exact ⟨p, mem_collarSegments_iff.2 ⟨top, a, ha, h2, h3, h4⟩, rfl⟩
  have hF1 : ∀ x ∈ T'.strands, x.1 ∈ φ '' closedBox → ∃ d ∈ (RibbonPicture.ofGraph G).ribbons,
      tangentMap (𝓡 3) (𝓡 3) φ d.direction = ⟨x.1, x.2.1⟩ ∧ d.colour = x.2.2.2 ∧
        IsPositiveFrame (o.toFun x.1) (frame3 (x := x.1) x.2.1
          (tangentMap (𝓡 3) (𝓡 3) φ d.framed).2 x.2.2.1) := fun x hx hxK => by
    obtain ⟨_, ⟨d, hd, rfl⟩, h⟩ :=
      exists_ribbon_of_mem_image hφ h1 m ((congrArg Prod.fst hin).subset ⟨hx, hxK⟩)
    exact ⟨d, hd, h⟩
  have hF2 : ∀ d ∈ (RibbonPicture.ofGraph G).ribbons, ∃ n : EuclideanSpace ℝ (Fin 3),
      (⟨(tangentMap (𝓡 3) (𝓡 3) φ d.direction).1, (tangentMap (𝓡 3) (𝓡 3) φ d.direction).2, n,
        d.colour⟩ : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ T'.strands :=
    fun d hd => by
      obtain ⟨n, hn⟩ := exists_mem_image_of_ribbon hφ h1 m (mem_image_of_mem _ hd)
      exact ⟨n, ((congrArg Prod.fst hin).symm.subset hn).1⟩
  have hcoupon : ∀ c ∈ T'.coupons, (range c.1 ∩ φ '' closedBox).Nonempty →
      range c.1 ⊆ φ '' {z ∈ modelBox | |z 1| < 1 - 2 * η} := fun c hc hcK x hx => by
    obtain ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, -, hs⟩ :=
      (mem_image_coupons_iff h1 m c).1 ((congrArg Prod.snd hin).subset ⟨hc, hcK⟩)
    obtain ⟨q, hq⟩ := hs.range_eq.subset hx
    exact ⟨G.coupon j q, hG.coupon_mem j q (unitSquare_eq ▸ q.2), hq⟩
  have hpush : ∀ p, (⟨φ (slabChart (-1) 1 p), (slabSpace hφ h1).push p (w p)⟩ :
      TangentBundle (𝓡 3) M) = tangentMap (𝓡 3) (𝓡 3) φ
        ⟨slabChart (-1) 1 p, slabLinear (-1) 1 (w p)⟩ := fun p =>
    Bundle.TotalSpace.ext rfl (heq_of_eq (slabSpace_push hφ h1 p (w p)))
  -- the bands of the tangle in the collars
  have hG' : ∀ d ∈ (RibbonPicture.ofGraph G).ribbons, ∀ p ∈ collarSegments A B η,
      d.framed.proj = slabChart (-1) 1 p → tangentMap (𝓡 3) (𝓡 3) φ d.framed =
        ⟨φ (slabChart (-1) 1 p), (slabSpace hφ h1).push p (w p)⟩ := fun d hd p hp he => by
    obtain ⟨p', -, hd'⟩ := hseg d hd (he ▸ (hK p hp).2)
    obtain rfl : p' = p := slabChart_injective h1 (by rw [← he, hd'])
    rw [hd', hpush]
  obtain ⟨T₁, hT₁, hband⟩ := exists_isPictureOf_band T' (slabSpace hφ h1)
    (isCompact_collarSegments (A := A) (B := B) (η := η)) (subset_univ _) hw.contDiffOn
    (fun x hx p hp hxp => by
      obtain ⟨d, hd, h2, -, h3⟩ := hF1 x hx ⟨_, (hK p hp).1, hxp⟩
      have h4 : d.framed.proj = slabChart (-1) 1 p := hinj (by
        rw [← RibbonPicture.direction_proj G d hd]
        exact (congrArg Bundle.TotalSpace.proj h2).trans hxp.symm)
      have h5 : ((tangentMap (𝓡 3) (𝓡 3) φ d.framed).2 : Space) = (slabSpace hφ h1).push p (w p) :=
        congrArg (fun v : TangentBundle (𝓡 3) M => (v.2 : Space)) (hG' d hd p hp h4)
      exact h5 ▸ h3)
    (fun c hc => by
      rw [disjoint_left]
      rintro _ hr ⟨p, hp, rfl⟩
      obtain ⟨z, hz, hzp⟩ := hcoupon c hc ⟨_, hr, _, (hK p hp).1, rfl⟩ hr
      obtain rfl : z = slabChart (-1) 1 p := hinj hzp
      exact hz.2.not_ge (hK p hp).2)
  have hband' : ∀ d ∈ (RibbonPicture.ofGraph T₁.1).ribbons, ∀ p ∈ collarSegments A B η,
      d.framed.proj = φ (slabChart (-1) 1 p) → d.framed =
        ⟨φ (slabChart (-1) 1 p), (slabSpace hφ h1).push p (w p)⟩ := by
    rintro _ ⟨e, t, ht, r, hr, rfl⟩ p hp he
    exact Bundle.TotalSpace.ext he (heq_of_eq (hband e t ht p hp he.symm))
  obtain ⟨hc, hr, hs⟩ := hasPicture_ofGraph_iff.2 hT₁
  -- a point of the closed graph in the cube is a point of the tangle
  have hF3 : ∀ d ∈ (RibbonPicture.ofGraph T₁.1).ribbons, d.framed.proj ∈ φ '' closedBox →
      ∃ d' ∈ (RibbonPicture.ofGraph G).ribbons, d.framed.proj = φ d'.framed.proj ∧
        tangentMap (𝓡 3) (𝓡 3) φ d'.direction = d.direction ∧ d'.colour = d.colour := by
    intro d hd hdK
    obtain ⟨n, hn⟩ := hs d hd
    obtain ⟨d', hd', h2, h3, -⟩ := hF1 _ hn (by
      rw [← RibbonPicture.direction_proj T₁.1 d hd] at hdK
      exact hdK)
    refine ⟨d', hd', ?_, h2, h3⟩
    rw [← RibbonPicture.direction_proj T₁.1 d hd, ← RibbonPicture.direction_proj G d' hd']
    exact (congrArg Bundle.TotalSpace.proj h2).symm
  refine ⟨T₁, hT₁, fun z hz hzT => ?_, fun c => ?_, fun q hq => ⟨fun hqT => ?_, ?_⟩⟩
  · obtain ⟨d, hd, hdz : d.framed.proj = φ z⟩ := hzT
    obtain ⟨_, ⟨e, t, ht, r, -, rfl⟩, h2, -⟩ := hF3 d hd (hdz ▸ mem_image_of_mem φ hz)
    obtain rfl : z = G.curve e t := hinj (hdz.symm.trans h2)
    obtain ⟨h0, -, -, h3⟩ := hG.curve_mem e ht
    exact ⟨h0, h3⟩
  · refine or_iff_not_imp_right.2 fun h p hp => ?_
    push Not at h
    obtain ⟨p', hp', h⟩ := h
    have hm : ((fun q : RibbonGraphB.unitSquare => T₁.1.coupon c q), labelArrow (T₁.1.label c)) ∈
        T'.coupons := hT₁.coupons_eq ▸ ⟨c, rfl, .refl _⟩
    exact hcoupon _ hm ⟨_, ⟨⟨p', unitSquare_eq ▸ hp'⟩, rfl⟩, h⟩ ⟨⟨p, unitSquare_eq ▸ hp⟩, rfl⟩
  · obtain ⟨z, ⟨hz, hz1⟩, hzq⟩ := hq
    obtain ⟨d, hd, h2, h3, h4⟩ := hF3 q hqT (hzq ▸ mem_image_of_mem φ hz)
    obtain rfl : z = d.framed.proj := hinj (hzq.trans h2)
    obtain ⟨p, hp, hd'⟩ := hseg d hd hz1
    refine ⟨d, hd, Prod.ext ?_ (Prod.ext h3 h4)⟩
    have h5 : d.framed.proj = slabChart (-1) 1 p := congrArg Bundle.TotalSpace.proj hd'
    exact (hG' d hd p hp h5).trans (hband' q hqT p hp (h2.trans (congrArg φ h5))).symm
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨z, ⟨hz, hz1⟩, hzq⟩ := hq
    obtain rfl : z = d.framed.proj := hinj hzq
    obtain ⟨p, hp, hd'⟩ := hseg d hd hz1
    have h5 : d.framed.proj = slabChart (-1) 1 p := congrArg Bundle.TotalSpace.proj hd'
    obtain ⟨n, hn⟩ := hF2 d hd
    obtain ⟨q, hqT, h6, h7, -⟩ := hr _ hn
    have h8 : q.framed.proj = φ (slabChart (-1) 1 p) := by
      rw [← RibbonPicture.direction_proj T₁.1 q hqT, h6, ← h5,
        ← RibbonPicture.direction_proj G d hd]
      rfl
    have h9 : q = (tangentMap (𝓡 3) (𝓡 3) φ d.framed, tangentMap (𝓡 3) (𝓡 3) φ d.direction,
        d.colour) :=
      Prod.ext ((hband' q hqT p hp h8).trans (hG' d hd p hp h5).symm) (Prod.ext h6 h7)
    rwa [h9] at hqT

/-- **Graphs that are drawn in an oriented coordinate cube are closed graphs out of which tangles
are cut.**  The graphs `T' i` agree outside the cube `β` and are the diagrams `F i` in it, whose
ends lie in the middle plane, framed by the first coordinate direction. -/
theorem exists_cutOut {β : ℝ × ℝ × ℝ → M} (hβ : RibbonGraphB.IsOrientedCube o β) {n : ℕ}
    {T' : Fin n → RibbonGraphB.InManifold V o} {F : Fin n → RibbonGraphB.Diagram A B}
    (hmid : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0))
    (hout : ∀ i j, ManifoldFigure.part (T' i).figure (β '' Icc 0 1)ᶜ =
      ManifoldFigure.part (T' j).figure (β '' Icc 0 1)ᶜ)
    (hin : ∀ i, ManifoldFigure.part (T' i).figure (β '' Icc 0 1) =
      RibbonGraphB.Figure.image (𝓡 3) β (F i).figure) :
    ∃ (φ : Space → M) (T : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M)
      (G : Fin n → Tangle V (CouponColour V)) (δ : ℝ), IsPositiveEmbedding o.toOther φ ∧
      (∀ i j, (RibbonPicture.ofGraph (T i).1).restrict (φ '' closedBox)ᶜ =
        (RibbonPicture.ofGraph (T j).1).restrict (φ '' closedBox)ᶜ) ∧
      ∀ i, IsPictureOf (T i) (T' i) ∧ IsBoxed (G i) δ ∧ IsClosedCutOut φ (T i) (G i) ∧
        Nonempty (SlabMatch (-1) 1 (G i) (F i)) := by
  have h1 : (-1 : ℝ) < 1 := by norm_num
  obtain ⟨φ, hφ, hφβ⟩ := exists_isPositiveEmbedding_cube hβ
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · exact ⟨φ, isEmptyElim, isEmptyElim, 0, hφ, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  choose η hη using fun i => RibbonGraph.exists_isCollar (F i)
  obtain ⟨ε, hε, hε3⟩ : ∃ ε, (∀ i, RibbonGraph.IsCollar (F i) ε) ∧ ε ≤ 1 / 3 := by
    have h2 := (eventually_all.2 fun i => Ioo_mem_nhdsGT (hη i).pos).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num))
    obtain ⟨ε, h2, h3⟩ := h2.exists
    exact ⟨ε, fun i => (hη i).mono h3.1 (h2 i).2.le, h3.2.le⟩
  obtain ⟨w, hw, hwK⟩ := RibbonGraph.exists_sideField A B
  choose G m hG hcol using fun i => RibbonGraph.exists_isBoxed (hε i) hmid hw
    fun top a ha p h2 h3 h4 => hwK top a ha p h2 h3 ⟨h4.1, h4.2.trans hε3⟩
  have hK : φ '' closedBox = β '' Icc 0 1 := by
    rw [closedBox_eq_columnBox, ← image_slabChart_Icc h1, image_image]
    exact image_congr fun p hp => hφβ.self_of_nhdsSet p hp
  obtain ⟨T₁, hT₁, hside, hcoupon, hcollar⟩ := exists_collars hφ (m i₀).some (hε i₀).lt_half (hG i₀)
    hw (hcol i₀) (T' := T' i₀) (by
      rw [hK, hin, image_figure_congr (β := φ ∘ slabChart (-1) 1) hφβ])
  have hT : ∀ i, ∃ T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M,
      (RibbonPicture.ofGraph T.1).restrict (φ '' closedBox) = (RibbonPicture.ofGraph (G i)).map φ ∧
      (RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ =
        (RibbonPicture.ofGraph T₁.1).restrict (φ '' closedBox)ᶜ := fun i => by
    refine exists_graph_of_collars hφ (hG i) (hG i).pos le_rfl hside hcoupon fun q hq => ?_
    have key : ∀ j k,
        q ∈ ((RibbonPicture.ofGraph (G j)).map φ :
          RibbonPicture V (CouponColour V) (𝓡 3) M).ribbons →
        q ∈ ((RibbonPicture.ofGraph (G k)).map φ :
          RibbonPicture V (CouponColour V) (𝓡 3) M).ribbons := by
      rintro j k ⟨d, hd, rfl⟩
      obtain ⟨z, hz, hzd⟩ := hq
      obtain rfl : z = d.framed.proj := hφ.1.injective hzd
      exact ⟨d, ((hcol k d).2 ((hcol j d).1 ⟨hd, hz.2⟩)).1, rfl⟩
    exact (hcollar q hq).trans ⟨key i₀ i, key i i₀⟩
  choose T hTin hTout using hT
  exact ⟨φ, T, G, _, hφ, fun i j => (hTout i).trans (hTout j).symm, fun i =>
    ⟨isPictureOf_of_cube hφ hφβ (m i).some hT₁ (hin i) (hout i i₀) (hTin i) (hTout i), hG i,
      isClosedCutOut_of_picture hφ (hG i) (hTin i), m i⟩⟩

/-- **Instances of the skein relation in a cube come from tangles cut out of closed graphs.** -/
theorem exists_cutOut_of_isRelationInstance [BraidedCategory V] {k : Type*} [CommRing k]
    [Preadditive V] [Linear k V] [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}
    {n : ℕ} {c : Fin n → k} {T' : Fin n → RibbonGraphB.InManifold V o} {β : ℝ × ℝ × ℝ → M}
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (h : _root_.RibbonSkein.IsRelationInstance θ o c T' β D) :
    ∃ (φ : Space → M) (T : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M)
      (G : Fin n → Tangle V (CouponColour V)) (δ : ℝ)
      (F : Fin n → RibbonGraphB.Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)),
      IsPositiveEmbedding o.toOther φ ∧
      (∀ i j, (RibbonPicture.ofGraph (T i).1).restrict (φ '' closedBox)ᶜ =
        (RibbonPicture.ofGraph (T j).1).restrict (φ '' closedBox)ᶜ) ∧
      ∀ i, IsPictureOf (T i) (T' i) ∧ IsBoxed (G i) δ ∧ IsClosedCutOut φ (T i) (G i) ∧
        Nonempty (SlabMatch (-1) 1 (G i) (F i)) ∧ (F i).figure = (D i).figure := by
  choose F hF using fun i => RibbonDiagramB.isDrawn (D i)
  have hmid : ∀ Z : FreeMonoidalCategory (V × Bool), ∀ a ∈ (RibbonDiagramB.boundary Z).pts,
      a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0) := fun Z a ha =>
    ⟨(RibbonDiagramB.boundary_point_shape ha).1, (RibbonDiagramB.boundary_point_shape ha).2.1⟩
  obtain ⟨φ, T, G, δ, hφ, hout, hT⟩ := exists_cutOut h.2.1 (F := F)
    (fun top => by cases top <;> exact hmid _) h.2.2.1
    fun i => (h.2.2.2.1 i).trans (congrArg _ (hF i).symm)
  exact ⟨φ, T, G, δ, F, hφ, hout, fun i =>
    ⟨(hT i).1, (hT i).2.1, (hT i).2.2.1, (hT i).2.2.2, hF i⟩⟩

end Published2.Links.RibbonSkein
