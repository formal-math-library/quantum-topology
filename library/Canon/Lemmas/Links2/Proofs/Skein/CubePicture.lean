import Canon.Bridge.Proofs.Skein.Ribbon.RelationPictures
import Canon.Lemmas.Links2.Proofs.RibbonGraph.LeftFramed
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Picture
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StackedCubes

/-!
# Pictures of graphs that show a tangle in a cube

Let a closed ribbon graph show a tangle in a cube and a second closed graph outside.  It has a
picture that shows in the cube the diagram of the tangle and outside a picture of the second graph.

## Main result

* `Published2.Links.RibbonSkein.isPictureOf_of_cube`
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonSkein

open Canon Canon.Skein Canon.Skein.RibbonTangle
open _root_.RibbonSkein.OtherBridge
open Published2.Links.RibbonGraph (SlabMatch slabVector HasPicture hasPicture_ofGraph_iff)
open RibbonGraphB (unitSquare IsSameCoupon det3 dirParam outward)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : Space → M}
  {A B : RibbonGraphB.Boundary V} {E : RibbonGraphB.Diagram A B} {a b : ℝ}
  {G : Tangle V (CouponColour V)}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coupons of a tangle that is a diagram, moved to the manifold. -/
theorem mem_image_coupons_iff (hab : a < b) (m : SlabMatch a b G E)
    (w : (unitSquare → M) × Arrow V) :
    w ∈ (RibbonGraphB.Figure.image (𝓡 3) (φ ∘ slabChart a b) E.figure).2 ↔
      ∃ c ∈ ((RibbonPicture.ofGraph G).map φ : RibbonPicture V (CouponColour V) (𝓡 3) M).coupons,
        w.2 = labelArrow c.2 ∧ IsSameCoupon (fun q => c.1 ⟨q, unitSquare_eq ▸ q.2⟩) w.1 := by
  have h : ∀ c, IsSameCoupon (fun q : unitSquare => φ (G.coupon c q))
      ((φ ∘ slabChart a b) ∘ unitSquare.domRestrict (E.plaque (m.coupon c))) := fun c => by
    refine Eq.mp (congrArg (IsSameCoupon · _) (funext fun q => ?_))
      ((m.isSameCoupon c).comp_left (φ ∘ slabChart a b))
    exact congrArg φ (slabChart_slabInv hab.ne _)
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, hw, hs⟩
    obtain ⟨c, rfl⟩ := m.coupon.surjective c
    exact ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, hw.trans (m.arrow_eq c), (h c).trans hs⟩
  · rintro ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, hw, hs⟩
    exact ⟨_, ⟨m.coupon c, rfl⟩, hw.trans (m.arrow_eq c).symm, (h c).symm.trans hs⟩

/-- The point of a ribbon of a tangle that is a diagram. -/
theorem slabChart_strand (hab : a < b) (m : SlabMatch a b G E) {e : G.Strand} {t : ℝ}
    (ht : t ∈ G.domain e) :
    slabChart a b (E.strand (m.ribbon e) (dirParam (E.graph.dir (m.ribbon e)) t)) = G.curve e t :=
  (congrArg _ (m.strand_eq e t ht)).trans (slabChart_slabInv hab.ne _)

/-- Vectors at a point of a ribbon, moved to the manifold. -/
theorem push_strand (hφ : IsPositiveEmbedding o.toOther φ) (hab : a < b) (m : SlabMatch a b G E)
    {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e) (v : Space) :
    (slabSpace hφ hab).push (E.strand (m.ribbon e) (dirParam (E.graph.dir (m.ribbon e)) t))
      (slabVector a b v) = mfderiv (𝓡 3) (𝓡 3) φ (G.curve e t) v := by
  rw [slabSpace_push, RibbonGraph.slabLinear_slabVector hab.ne, slabChart_strand hab m ht]

/-- The directions of a ribbon of a tangle that is a diagram. -/
theorem smul_deriv_strand (m : SlabMatch a b G E) {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e)
    (r : ℝ) :
    (r * outward (E.graph.dir (m.ribbon e))) •
      deriv (E.strand (m.ribbon e)) (dirParam (E.graph.dir (m.ribbon e)) t) =
        slabVector a b (r • speed G e t) := by
  rw [m.deriv_strand ht, smul_smul, mul_assoc, RibbonGraphB.outward_mul_self, mul_one, map_smul]

/-- The points of a diagram, moved to the manifold, are those of the tangle. -/
theorem exists_ribbon_of_mem_image (hφ : IsPositiveEmbedding o.toOther φ) (hab : a < b)
    (m : SlabMatch a b G E) {z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V}
    (hz : z ∈ (RibbonGraphB.Figure.image (𝓡 3) (φ ∘ slabChart a b) E.figure).1) :
    ∃ d ∈ ((RibbonPicture.ofGraph G).map φ : RibbonPicture V (CouponColour V) (𝓡 3) M).ribbons,
      d.direction = ⟨z.1, z.2.1⟩ ∧ d.colour = z.2.2.2 ∧
        IsPositiveFrame (o.toFun z.1) (frame3 (x := z.1) z.2.1 d.framed.2 z.2.2.1) := by
  obtain ⟨_, ⟨r, s, hs, α, hα, β, hβ, γ, rfl⟩, rfl⟩ := hz
  obtain ⟨e, rfl⟩ := m.ribbon.surjective r
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc (0 : ℝ) 1, s = dirParam (E.graph.dir (m.ribbon e)) t :=
    ⟨_, RibbonGraphB.dirParam_mem_Icc hs, (RibbonGraphB.dirParam_dirParam _ _).symm⟩
  have htd : t ∈ G.domain e := G.Icc_subset_domain' e ht
  rw [smul_deriv_strand m htd]
  refine ⟨_, ⟨_, ⟨e, t, htd, α, hα, rfl⟩, rfl⟩,
    totalSpace_ext (congrArg φ (slabChart_strand hab m htd)).symm (push_strand hφ hab m htd _).symm,
    (m.colour_eq e).symm, ?_⟩
  have h0 : 0 < det3 (slabVector a b (α • speed G e t)) (slabVector a b (framing G e t))
      (β • E.framing (m.ribbon e) (dirParam (E.graph.dir (m.ribbon e)) t) +
        γ • deriv (E.strand (m.ribbon e)) (dirParam (E.graph.dir (m.ribbon e)) t)) := by
    refine (mul_pos (mul_pos hα hβ) (m.framing_pos e t htd)).trans_eq ?_
    rw [m.deriv_strand htd, map_smul]
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have h := ((slabSpace hφ hab).isPositiveFrame_push_iff
    (mem_univ (E.strand (m.ribbon e) (dirParam (E.graph.dir (m.ribbon e)) t))) _ _ _).2 h0
  rw [push_strand hφ hab m htd (framing G e t)] at h
  exact h

/-- The points of a tangle, moved to the manifold, are those of the diagram. -/
theorem exists_mem_image_of_ribbon (hφ : IsPositiveEmbedding o.toOther φ) (hab : a < b)
    (m : SlabMatch a b G E) {d : RibbonPoint V (𝓡 3) M}
    (hd : d ∈ ((RibbonPicture.ofGraph G).map φ :
      RibbonPicture V (CouponColour V) (𝓡 3) M).ribbons) :
    ∃ n : EuclideanSpace ℝ (Fin 3), (⟨d.direction.1, d.direction.2, n, d.colour⟩ :
      Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈
        (RibbonGraphB.Figure.image (𝓡 3) (φ ∘ slabChart a b) E.figure).1 := by
  obtain ⟨_, ⟨e, t', ht', r, hr, rfl⟩, rfl⟩ := hd
  obtain ⟨t, ht, -, hc, hv, -⟩ := exists_paramSet G e ht'
  have htd := paramSet_subset G e ht
  refine ⟨(slabSpace hφ hab).push _ _, _, ⟨m.ribbon e, dirParam (E.graph.dir (m.ribbon e)) t,
    RibbonGraphB.dirParam_mem_Icc (paramSet_subset_unit G e ht), r, hr, 1, one_pos, 0, rfl⟩,
    RibbonGraphB.sigma_tangent_ext ?_ (Prod.ext ?_ (Prod.ext rfl (m.colour_eq e)))⟩
  · exact congrArg φ ((slabChart_strand hab m htd).trans hc)
  · refine (congrArg _ (smul_deriv_strand m htd r)).trans ((push_strand hφ hab m htd _).trans ?_)
    rw [hc, hv]
    rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The image of the figure of a diagram depends on the map near the cube alone. -/
theorem image_figure_congr {β β' : ℝ × ℝ × ℝ → M} (h : β =ᶠ[𝓝ˢ (Icc 0 1)] β')
    (E : RibbonGraphB.Diagram A B) : RibbonGraphB.Figure.image (𝓡 3) β E.figure =
      RibbonGraphB.Figure.image (𝓡 3) β' E.figure := by
  have hI : ∀ p ∈ E.support, p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun p hp => by
    obtain ⟨h1, h2⟩ := E.mem_openSquare_and_mem_Icc_of_mem_support hp
    exact ⟨⟨h1.1.1.le, h1.2.1.le, h2.1⟩, h1.1.2.le, h1.2.2.le, h2.2⟩
  have hn : ∀ p ∈ E.support, β =ᶠ[𝓝 p] β' := fun p hp =>
    h.filter_mono (nhds_le_nhdsSet (hI p hp))
  refine Prod.ext (image_congr fun z hz => ?_) (Set.ext fun w => ?_)
  · have hz' := hn _ (E.fst_mem_support_of_mem_figure hz)
    refine RibbonGraphB.sigma_tangent_ext hz'.self_of_nhds ?_
    rw [hz'.mfderiv_eq]
    rfl
  · refine exists_congr fun w₀ => and_congr_right fun hw => and_congr_right fun _ => ?_
    rw [show β ∘ w₀.1 = β' ∘ w₀.1 from
      funext fun q => (hn _ (E.apply_mem_support_of_mem_figure hw q)).self_of_nhds]

/-- **The picture of a graph that shows a tangle in a cube.**  Let the closed graph `T` be the
tangle `G` in a cube and the closed graph `T₁` outside.  If a ribbon graph shows in the cube a
diagram that the tangle is, and outside a picture of `T₁`, it is a picture of `T`. -/
theorem isPictureOf_of_cube (hφ : IsPositiveEmbedding o.toOther φ) {β : ℝ × ℝ × ℝ → M}
    (hφβ : ∀ᶠ p in 𝓝ˢ (Icc 0 1), φ (slabChart (-1) 1 p) = β p)
    {T T₁ : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
    {T' T₁' : RibbonGraphB.InManifold V o} (hE : SlabMatch (-1) 1 G E) (h₁ : IsPictureOf T₁ T₁')
    (hin' : RibbonGraphB.ManifoldFigure.part T'.figure (β '' Icc 0 1) =
      RibbonGraphB.Figure.image (𝓡 3) β E.figure)
    (hout' : RibbonGraphB.ManifoldFigure.part T'.figure (β '' Icc 0 1)ᶜ =
      RibbonGraphB.ManifoldFigure.part T₁'.figure (β '' Icc 0 1)ᶜ)
    (hin : (RibbonPicture.ofGraph T.1).restrict (φ '' closedBox) = (RibbonPicture.ofGraph G).map φ)
    (hout : (RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ =
      (RibbonPicture.ofGraph T₁.1).restrict (φ '' closedBox)ᶜ) : IsPictureOf T T' := by
  have h1 : (-1 : ℝ) < 1 := by norm_num
  have hK : φ '' closedBox = β '' Icc 0 1 := by
    rw [closedBox_eq_columnBox, ← image_slabChart_Icc h1, image_image]
    exact image_congr fun p hp => hφβ.self_of_nhdsSet p hp
  rw [← image_figure_congr (β := φ ∘ slabChart (-1) 1) hφβ] at hin'
  rw [hK] at hin hout
  obtain ⟨hc, hr, hs⟩ := hasPicture_ofGraph_iff.2 h₁
  generalize β '' Icc 0 1 = K at hin hout hin' hout'
  have hproj : ∀ {S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M},
      ∀ d ∈ (RibbonPicture.ofGraph S.1).ribbons, d.framed.1 = d.direction.1 := by
    rintro S _ ⟨e, t, ht, r, hr, rfl⟩
    rfl
  let q₀ : unitSquare := ⟨0, unitSquare_eq ▸ left_mem_Icc.2 zero_le_one⟩
  refine hasPicture_ofGraph_iff.1 ⟨Set.ext fun w => ⟨fun hw => ?_, ?_⟩, fun z hz => ?_,
    fun d hd => ?_⟩
  · by_cases hwK : (range w.1 ∩ K).Nonempty
    · obtain ⟨c, hcG, h⟩ :=
        (mem_image_coupons_iff h1 hE w).1 ((congrArg Prod.snd hin').subset ⟨hw, hwK⟩)
      exact ⟨c, ((congrArg Prod.snd hin).symm.subset hcG).1, h⟩
    · have hq : w.1 q₀ ∉ K := fun h => hwK ⟨_, mem_range_self q₀, h⟩
      have hw₁ : w ∈ T₁'.coupons :=
        ((congrArg Prod.snd hout').subset ⟨hw, _, mem_range_self q₀, hq⟩).1
      rw [hc] at hw₁
      obtain ⟨c, hcT, hw2, hsame⟩ := hw₁
      obtain ⟨q₁, hq₁⟩ := hsame.range_eq.subset (mem_range_self q₀)
      exact ⟨c, ((congrArg Prod.snd hout).symm.subset ⟨hcT, _, hq₁ ▸ hq⟩).1, hw2, hsame⟩
  · rintro ⟨c, hcT, hw2, hsame⟩
    by_cases hcK : ∃ p, c.1 p ∈ K
    · exact ((congrArg Prod.snd hin').symm.subset ((mem_image_coupons_iff h1 hE w).2
        ⟨c, (congrArg Prod.snd hin).subset ⟨hcT, hcK⟩, hw2, hsame⟩)).1
    · have hq : c.1 ⟨q₀, unitSquare_eq ▸ q₀.2⟩ ∉ K := fun h => hcK ⟨_, h⟩
      have hw₁ : w ∈ T₁'.coupons := by
        rw [hc]
        exact ⟨c, ((congrArg Prod.snd hout).subset ⟨hcT, _, hq⟩).1, hw2, hsame⟩
      exact ((congrArg Prod.snd hout').symm.subset
        ⟨hw₁, _, hsame.range_eq.symm.subset (mem_range_self q₀), hq⟩).1
  · by_cases hzK : z.1 ∈ K
    · obtain ⟨d, hd, h⟩ :=
        exists_ribbon_of_mem_image hφ h1 hE ((congrArg Prod.fst hin').subset ⟨hz, hzK⟩)
      exact ⟨d, ((congrArg Prod.fst hin).symm.subset hd).1, h⟩
    · obtain ⟨d, hd, hdz, h⟩ := hr z ((congrArg Prod.fst hout').subset ⟨hz, hzK⟩).1
      refine ⟨d, ((congrArg Prod.fst hout).symm.subset ⟨hd, ?_⟩).1, hdz, h⟩
      show d.framed.1 ∉ K
      rwa [hproj d hd, hdz]
  · by_cases hdK : d.framed.1 ∈ K
    · obtain ⟨n, hn⟩ :=
        exists_mem_image_of_ribbon hφ h1 hE ((congrArg Prod.fst hin).subset ⟨hd, hdK⟩)
      exact ⟨n, ((congrArg Prod.fst hin').symm.subset hn).1⟩
    · obtain ⟨n, hn⟩ := hs d ((congrArg Prod.fst hout).subset ⟨hd, hdK⟩).1
      refine ⟨n, ((congrArg Prod.fst hout').symm.subset ⟨hn, ?_⟩).1⟩
      show d.direction.1 ∉ K
      rwa [← hproj d hd]

end Published2.Links.RibbonSkein

end
