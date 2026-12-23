/-
The colours at the coupons of a graph with coupons on the ribbons of another graph.
-/
import Canon.Lemmas.FurtherTheory.Ribbonisation.Proofs.ShowsIn
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.HalfColours

/-!
# The colours at the coupons

A graph in a bordism gets a coupon on every ribbon, and each half of a ribbon a colour.  Then the
objects at the bases of the coupons of the new graph are those of the halves that end there.

## Main results

* `FurtherNotions.DualGraph.baseColour_eq_of_coupon`: at the coupons of the old graph.
* `FurtherNotions.DualGraph.baseColour_eq_of_cube`: at the new coupons.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter DGGPR
open DGGPR.Spanning (axisPoints column)
open FurtherTheory.Orbifold (map_slab_axisPoints)
open LatticeConjectures.Skein (shapePoints shapeFigure)
open StandardForms.SkeinBaseChange (HasLegs hasLegs_shape)

noncomputable section

universe v u v' u'

namespace FurtherNotions.DualGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {G H : CobordismGraph (S := S) (S' := S') W} {ψ ψ' : ℝ × ℝ × ℝ → W.carrier}
  {β : Fin G.diagram.graph.ribbons → ℝ × ℝ × ℝ → W.carrier}
  {m : Fin G.diagram.graph.ribbons → ℝ}
  {f : ∀ r, G.diagram.colouring.ribbon r ⟶ G.diagram.colouring.ribbon r}
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The data of a graph with other colours have their ribbons attached. -/
theorem hasLegs_dataWith (T : CobordismGraph (S := S) (S' := S') W)
    (χ : T.diagram.graph.Colouring V) : HasLegs (dataWith T χ) :=
  { hasLegs_shape T.diagram with }

/-- **At a coupon of the old graph** the halves of ribbons that end there have their colours. -/
theorem baseColour_eq_of_coupon (hψ : IsClosedChart G ψ) (hβ : HasCubes G β)
    (hm : IsMiddle G ψ β m) (hψ' : IsClosedChart H ψ') (hH : H.figure = withCoupons G β f)
    {a : Fin G.diagram.graph.ribbons × Bool → V} {κ : W.carrier → V}
    (hκ : ∀ b, ∀ x ∈ half G ψ m b, κ x = a b) (χ : H.diagram.graph.Colouring V)
    (hχ : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, H.diagram.strand ρ s ∈ openCube →
      κ (ψ' (H.diagram.strand ρ s)) = χ.ribbon ρ)
    {c : Fin H.diagram.graph.coupons} {c' : Fin G.diagram.graph.coupons}
    (hsame : IsSameCoupon (ψ' ∘ unitSquare.domRestrict (H.diagram.plaque c))
      (ψ ∘ unitSquare.domRestrict (G.diagram.plaque c')))
    (χ' : G.diagram.graph.Colouring V)
    (hχ' : ∀ top, ∀ b ∈ G.diagram.graph.legs c' top, a b = χ'.ribbon b.1) (top : Bool) :
    G.diagram.graph.baseColour χ'.ribbon c' top = H.diagram.graph.baseColour χ.ribbon c top := by
  -- the part of the bordism near the coupon
  let U : Set W.carrier := (𝓡∂ (2 + 1)).interior W.carrier ∩ ((⋃ r, β r '' Icc 0 1)ᶜ ∩
    (⋃ b ∈ {b : Fin G.diagram.graph.ribbons × Bool | ∀ top, b ∉ G.diagram.graph.legs c' top},
      closedHalf G ψ m b)ᶜ)
  have hU : IsOpen U := by
    refine ((𝓡∂ (2 + 1)).isOpen_interior (n := ∞) (by simp)).inter (IsOpen.inter ?_ ?_)
    · exact (isClosed_iUnion_of_finite fun r => (isCompact_Icc.image
        (hβ.isOrientedCube r).1.continuous).isClosed).isOpen_compl
    · exact ((Set.toFinite _).isClosed_biUnion fun b _ => isClosed_closedHalf hψ m b).isOpen_compl
  have hball : ∀ r, ψ (G.diagram.strand r (m r)) ∈ β r '' Icc 0 1 := fun r =>
    ⟨_, mem_Icc_space_iff.2 ⟨by norm_num, by norm_num, by norm_num⟩, (hm r).2.2.symm⟩
  have hcoupon : ∀ q ∈ unitSquare, ψ (G.diagram.plaque c' q) ∈ U := by
    intro q hq
    have h1 : ∀ r, ψ (G.diagram.plaque c' q) ∉ β r '' Icc 0 1 := hβ.notMem
      ((hψ.mem_figure_snd_iff (_, Arrow.mk (G.diagram.colouring.coupon c'))).2
        ⟨c', rfl, IsSameCoupon.refl _⟩) ⟨q, hq⟩
    refine ⟨hψ.mem_interior (G.diagram.plaque_mem_support c' hq)
      (G.diagram.plaque_mem_openCube c' q hq), fun h => ?_, fun h => ?_⟩
    · obtain ⟨r, h⟩ := mem_iUnion.1 h
      exact h1 r h
    · simp only [mem_iUnion, exists_prop] at h
      obtain ⟨b, hb, u, hu, h0, e⟩ := h
      obtain ⟨ε, top, hl, rfl, -⟩ := G.diagram.strand_plaque b.1 c' u q hu hq (hψ.injOn
        (G.diagram.strand_mem_support b.1 hu) (G.diagram.plaque_mem_support c' hq) e)
      by_cases hε : ε = b.2
      · exact hb top (by rwa [hε] at hl)
      · refine h1 b.1 ?_
        have h2 := (hm b.1).1
        have h3 : level ε = m b.1 := by
          cases h3 : b.2 <;> cases ε <;> simp [h3, outward, level] at h0 hε ⊢ <;>
            linarith [h2.1, h2.2]
        rw [← e, h3]
        exact hball b.1
  refine baseColour_eq_of_points (I := 𝓡∂ (2 + 1)) (ψ := ψ') (ψ' := ψ) (S := dataWith H χ)
    (S' := dataWith G χ') (hasLegs_dataWith H χ) (hasLegs_dataWith G χ') hsame hψ'.injOn hψ.injOn
    hψ'.continuousOn hψ.continuousOn (fun q hq => (hψ'.mdifferentiableAt
      (H.diagram.plaque_mem_support c hq) (H.diagram.plaque_mem_openCube c q hq)).1)
    (fun q hq => hψ.mdifferentiableAt (G.diagram.plaque_mem_support c' hq)
      (G.diagram.plaque_mem_openCube c' q hq)) hU (fun q hq => ?_) (fun z hz => ?_) top
  · obtain ⟨q', e⟩ := hsame.range_eq.superset ⟨⟨q, hq⟩, rfl⟩
    exact (show _ = ψ' (H.diagram.plaque c q) from e) ▸ hcoupon q' q'.2
  · have hgap : ∀ r, z.1 ∉ β r '' Icc 0 1 := fun r h => hz.2.1 (mem_iUnion.2 ⟨r, h⟩)
    have hattached : ∀ b, z.1 ∈ half G ψ m b → κ z.1 = χ'.ribbon b.1 := fun b hb => by
      by_cases h : ∀ top, b ∉ G.diagram.graph.legs c' top
      · exact (hz.2.2 (mem_biUnion h (half_subset_closedHalf m b hb))).elim
      · push Not at h
        obtain ⟨top, h⟩ := h
        exact (hκ b _ hb).trans (hχ' top b h)
    rw [mem_image_iff_mem_paint (κ := κ) hψ' χ hz.1 fun ρ s hs e => e ▸ hχ ρ s hs
        (hψ'.mem_openCube (H.diagram.strand_mem_support ρ hs) (e.symm ▸ hz.1)),
      mem_image_iff_mem_paint (κ := κ) hψ χ' hz.1 fun r s hs e => ?_, hH]
    · constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy.1, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y, ⟨hy, fun r t ht e => hgap r ⟨_, mem_Icc_space_iff.2 ⟨by norm_num, by norm_num,
          by linarith [ht.1], by linarith [ht.2]⟩, e.symm⟩⟩, rfl⟩
    · have hne : s ≠ m r := by
        rintro rfl
        exact hgap r (e ▸ hball r)
      rcases lt_or_gt_of_ne hne with h | h
      · exact hattached (r, false) ⟨s, hs, by simp [outward, h], e⟩
      · exact hattached (r, true) ⟨s, hs, by simp [outward, h], e⟩

/-- **At a new coupon** the two halves of the ribbon have their colours. -/
theorem baseColour_eq_of_cube (hψ : IsClosedChart G ψ)
    (hG : ∀ r, G.diagram.graph.annular r = false) (hβ : HasCubes G β)
    (hm : IsMiddle G ψ β m) (hψ' : IsClosedChart H ψ') (hH : H.figure = withCoupons G β f)
    {a : Fin G.diagram.graph.ribbons × Bool → V} {κ : W.carrier → V}
    (hκ : ∀ b, ∀ x ∈ half G ψ m b, κ x = a b) (χ : H.diagram.graph.Colouring V)
    (hχ : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, H.diagram.strand ρ s ∈ openCube →
      κ (ψ' (H.diagram.strand ρ s)) = χ.ribbon ρ)
    {c : Fin H.diagram.graph.coupons} {r : Fin G.diagram.graph.ribbons}
    (hsame : IsSameCoupon (ψ' ∘ unitSquare.domRestrict (H.diagram.plaque c))
      (β r ∘ slab ∘ unitSquare.domRestrict RibbonDiagramB.square))
    (g : a (r, !G.diagram.graph.dir r) ⟶ a (r, G.diagram.graph.dir r)) :
    H.diagram.graph.baseColour χ.ribbon c false = a (r, !G.diagram.graph.dir r) ∧
      H.diagram.graph.baseColour χ.ribbon c true = a (r, G.diagram.graph.dir r) := by
  obtain ⟨F, hF⟩ := (RibbonDiagramB.coupon
    (FreeMonoidalCategory.of (a (r, !G.diagram.graph.dir r), true))
    (FreeMonoidalCategory.of (a (r, G.diagram.graph.dir r), true)) g).isDrawn
  rw [figure_coupon_of] at hF
  obtain ⟨c₀, hc₀⟩ : (unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk g) ∈ F.figure.2 :=
    hF ▸ rfl
  obtain ⟨hsq, hg⟩ := Prod.mk.inj hc₀
  obtain ⟨U₀, hU₀, hchart⟩ :=
    FurtherTheory.Orbifold.exists_isSpaceChart_slab (hβ.isOrientedCube r)
  have key : ∀ top, F.graph.baseColour F.colouring.ribbon c₀ top =
      H.diagram.graph.baseColour χ.ribbon c top := by
    have hcube : (openCube : Set (ℝ × ℝ × ℝ)) ⊆ column := fun p hp =>
      ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩,
        by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hopen : IsOpen ((β r ∘ slab) '' openCube) :=
      (LatticeConjectures.Skein.IsSpaceChart.inverse (ψ := β r ∘ slab) (N := openCube)
        ⟨isOpen_openCube, hchart.contMDiffOn.mono (hcube.trans hU₀),
          hchart.injOn.mono (hcube.trans hU₀),
          fun p hp => hchart.preservesAt p (hU₀ (hcube hp))⟩).1
    have hsupp : F.support ⊆ U₀ := by
      refine Subset.trans (fun y hy => ?_) hU₀
      rcases mem_openCube_or_face F hy with h | ⟨top, b, hb, rfl⟩
      · exact hcube h
      · have h := Boundary.mem_openSquare _ b hb
        have h' := level_mem_Icc top
        exact ⟨⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩,
          by linarith [h'.1], by linarith [h'.2]⟩
    refine fun top => baseColour_eq_of_points (I := 𝓡∂ (2 + 1)) (ψ := ψ') (ψ' := β r ∘ slab)
      (S := dataWith H χ) (S' := F.shape) (c' := c₀) (hasLegs_dataWith H χ) (hasLegs_shape F)
      (by rw [show unitSquare.domRestrict (F.shape.plaque c₀) = _ from hsq]; exact hsame)
      hψ'.injOn (hchart.injOn.mono hsupp) hψ'.continuousOn
      (hchart.contMDiffOn.continuousOn.mono hsupp) (fun q hq => (hψ'.mdifferentiableAt
        (H.diagram.plaque_mem_support c hq) (H.diagram.plaque_mem_openCube c q hq)).1)
      (fun q hq => ?_)
      (U := (𝓡∂ (2 + 1)).interior W.carrier ∩ (β r ∘ slab) '' openCube)
      (((𝓡∂ (2 + 1)).isOpen_interior (n := ∞) (by simp)).inter hopen) (fun q hq => ?_)
      (fun z hz => ?_) top
    · exact ⟨hchart.mdifferentiableAt (hsupp (F.plaque_mem_support c₀ hq)),
        (hchart.bijective_mfderiv (hsupp (F.plaque_mem_support c₀ hq))).injective⟩
    · refine ⟨hψ'.mem_interior (H.diagram.plaque_mem_support c hq)
        (H.diagram.plaque_mem_openCube c q hq), ?_⟩
      obtain ⟨q', e⟩ := hsame.range_eq.superset ⟨⟨q, hq⟩, rfl⟩
      refine ⟨_, ?_, e⟩
      rw [← hsq]
      exact F.plaque_mem_openCube c₀ q' q'.2
    · rw [mem_image_iff_mem_paint (κ := κ) hψ' χ hz.1 fun ρ s hs e => e ▸ hχ ρ s hs
          (hψ'.mem_openCube (H.diagram.strand_mem_support ρ hs) (e.symm ▸ hz.1)),
        LatticeConjectures.Skein.shapeFigure_shape, hF, ← Figure.image_map
          (fun p => ((hβ.isOrientedCube r).1 p).mdifferentiableAt (by simp))
          (contDiff_slab.differentiable (by simp)), hH]
      have hmap : ∀ B, (Figure.map slab
          (axisPoints (a (r, !G.diagram.graph.dir r), true) (Icc 0 (1 / 3)) ∪
            axisPoints (a (r, G.diagram.graph.dir r), true) (Icc (2 / 3) 1), B)).1 =
          axisPoints (a (r, !G.diagram.graph.dir r), true)
            ((fun t => 1 / 2 + t / 4) '' Icc 0 (1 / 3)) ∪
          axisPoints (a (r, G.diagram.graph.dir r), true)
            ((fun t => 1 / 2 + t / 4) '' Icc (2 / 3) 1) := fun B =>
        (image_union _ _ _).trans (congrArg₂ (· ∪ ·)
          (congrArg Prod.fst (map_slab_axisPoints _)) (congrArg Prod.fst (map_slab_axisPoints _)))
      change _ ↔ z ∈ pushPoint (β r) '' _
      rw [hmap]
      have hax : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
        fun t ht => mem_Icc_space_iff.2 ⟨by norm_num, by norm_num, ht⟩
      have hhalf : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, 0 < outward b * (t - 5 / 8) →
          κ (β r (1 / 2, 1 / 2, t)) = a (r, G.diagram.graph.dir r == b) := fun b t ht h =>
        hκ _ _ (axis_mem_half hψ hG (hβ.isOrientedCube r) (hβ.part_eq r) (hβ.exists_mem r)
          (by norm_num) (hm r).1 (hm r).2.2 ht h)
      have hlow : ∀ t ∈ Icc (0 : ℝ) 1, t < 5 / 8 →
          κ (β r (1 / 2, 1 / 2, t)) = a (r, !G.diagram.graph.dir r) := fun t ht h =>
        (hhalf false t ht (by simp [outward, h])).trans
          (by cases G.diagram.graph.dir r <;> rfl)
      have hhigh : ∀ t ∈ Icc (0 : ℝ) 1, 5 / 8 < t →
          κ (β r (1 / 2, 1 / 2, t)) = a (r, G.diagram.graph.dir r) := fun t ht h =>
        (hhalf true t ht (by simp [outward, h])).trans (by cases G.diagram.graph.dir r <;> rfl)
      constructor
      · rintro ⟨y, ⟨hy, hgap⟩, rfl⟩
        obtain ⟨q, hq, e⟩ := hz.2
        have hqc := FurtherTheory.Orbifold.slab_mem_Icc (hcube hq)
        obtain ⟨_, ⟨t, ht, x, hx, u, hu, v, rfl⟩, rfl⟩ :=
          (mem_figure_iff_of_part_eq (hβ.part_eq r) y).1 ⟨hy, slab q, hqc, e⟩
        have e' := (hβ.isOrientedCube r).2.2 hqc (hax t ht) e
        rw [slab_apply] at e'
        simp only [Prod.mk.injEq] at e'
        obtain ⟨-, -, rfl⟩ := e'
        by_cases h : q.2.2 ≤ 1 / 3
        · refine ⟨_, Or.inl ⟨_, ⟨q.2.2, ⟨hq.2.1.le, h⟩, rfl⟩, x, hx, u, hu, v, rfl⟩, ?_⟩
          exact congrArg (fun X => (⟨_, _, _, X⟩ : Σ x : W.carrier,
            TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × V))
            (hlow _ ht (by linarith)).symm
        · have h' : 2 / 3 ≤ q.2.2 := by
            by_contra h'
            exact hgap r _ ⟨by linarith, by linarith⟩ rfl
          refine ⟨_, Or.inr ⟨_, ⟨q.2.2, ⟨h', hq.2.2.le⟩, rfl⟩, x, hx, u, hu, v, rfl⟩, ?_⟩
          exact congrArg (fun X => (⟨_, _, _, X⟩ : Σ x : W.carrier,
            TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × V))
            (hhigh _ ht (by linarith)).symm
      · have hin : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo (7 / 12 : ℝ) (2 / 3) → ∀ x > (0 : ℝ), ∀ u > (0 : ℝ),
            ∀ v, pushPoint (β r) ((1 / 2, 1 / 2, t), (0, 0, x * outward true), (u, 0, v),
              G.diagram.colouring.ribbon r) ∈ (withCoupons G β f).1 := by
          intro t ht hgap x hx u hu v
          refine ⟨((mem_figure_iff_of_part_eq (hβ.part_eq r) _).2
            ⟨_, ⟨t, ht, x, hx, u, hu, v, rfl⟩, rfl⟩).1, fun r' t' ht' e => ?_⟩
          have ht₁ : t' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
          have hr : r = r' := by
            by_contra hr
            exact Set.disjoint_left.1 (hβ.disjoint hr) ⟨_, hax t ht, rfl⟩ ⟨_, hax t' ht₁, e.symm⟩
          subst hr
          have e' := (hβ.isOrientedCube r).2.2 (hax t ht) (hax t' ht₁) e
          simp only [Prod.mk.injEq, true_and] at e'
          exact hgap (e' ▸ ht')
        rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, x, hx, u, hu, v, rfl⟩ |
          ⟨_, ⟨s, hs, rfl⟩, x, hx, u, hu, v, rfl⟩, rfl⟩
        · have ht : 1 / 2 + s / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          refine ⟨_, hin _ ht (fun h => by linarith [hs.2, h.1]) x hx u hu v, ?_⟩
          exact congrArg (fun X => (⟨_, _, _, X⟩ : Σ x : W.carrier,
            TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × V))
            (hlow _ ht (by linarith [hs.2]))
        · have ht : 1 / 2 + s / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          refine ⟨_, hin _ ht (fun h => by linarith [hs.1, h.2]) x hx u hu v, ?_⟩
          exact congrArg (fun X => (⟨_, _, _, X⟩ : Σ x : W.carrier,
            TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × V))
            (hhigh _ ht (by linarith [hs.1]))
  exact ⟨(key false).symm.trans (congrArg (fun g : Arrow V => g.left) hg),
    (key true).symm.trans (congrArg (fun g : Arrow V => g.right) hg)⟩

end FurtherNotions.DualGraph

end
