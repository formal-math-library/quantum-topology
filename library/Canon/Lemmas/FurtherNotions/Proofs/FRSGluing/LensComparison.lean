/-
The two gluings of a filling are diffeomorphic.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.EndProduct
import Canon.Lemmas.DGGPR.LawsHold.FigureSeam
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.LensMap
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.LensRibbons

/-!
# The two gluings of a filling are diffeomorphic

A filling of a surface that is cut twice is glued in two ways: with the balls and the two cobordisms
back to the old surface, and with a gluing cobordism of the caps.  The results are diffeomorphic.

The homeomorphism of the two gluings is a local diffeomorphism at the points of the graph inside,
and near the marked points of the end it is the product with the collars.  The figures are compared
off the points where the arcs of the balls meet the ribbons of the filling.  A homeomorphism of
fillings with these properties is made smooth away from the graph; on the components without end,
which do not meet the collar of the filling, it is already a diffeomorphism.

## Main results

* `FurtherNotions.FRSGluing.exists_rest_mem_connectedComponent`: every component of a surface that is
  cut along circles contains points of the old surface.
* `FurtherNotions.FRSGluing.exists_isBordismEquiv_rel`: homeomorphisms of fillings are made smooth.
* `FurtherNotions.FRSGluing.isLocalDiffeomorphAt_apply`, `FurtherNotions.FRSGluing.exists_apply_outCollar`:
  the homeomorphism at the graph and at the end.
* `FurtherNotions.FRSGluing.figure_snd_apply`, `FurtherNotions.FRSGluing.figure_fst_apply`: the figures.
* `FurtherNotions.FRSGluing.exists_isBordismEquiv`: the diffeomorphism.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Manifold Set Filter Function
open Topology
open DefectTQFT DefectTQFT.FRS DefectTQFT.RoundSphere FurtherTheory.FRSGluing
open DefectTQFT.RoundSheets (spacePoint sqLength_spacePoint)
open scoped ContDiff

noncomputable section

universe v u

namespace FurtherNotions.FRSGluing

/-- The closed hemispheres are connected. -/
theorem isPreconnected_hemisphere (b : Bool) :
    IsPreconnected {u : S2 | 0 ≤ side b * height u} := by
  have h : {u : S2 | 0 ≤ side b * height u} = lensPoint b '' roundBall := by
    ext u
    constructor
    · intro hu
      exact ⟨_, (sqLength_spacePoint u).le, lensPoint_eq hu _⟩
    · rintro ⟨q, hq, rfl⟩
      exact height_lensPoint_nonneg hq
  have hball : roundBall = toE3 ⁻¹' Metric.closedBall 0 1 := by
    ext q
    rw [mem_preimage, mem_closedBall_zero_iff, norm_toE3, Real.sqrt_le_one]
    rfl
  rw [h]
  refine IsPreconnected.image ?_ _
    (continuousOn_iff_continuous_domRestrict.2 (continuous_lensPoint b))
  rw [hball]
  exact ((convex_closedBall _ _).linear_preimage toE3.toLinearMap).isPreconnected

/-- **Every component of a cut surface meets what is left of the old surface.** -/
theorem exists_rest_mem_connectedComponent {M N : ClosedOrientedManifold 2} {ι : Type}
    {f : ι → S2 → M.carrier} {ε : ℝ} (K : CutPieces f ε N) (y : N.carrier) :
    ∃ x ∉ equators f, K.rest x ∈ connectedComponent y := by
  have : LocallyConnectedSpace N.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) N.carrier
  rcases K.rest_or_cap y with ⟨x, hx, rfl⟩ | ⟨i, b, u, hu, rfl⟩
  · exact ⟨x, hx, mem_connectedComponent⟩
  · have hcap : ∀ {v}, v ∈ polarCap ε b → ContinuousAt (K.cap i b) v := fun hv =>
      (K.isLocalDiffeomorphAt_cap hv).contMDiffAt.continuousAt
    -- a point of the rim
    set v : S2 := ofSpace (1, 0, 0) with hv
    have hv0 : height v = 0 :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (spacePoint_ofSpace_of_sqLength (by simp [sqLength]))
    have hvp : v ∈ polarCap ε b := mem_polarCap_of_nonneg K.width.1 (by simp [hv0])
    have h1 : K.cap i b v ∈ connectedComponent (K.cap i b u) :=
      ((isPreconnected_hemisphere b).image _ fun w hw =>
        (hcap (mem_polarCap_of_nonneg K.width.1 hw)).continuousWithinAt).subset_connectedComponent
          (mem_image_of_mem _ hu) (mem_image_of_mem _ (by simp [hv0]))
    obtain ⟨w, hw, hneg⟩ := exists_tendsto_of_height_eq_zero hv0 b
    obtain ⟨n, hn, hn'⟩ :=
      ((hw.eventually ((CutPieces.isOpen_polarCap ε b).eventually_mem hvp)).and
        (((hcap hvp).tendsto.comp hw).eventually
          (isOpen_connectedComponent.eventually_mem h1))).exists
    refine ⟨f i (w n), K.collar_notMem (abs_height_lt K.width.1 hn (hneg n).le)
      fun h0 => (hneg n).ne (by rw [h0, mul_zero]), ?_⟩
    rw [← K.cap_eq_rest hn (hneg n)]
    exact hn'

/-- **A homeomorphism of fillings is made smooth** away from a closed set `L`. -/
theorem exists_isBordismEquiv_rel {S S' : ClosedOrientedManifold 2} [IsEmpty S.carrier]
    {V V' : BordismB S S'} (e : V.carrier ≃ₜ V'.carrier)
    (hout : ∀ y, e (V.outEnd y) = V'.outEnd y) {L : Set V.carrier} (hL : IsClosed L)
    (hreg : ∀ x ∈ L, x ∉ (𝓡∂ (2 + 1)).boundary V.carrier →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e x)
    {O : Set S'.carrier} {r : ℝ} (hO : IsOpen O) (hr : 0 < r) (hLO : ∀ y, V.outEnd y ∈ L → y ∈ O)
    (hprod : ∀ y ∈ O, ∀ s, 0 ≤ s → s < r →
      e (V.outCollar (halfLineMk s, y)) = V'.outCollar (halfLineMk s, y))
    (hor : ∀ x, (∃ y, V.outEnd y ∈ connectedComponent x) ∨ ∃ w ∈ connectedComponent x,
      w ∈ L ∧ V.orientation.PreservesAt V'.orientation e w) :
    ∃ d : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier,
      CGP.IsBordismEquiv V V' d ∧ ∀ x ∈ L, d =ᶠ[𝓝 x] e := by
  have hc : IsOpenEmbedding V.outCollar := V.isLocalDiffeomorph_outCollar.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective V.injective_outCollar
  have hc' : IsOpenEmbedding V'.outCollar := V'.isLocalDiffeomorph_outCollar.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective V'.injective_outCollar
  have hbd : ∀ {W : BordismB S S'}, ∀ x ∈ (𝓡∂ (2 + 1)).boundary W.carrier, ∃ y, W.outEnd y = x := by
    intro W x hx
    rw [W.boundary_eq] at hx
    rcases hx with ⟨⟨-, y⟩, -⟩ | ⟨⟨t, y⟩, ht, rfl⟩
    · exact isEmptyElim y
    · obtain rfl : t = halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
      exact ⟨y, rfl⟩
  -- the part of the closed set away from the end
  set N : Set V.carrier := V.outCollar '' {p | halfLineCoord p.1 < r ∧ p.2 ∈ O} with hN
  have hNo : IsOpen N := hc.isOpenMap _ ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
    continuous_const).inter (hO.preimage continuous_snd))
  have hNe : ∀ x ∈ N, ∀ f : V.carrier → V'.carrier, (∀ y ∈ O, ∀ s, 0 ≤ s → s < r →
      f (V.outCollar (halfLineMk s, y)) = V'.outCollar (halfLineMk s, y)) → f x = e x := by
    rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ f hf
    rw [← halfLineMk_coord t, hf y hy _ (halfLineCoord_nonneg t) ht,
      hprod y hy _ (halfLineCoord_nonneg t) ht]
  have hK : ∀ x ∈ L \ N, x ∉ (𝓡∂ (2 + 1)).boundary V.carrier := by
    rintro x ⟨hx, hxN⟩ hb
    obtain ⟨y, rfl⟩ := hbd x hb
    exact hxN ⟨(halfLineMk 0, y), ⟨by
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact hr, hLO y hx⟩, rfl⟩
  have hKc : IsCompact (L \ N) := (hL.sdiff hNo).isCompact
  have hK' : ∀ x ∈ e '' (L \ N), x ∉ (𝓡∂ (2 + 1)).boundary V'.carrier := by
    rintro _ ⟨x, hx, rfl⟩ hb
    obtain ⟨y, hy⟩ := hbd _ hb
    exact hK x hx (e.injective (hy.symm.trans (hout y).symm) ▸ BordismB.outEnd_mem_boundary V y)
  obtain ⟨ε₁, hε₁, h₁⟩ := BordismB.exists_collar_avoid V hc.continuous
    (BordismB.outEnd_mem_boundary V) hKc.isClosed hK
  obtain ⟨ε₂, hε₂, h₂⟩ := BordismB.exists_collar_avoid V' hc'.continuous
    (BordismB.outEnd_mem_boundary V') (hKc.image e.continuous).isClosed hK'
  obtain ⟨R, hR0, hR⟩ := exists_between (lt_min hr (lt_min hε₁ hε₂))
  simp only [lt_min_iff] at hR
  -- the change near the end
  obtain ⟨f, δ, hδ, hnear, hfar, htrack⟩ := exists_collar_track hc hc' e (q := fun _ y => y)
    continuous_snd (fun _ => bijective_id) (fun _ _ _ => rfl) (fun _ _ => rfl) hout hR0
  have hev : ∀ x ∈ L, f =ᶠ[𝓝 x] e := by
    intro x hx
    by_cases hxN : x ∈ N
    · filter_upwards [hNo.mem_nhds hxN] with z hz
      exact hNe z hz f fun y hy => htrack y r hR.1.le (hprod y hy)
    · refine hfar x ?_ ?_
      · rintro ⟨p, hp, rfl⟩
        exact h₁ p (lt_of_le_of_lt hp hR.2.1) ⟨hx, hxN⟩
      · rintro ⟨p, hp, hpx⟩
        exact h₂ p (lt_of_le_of_lt hp hR.2.2) ⟨x, ⟨hx, hxN⟩, hpx.symm⟩
  have hcol : ∀ y, (∀ᶠ w in 𝓝 (halfLineMk 0, y), f (V.outCollar w) = V'.outCollar w) ∧
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f (V.outEnd y) := fun y => by
    have h : ∀ᶠ w in 𝓝 (halfLineMk 0, y), f (V.outCollar w) = V'.outCollar w :=
      Eventually.mono ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
        continuous_const).mem_nhds (by
          show halfLineCoord (halfLineMk 0) < δ / 3
          rw [halfLineCoord_mk_of_nonneg le_rfl]
          linarith)) hnear
    exact ⟨h, isLocalDiffeomorphAt_of_collar V.isLocalDiffeomorph_outCollar
      V'.isLocalDiffeomorph_outCollar h⟩
  obtain ⟨d, -, -, -, hd⟩ := exists_diffeomorph_rel f
    ((ModelWithCorners.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).union hL) subset_union_left
    fun x hx => by
      by_cases hb : x ∈ (𝓡∂ (2 + 1)).boundary V.carrier
      · obtain ⟨y, rfl⟩ := hbd x hb
        exact (hcol y).2
      · have hxL := hx.resolve_left hb
        exact (hreg x hxL hb).congr_of_eventuallyEq (hev x hxL)
  refine ⟨d, ⟨preserves_of_meets_components d.isLocalDiffeomorph fun x => ?_,
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩, ?_⟩,
    fun x hx => (hd x (Or.inr hx)).trans (hev x hx)⟩
  · rcases hor x with ⟨y, hy⟩ | ⟨w, hw, hwL, hwo⟩
    · refine ⟨_, hy, Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_
        (hd _ (Or.inl (BordismB.outEnd_mem_boundary V y))).symm⟩
      exact Manifold.Orientation.preservesAt_neg_neg_iff.1
        (Manifold.Orientation.PreservesAt.of_comp_right (j := V.outCollar) (ψ := f)
        (w := (halfLineMk 0, y)) (V.reverses_outCollar _)
        ((V'.reverses_outCollar _).congr_of_eventuallyEq (EventuallyEq.symm (hcol y).1))
        ((hcol y).2.mdifferentiableAt (by simp))
        ((V.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)))
    · exact ⟨w, hw, hwo.congr_of_eventuallyEq ((hd w (Or.inr hwL)).trans (hev w hwL)).symm⟩
  · exact exists_collar_eq V.isLocalDiffeomorph_outCollar.contMDiff.continuous
      ⟨δ / 3, by linarith, fun p hp => hnear p hp⟩
      fun y => hd _ (Or.inl (BordismB.outEnd_mem_boundary V y))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U U' : ι → C}
  {T : TwiceCut E f ε U U' S H} {P : ArcPairs S} {σ : ι ≃ Fin P.num}
  {glue : S.surface.carrier → E.surface.carrier} {coupon : ∀ i, (U' i)ᘁ ⟶ U i}
  {A : DecoratedCobordism DecoratedSurface.empty S}
  {B : DecoratedCobordism DecoratedSurface.empty H}
  {Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)} {δ : ℝ}
  {X X' : DecoratedCobordism DecoratedSurface.empty E}
  {j Q : A.toBordismB.carrier → X.toBordismB.carrier} {D s d ρ : ℝ}

/-- The ribbons and coupons of a graph are inside. -/
theorem notMem_boundary_of_mem_chart {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (G : CobordismGraph (S := S) (S' := S') W) {x : W.carrier}
    (hx : x ∈ ⋃ h, G.chart h '' (G.diagram.support ∩ openCube)) :
    x ∈ G.support ∧ x ∉ (𝓡∂ (2 + 1)).boundary W.carrier := by
  refine ⟨Or.inl (Or.inl hx), fun hb => ?_⟩
  obtain ⟨h, q, hq, rfl⟩ := mem_iUnion.1 hx
  rw [W.boundary_eq] at hb
  rcases hb with ⟨⟨t, y⟩, ht, e⟩ | ⟨⟨t, y⟩, ht, e⟩ <;>
    obtain rfl : t = halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
  · exact G.chart_ne_inEnd h (G.support_subset_nhd hq) y e.symm
  · exact G.chart_ne_outEnd h (G.support_subset_nhd hq) y e.symm

/-- The ribbons of a graph are inside. -/
theorem notMem_boundary_of_mem_fst {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (G : CobordismGraph (S := S) (S' := S') W)
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ G.figure.1) : z.1 ∈ G.support ∧ z.1 ∉ (𝓡∂ (2 + 1)).boundary W.carrier :=
  notMem_boundary_of_mem_chart G (by
    rw [G.iUnion_chart_image_support_eq]
    exact Or.inl ⟨z, hz, rfl⟩)

/-- The coupons of a graph are inside. -/
theorem notMem_boundary_of_mem_snd {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (G : CobordismGraph (S := S) (S' := S') W) {w : (unitSquare → W.carrier) × Arrow C}
    (hw : w ∈ G.figure.2) (q : unitSquare) :
    w.1 q ∈ G.support ∧ w.1 q ∉ (𝓡∂ (2 + 1)).boundary W.carrier :=
  notMem_boundary_of_mem_chart G (by
    rw [G.iUnion_chart_image_support_eq]
    exact Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩))

/-- The points of the gluing where the arcs of the balls meet the ribbons of the filling. -/
def lensPoles (T : TwiceCut E f ε U U' S H) (A : DecoratedCobordism DecoratedSurface.empty S)
    {X : Type} (Q : A.toBordismB.carrier → X) (s : ℝ) : Set X :=
  range fun p : ι × Bool =>
    Q (A.toBordismB.outCollar (halfLineMk (4 * s), T.cap p.1 p.2 (ofSpace (pole p.2))))

/-- There are finitely many such points. -/
theorem finite_lensPoles : (lensPoles T A Q s).Finite := by
  have := T.pieces.finite_index
  exact finite_range _

variable (h : IsLensData T P σ glue coupon A B Ψ δ X j Q D s d ρ)
  {R : A.toBordismB.carrier ⊕ B.toBordismB.carrier → X'.toBordismB.carrier}
  (hR : IsBallAbsorption T A B X' R) {e : X'.toBordismB.carrier → X.toBordismB.carrier}
  (he : ∀ a, e (R a) = lensMap T P σ A B Q Ψ d (4 * s) a)
include h hR he

/-- The map of the two gluings at the graph of the filling. -/
theorem isLocalDiffeomorphAt_apply_inl {a : A.toBordismB.carrier} (ha : a ∈ A.graph.support)
    (hb : a ∉ (𝓡∂ (2 + 1)).boundary A.toBordismB.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e (R (Sum.inl a)) :=
  isLocalDiffeomorphAt_of_eventually_comp_eq (w := a) (hR.isLocalDiffeomorphAt_inl a hb)
    (isLocalDiffeomorphAt_lensMap_inl h ha hb) (Eventually.of_forall fun x => he (Sum.inl x))

/-- The map of the two gluings at the graphs of the balls. -/
theorem isLocalDiffeomorphAt_apply_inr {b : B.toBordismB.carrier} (hb : b ∈ B.graph.support)
    (hb' : b ∉ (𝓡∂ (2 + 1)).boundary B.toBordismB.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e (R (Sum.inr b)) :=
  isLocalDiffeomorphAt_of_eventually_comp_eq (w := b) (hR.isLocalDiffeomorphAt_inr b hb')
    (isLocalDiffeomorphAt_lensMap_inr h hb hb') (Eventually.of_forall fun x => he (Sum.inr x))

/-- **At the graph inside** the map of the two gluings is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_apply {x : X'.toBordismB.carrier} (hx : x ∈ X'.graph.support)
    (hb : x ∉ (𝓡∂ (2 + 1)).boundary X'.toBordismB.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e x := by
  rcases hx with (hx | ⟨y, -⟩) | ⟨y, -, rfl⟩
  · rw [X'.graph.iUnion_chart_image_support_eq] at hx
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · by_cases hc : ∃ i b, z.1 = R (Sum.inl (A.toBordismB.outEnd (T.cap i b (ofSpace (pole b)))))
      · obtain ⟨i, b, e1⟩ := hc
        have e2 : (R ∘ T.twoSided A B i b) (0, ofSpace (pole b)) = z.1 := by
          rw [e1]
          simp [TwiceCut.twoSided, FurtherTheory.FRSGluing.collarDepth]
          rfl
        rw [← e2]
        exact isLocalDiffeomorphAt_of_eventually_comp_eq (hR.across i b)
          (isLocalDiffeomorphAt_lensMap_twoSided h i b) (Eventually.of_forall fun x => he _)
      · rcases hR.figure_fst.subset ⟨hz, fun i b e1 => hc ⟨i, b, e1⟩⟩ with
          ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
        · obtain ⟨h1, h2⟩ := notMem_boundary_of_mem_fst _ hw
          exact isLocalDiffeomorphAt_apply_inl h hR he h1 h2
        · obtain ⟨h1, h2⟩ := notMem_boundary_of_mem_fst _ hw
          exact isLocalDiffeomorphAt_apply_inr h hR he h1 h2
    · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
      rcases hR.figure_snd.subset hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
      · obtain ⟨h1, h2⟩ := notMem_boundary_of_mem_snd _ hw' q
        exact isLocalDiffeomorphAt_apply_inl h hR he h1 h2
      · obtain ⟨h1, h2⟩ := notMem_boundary_of_mem_snd _ hw' q
        exact isLocalDiffeomorphAt_apply_inr h hR he h1 h2
  · exact isEmptyElim y
  · exact absurd (BordismB.outEnd_mem_boundary _ y) hb

omit hR he in
/-- Near the old marked points the absorption follows the collar over what is left of the old
surface. -/
theorem exists_absorption_rest {p : MarkedPoint C E.surface} (hp : p ∈ E.marks) :
    ∃ r > (0 : ℝ), ∀ᶠ z in 𝓝 p.pt, ∀ t, 0 ≤ t → t < r →
      Q (A.toBordismB.outCollar (halfLineMk t, T.rest z)) =
        X.toBordismB.outCollar (halfLineMk t, z) := by
  obtain ⟨r, hr, hev⟩ := h.absorption.product_near_marks p hp
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev, T.pieces.isClosed_equators.isOpen_compl.eventually_mem
    (T.first.marks_notMem p hp)] with z ⟨y, hy, _, hyz⟩ hz
  have h1 : Q (A.toBordismB.outEnd y) = Q (A.toBordismB.outEnd (T.rest z)) :=
    (hyz 0 le_rfl hr).trans ((lensMap_outEnd h hz).symm.trans (lensMap_rest hz le_rfl))
  rcases (h.absorption.eq_iff _ _).1 h1 with h2 | ⟨y₁, y₂, h2, -, h3⟩
  · obtain rfl : y = T.rest z := (Prod.ext_iff.1 (A.toBordismB.injective_outCollar h2)).2
    exact hyz
  · obtain rfl : y = y₁ := (Prod.ext_iff.1 (A.toBordismB.injective_outCollar h2)).2
    exact absurd h3.mem_closedCaps hy

/-- **Near the old marked points** the map of the two gluings is the product with the collars. -/
theorem exists_apply_outCollar {p : MarkedPoint C E.surface} (hp : p ∈ E.marks) :
    ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∀ t, 0 ≤ t → t < r →
      e (X'.toBordismB.outCollar (halfLineMk t, y)) =
        X.toBordismB.outCollar (halfLineMk t, y) := by
  obtain ⟨r, hr, hev⟩ := exists_absorption_rest h hp
  have h1 := hR.outCollar p hp
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨a, ha, b, hb, hab⟩ := h1
  obtain ⟨r', hr', ha'⟩ :=
    Metric.eventually_nhds_iff.1 ((continuous_halfLineMk.tendsto 0).eventually ha)
  refine ⟨min r r', lt_min hr hr', ?_⟩
  filter_upwards [hev, hb, T.pieces.isClosed_equators.isOpen_compl.eventually_mem
    (T.first.marks_notMem p hp)] with y hy hby hye t ht htr
  rw [← hab (ha' (by simpa [abs_of_nonneg ht] using htr.trans_le (min_le_right _ _))) hby, he,
    lensMap_rest hye ht, hy t ht (htr.trans_le (min_le_left _ _))]

/-- The figure of the filling, in both gluings. -/
theorem map_figure_inl : (A.graph.figure.map (R ∘ Sum.inl)).map e =
    A.graph.figure.map (lensMap T P σ A B Q Ψ d (4 * s) ∘ Sum.inl) := by
  rw [BordismFigure.map_map_of_mem _ _ _
    (fun z hz => (hR.isLocalDiffeomorphAt_inl _
      (notMem_boundary_of_mem_fst _ hz).2).mdifferentiableAt (by simp))
    fun z hz => (isLocalDiffeomorphAt_apply_inl h hR he (notMem_boundary_of_mem_fst _ hz).1
      (notMem_boundary_of_mem_fst _ hz).2).mdifferentiableAt (by simp)]
  exact congrArg (BordismFigure.map · _) (funext fun a => he _)

/-- The figure of the balls, in both gluings. -/
theorem map_figure_inr : (B.graph.figure.map (R ∘ Sum.inr)).map e =
    B.graph.figure.map (lensMap T P σ A B Q Ψ d (4 * s) ∘ Sum.inr) := by
  rw [BordismFigure.map_map_of_mem _ _ _
    (fun z hz => (hR.isLocalDiffeomorphAt_inr _
      (notMem_boundary_of_mem_fst _ hz).2).mdifferentiableAt (by simp))
    fun z hz => (isLocalDiffeomorphAt_apply_inr h hR he (notMem_boundary_of_mem_fst _ hz).1
      (notMem_boundary_of_mem_fst _ hz).2).mdifferentiableAt (by simp)]
  exact congrArg (BordismFigure.map · _) (funext fun a => he _)

/-- **The coupons agree.** -/
theorem figure_snd_apply : (X'.graph.figure.map e).2 = X.graph.figure.2 := by
  rw [h.absorption.figure_snd, ← figure_snd_lensMap_inl h, ← figure_snd_lensMap_inr h,
    ← map_figure_inl h hR he, ← map_figure_inr h hR he]
  exact (congrArg _ hR.figure_snd).trans (image_union _ _ _)

/-- **The ribbons agree** but for finitely many points. -/
theorem figure_fst_apply : {z ∈ (X'.graph.figure.map e).1 | z.1 ∉ lensPoles T A Q s} =
    {z ∈ X.graph.figure.1 | z.1 ∉ lensPoles T A Q s} := by
  have hs := h.depth_pos
  have hinl := map_figure_inl h hR he
  have hinr := map_figure_inr h hR he
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨w, hw, rfl⟩, hwF⟩
    refine ⟨?_, hwF⟩
    have hpole : ∀ i b,
        w.1 ≠ R (Sum.inl (A.toBordismB.outEnd (T.cap i b (ofSpace (pole b))))) := by
      refine fun i b e1 => hwF ⟨(i, b), ?_⟩
      have hp : 0 ≤ side b * height (ofSpace (pole b)) := by
        rw [side_mul_height_pole]
        exact zero_le_one
      show _ = e w.1
      rw [e1, he, lensMap_inl_outEnd hp, abs_height_eq hp, side_mul_height_pole, mul_one]
    rcases hR.figure_fst.le ⟨hw, hpole⟩ with hw' | hw'
    · obtain ⟨a, ⟨ha, hcut⟩, ea⟩ := ((congrArg Prod.fst hinl).trans
        (figure_fst_lensMap_inl h)).le ⟨w, hw', rfl⟩
      rw [h.absorption.figure_fst]
      exact ⟨a, ⟨ha, fun ⟨p, hp, ep⟩ => hcut ⟨p, ⟨by linarith [hp.1], hp.2⟩, ep⟩⟩, ea⟩
    · obtain ⟨a, ⟨ha, p, hp, ep⟩, ea⟩ := ((congrArg Prod.fst hinr).trans
        (figure_fst_lensMap_inr h)).le ⟨w, hw', rfl⟩
      rw [h.absorption.figure_fst]
      refine ⟨a, ⟨ha, fun ⟨p', hp', ep'⟩ => ?_⟩, ea⟩
      obtain rfl := A.toBordismB.injective_outCollar (ep'.trans ep.symm)
      exact hp'.1.not_ge hp.1.1
  · rintro z ⟨hz, hzF⟩
    rw [h.absorption.figure_fst] at hz
    obtain ⟨a, ⟨ha, hcut⟩, rfl⟩ := hz
    refine ⟨?_, hzF⟩
    by_cases hc : a.1 ∈ A.toBordismB.outCollar '' {p | halfLineCoord p.1 ≤ 4 * s ∧ p.2 ∈ P.centres}
    · obtain ⟨p, hp, ep⟩ := hc
      have hne : halfLineCoord p.1 ≠ 4 * s := fun heq => by
        obtain ⟨i, b, eb⟩ := (mem_centres_iff h).1 hp.2
        refine hzF ⟨(i, b), ?_⟩
        show Q _ = Q a.1
        rw [← ep, ← eb, ← heq, halfLineMk_coord]
      obtain ⟨w, hw, ew⟩ := ((congrArg Prod.fst hinr).trans (figure_fst_lensMap_inr h)).ge
        ⟨a, ⟨ha, p, ⟨⟨not_lt.1 fun hlt => hcut ⟨p, ⟨hlt, hp.2⟩, ep⟩, hp.1.lt_of_ne hne⟩, hp.2⟩,
          ep⟩, rfl⟩
      exact ⟨w, (hR.figure_fst.ge (Or.inr hw)).1, ew⟩
    · obtain ⟨w, hw, ew⟩ := ((congrArg Prod.fst hinl).trans (figure_fst_lensMap_inl h)).ge
        ⟨a, ⟨ha, hc⟩, rfl⟩
      exact ⟨w, (hR.figure_fst.ge (Or.inl hw)).1, ew⟩

omit hR he in
/-- The points where the arcs meet the ribbons are points of the gluing. -/
theorem lensPoles_subset : lensPoles T A Q s ⊆ X.graph.support := by
  have hs := h.depth_pos
  rintro _ ⟨⟨i, b⟩, rfl⟩
  rw [h.absorption.support]
  exact Or.inl (mem_image_of_mem _ ((outCollar_mem_support_iff h (by linarith)
    (four_mul_lt h)).2 (pole_mem_marks i b)))

/-- They are limits of points of the ribbons of the other gluing. -/
theorem lensPoles_subset_closure :
    lensPoles T A Q s ⊆ closure (Sigma.fst '' (X'.graph.figure.map e).1) := by
  have hs := h.depth_pos
  have hρ := four_mul_lt h
  rintro _ ⟨⟨i, b⟩, rfl⟩
  obtain ⟨m, hm, hmp, -⟩ := exists_pole_mark h i b
  have hc : Continuous fun t : ℝ => Q (A.toBordismB.outCollar (halfLineMk t, m.pt)) :=
    h.absorption.continuous.comp
      (A.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
        (continuous_halfLineMk.prodMk continuous_const))
  simp only [← hmp]
  refine mem_closure_of_tendsto (b := 𝓝[>] (4 * s))
    ((hc.tendsto _).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with t ht
  have hv : -t ∈ Ioo (-ρ) 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨w, hw⟩ : (coreFigure (fillingLine A) m (-t)).Nonempty :=
    ⟨_, 1, one_pos, 1, one_pos, 0, rfl⟩
  have hw1 : w.1 = A.toBordismB.outCollar (halfLineMk t, m.pt) := by
    rw [fst_of_mem_coreFigure hw, fillingLine_apply, neg_neg]
  obtain ⟨z, hz, ez⟩ := ((congrArg Prod.fst (map_figure_inl h hR he)).trans
    (figure_fst_lensMap_inl h)).ge ⟨w, ⟨coreFigure_subset h hm hv hw, fun ⟨p, hp, ep⟩ => by
      obtain rfl := A.toBordismB.injective_outCollar (ep.trans hw1)
      exact hp.1.not_gt (by rw [halfLineCoord_mk_of_nonneg (by linarith [ht.1])]; exact ht.1)⟩, rfl⟩
  exact ⟨_, ⟨z, (hR.figure_fst.ge (Or.inl hz)).1, ez⟩, congrArg Q hw1⟩

omit hR he in
/-- A component of the gluing that does not meet the end lies off the collar of the filling. -/
theorem exists_absorption_eq_of_disjoint {x : X.toBordismB.carrier}
    (hx : ∀ y, X.toBordismB.outEnd y ∉ connectedComponent x) :
    ∃ a ∉ range A.toBordismB.outCollar, Q a = x := by
  obtain ⟨a, rfl⟩ := h.absorption.surjective x
  refine ⟨a, ?_, rfl⟩
  rintro ⟨⟨t, y⟩, rfl⟩
  obtain ⟨z, hz, hzy⟩ := exists_rest_mem_connectedComponent T.pieces y
  have hc : Continuous fun p : ℝ × S.surface.carrier =>
      Q (A.toBordismB.outCollar (halfLineMk p.1, p.2)) :=
    h.absorption.continuous.comp
      (A.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
        ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd))
  refine hx z ?_
  rw [show X.toBordismB.outEnd z = Q (A.toBordismB.outCollar (halfLineMk 0, T.rest z)) from
    (lensMap_outEnd h hz).symm.trans (lensMap_rest hz le_rfl), ← halfLineMk_coord t]
  have h1 : ((0 : ℝ), T.pieces.rest z) ∈
      connectedComponent ((halfLineCoord t, y) : ℝ × S.surface.carrier) := by
    rw [connectedComponent_prod]
    exact ⟨isPreconnected_univ.subset_connectedComponent (mem_univ _) (mem_univ _), hzy⟩
  exact hc.mapsTo_connectedComponent _ h1

omit he in
/-- **The two gluings of a filling are diffeomorphic**, up to their weights. -/
theorem exists_isBordismEquiv
    (hRo : ∀ a ∉ (𝓡∂ (2 + 1)).boundary A.toBordismB.carrier,
      A.toBordismB.orientation.PreservesAt X'.toBordismB.orientation (R ∘ Sum.inl) a)
    {N : BordismB S.surface E.surface} {k : N.carrier → X.toBordismB.carrier}
    (hj : A.toBordismB.IsGluing N X.toBordismB j k) :
    ∃ φ : X'.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier,
      CGP.IsBordismEquiv X'.toBordismB X.toBordismB φ ∧
        X'.graph.figure.map φ = X.graph.figure := by
  obtain ⟨e, he, heo⟩ := exists_homeomorph_lensMap h hR
  have : LocallyConnectedSpace X'.toBordismB.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) _
  -- the components without end
  set W : Set X'.toBordismB.carrier := {x | ∀ y, X'.toBordismB.outEnd y ∉ connectedComponent x}
    with hW
  have hWc : IsClosed W := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
    obtain ⟨y, hy⟩ : ∃ y, X'.toBordismB.outEnd y ∈ connectedComponent x := by simpa [hW] using hx
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))]
      with z hz hzW
    exact hzW y (connectedComponent_eq hz ▸ hy)
  have hWe : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e x ∧
      X'.toBordismB.orientation.PreservesAt X.toBordismB.orientation e x := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := exists_absorption_eq_of_disjoint h (x := e x) fun y hy => hx y (by
      have h1 := e.symm.continuous.mapsTo_connectedComponent _ hy
      rwa [← heo, e.symm_apply_apply, e.symm_apply_apply] at h1)
    have hae : lensMap T P σ A B Q Ψ d (4 * s) ∘ Sum.inl =ᶠ[𝓝 a] j :=
      (lensMap_eventuallyEq h fun ⟨p, _, hp⟩ => ha ⟨p, hp⟩).trans
        (h.absorption.eventuallyEq a fun ⟨p, _, hp⟩ => ha ⟨p, hp⟩)
    obtain rfl : R (Sum.inl a) = x := e.injective ((he _).trans
      ((lensMap_eventuallyEq h fun ⟨p, _, hp⟩ => ha ⟨p, hp⟩).eq_of_nhds.trans hax))
    have hab : a ∉ (𝓡∂ (2 + 1)).boundary A.toBordismB.carrier := fun hb => by
      rw [A.toBordismB.boundary_eq] at hb
      rcases hb with ⟨⟨-, y⟩, -⟩ | ⟨p, -, hp⟩
      · exact isEmptyElim y
      · exact ha ⟨p, hp⟩
    have haj : a ∉ A.toBordismB.outCollar '' {p | p.1.1 0 = 0} := fun ⟨p, _, hp⟩ => ha ⟨p, hp⟩
    have hRe : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e (R (Sum.inl a)) :=
      isLocalDiffeomorphAt_of_eventually_comp_eq (w := a) (hR.isLocalDiffeomorphAt_inl a hab)
        ((hj.isLocalDiffeomorphAt_left a haj).congr_of_eventuallyEq hae)
        (Eventually.of_forall fun x => he (Sum.inl x))
    exact ⟨hRe, Manifold.Orientation.PreservesAt.of_comp_right (j := R ∘ Sum.inl) (ψ := e) (w := a)
      (hRo a hab) ((hj.preservesAt_left a haj).congr_of_eventuallyEq
        ((EventuallyEq.of_eq (funext fun x => he (Sum.inl x))).trans hae).symm)
      (hRe.mdifferentiableAt (by simp))
      ((hR.isLocalDiffeomorphAt_inl a hab).mdifferentiableAt (by simp))⟩
  obtain ⟨r, O, hr, hO, hmO, hprod⟩ := exists_common_depth (F := E) fun p hp =>
    exists_apply_outCollar h hR he hp
  obtain ⟨φ, hφ, hφe⟩ := exists_isBordismEquiv_rel e heo (X'.graph.isClosed_support.union hWc)
    (fun x hx hb => hx.elim (fun hx => isLocalDiffeomorphAt_apply h hR he hx hb)
      fun hx => (hWe x hx).1) hO hr (fun y hy => hmO (hy.elim
        (X'.graph.outEnd_mem_support_iff y).1 fun hy => absurd mem_connectedComponent (hy y))) hprod
    fun x => by
      by_cases hx : x ∈ W
      · exact Or.inr ⟨x, mem_connectedComponent, Or.inr hx, (hWe x hx).2⟩
      · exact Or.inl (by simpa [hW] using hx)
  refine ⟨φ, hφ, ?_⟩
  have h2 : (X'.graph.map φ hφ).figure = X'.graph.figure.map e :=
    (X'.graph.figure_map φ hφ).trans (figure_map_congr
      (fun z hz => hφe _ (Or.inl (notMem_boundary_of_mem_fst _ hz).1))
      fun w hw q => (hφe _ (Or.inl (notMem_boundary_of_mem_snd _ hw q).1)).eq_of_nhds)
  have h3 := figure_fst_apply h hR he
  rw [← h2] at h3
  rw [← X'.graph.figure_map φ hφ]
  refine Prod.ext (Subset.antisymm ?_ ?_)
    ((congrArg Prod.snd h2).trans (figure_snd_apply h hR he))
  · exact CobordismGraph.figure_fst_subset _ _ finite_lensPoles
      (inter_subset_right.trans (lensPoles_subset h)) (h3.le.trans fun _ hz => hz.1)
  · refine CobordismGraph.figure_fst_subset _ _ finite_lensPoles
      (inter_subset_right.trans ((lensPoles_subset_closure h hR he).trans
        (closure_minimal ?_ (X'.graph.map φ hφ).isClosed_support))) (h3.ge.trans fun _ hz => hz.1)
    rintro _ ⟨z, hz, rfl⟩
    rw [← h2] at hz
    exact (notMem_boundary_of_mem_fst _ hz).1

end FurtherNotions.FRSGluing

end
