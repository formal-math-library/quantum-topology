/-
The value of the networks of the bare sphere.
-/
import Canon.Lemmas.FurtherTheory.FRSCorrelator.ClosedNetwork
import Canon.Lemmas.FurtherTheory.FRSCorrelator.DiscFaces
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereNetwork

/-!
# The value of a network of the bare sphere

A network of the construction on the round sphere without insertions consists of vertices and edges
of the algebra, and it is connected, as its faces are discs.  So a drawing of it over the plane is a
closed diagram whose value is the unit followed by the counit.

## Main results

* `FurtherTheory.FRSCorrelator.isPreconnected_trace`: the network is connected.
* `FurtherTheory.FRSCorrelator.exists_closedDiagram_of_isPreconnected`: the closed diagram of a
  connected network in a plane.
* `FurtherTheory.FRSCorrelator.exists_closedDiagram`: the closed diagram and its value.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Function DGGPR BordismB
open DefectTQFT.FRS DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {N : Network (BareSphere.sheet k A)}
  {D : Double (BareSphere.sheet k A)}

/-- **The network of the sphere is connected**, as its faces are discs. -/
theorem isPreconnected_trace (h : N.IsFRS D) : _root_.IsPreconnected N.trace := by
  obtain ⟨d, π, hc, -, hf⟩ := h.2.2
  have hd : ∀ x, 1 < d x := fun x => by
    by_contra hx
    exact notMem_boundary_sheet _ (hc.2.2.2.2.mapsTo (not_lt.1 hx)).1
  have hs : N.shadow = N.trace := by
    refine congrArg (_ ∪ ·) (iUnion_congr fun r => ?_)
    exact Set.ext fun x => ⟨fun hx => (mem_iUnion.1 hx).2, fun hx =>
      mem_iUnion.2 ⟨fun p => p.elim, hx⟩⟩
  have : PreconnectedSpace (BareSphere.sheet k A).carrier := ⟨isPreconnected_sheet⟩
  have : LocallyConnectedSpace (BareSphere.sheet k A).carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  exact isPreconnected_of_faces N.isClosed_trace fun x hx => hs ▸ hf x (hs ▸ hx) (hd x)

theorem shadow_subset_trace {X : WorldSheet k A} (N : Network X) : N.shadow ⊆ N.trace :=
  union_subset_union_right _ (iUnion_mono fun _ => iUnion_subset fun _ => Subset.rfl)

/-- The network of the sphere is not empty. -/
theorem nonempty_trace (h : N.IsFRS D) : N.trace.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  obtain ⟨d, π, hc, -, hf⟩ := h.2.2
  have hs : N.shadow = ∅ := subset_empty_iff.1 (hne ▸ shadow_subset_trace N)
  let x : (BareSphere.sheet k A).carrier := toSheet (ofSpace (1, 0, 0))
  obtain ⟨e⟩ := hf x (hs ▸ notMem_empty x) (by
    by_contra hx
    exact notMem_boundary_sheet _ (hc.2.2.2.2.mapsTo (not_lt.1 hx)).1)
  rw [hs, compl_empty, connectedComponentIn_univ] at e
  have := isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := x)).isCompact
  have h2 : CompactSpace (ℝ × ℝ) := e.compactSpace
  exact not_compactSpace_iff.2 inferInstance h2

/-- The preimage of a connected set under an embedding of a compact set which covers it. -/
theorem isPreconnected_preimage_inter {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [T2Space Q] {f : P → Q} {S : Set P} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hinj : InjOn f S) {T : Set Q} (hT : _root_.IsPreconnected T) (hTS : T ⊆ f '' S) :
    _root_.IsPreconnected (f ⁻¹' T ∩ S) := by
  have := isCompact_iff_compactSpace.1 hS
  have hg : Topology.IsClosedEmbedding (S.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.1 hf).isClosedEmbedding (injOn_iff_injective.1 hinj)
  have h1 : _root_.IsPreconnected (S.domRestrict f ⁻¹' T) := by
    rw [← hg.isInducing.isPreconnected_image, image_preimage_eq_inter_range, range_domRestrict,
      inter_eq_left.2 hTS]
    exact hT
  have h2 := h1.image _ continuous_subtype_val.continuousOn
  convert h2 using 1
  ext x
  exact ⟨fun h => ⟨⟨x, h.2⟩, h.1, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩⟩

section Closed

open DefectTQFT.FrobeniusNetwork MonObj ComonObj

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {N : Network (BareSphere.sheet k A)}
  {D : Double (BareSphere.sheet k A)} {Γ : ColumnChart (BareSphere.sheet k A)} {θ : 𝟭 C ≅ 𝟭 C}

/-- The coupons of a network of the sphere are vertices and edges. -/
theorem isFanOrEdge_of_isFRS {k : Type w} [Semiring k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
    [RightRigidCategory C] {A : C} [FrobeniusObj A] {N : Network (BareSphere.sheet k A)}
    {D : Double (BareSphere.sheet k A)} (h : N.IsFRS D) (c : Fin N.graph.coupons) :
    N.IsFanOrEdge c := by
  obtain ⟨bot, top, hl, hb, ht, hm⟩ := h.1.1 c
  cases hc : N.kind c with
  | vertex =>
    rw [hc] at hb ht hm
    obtain rfl : bot = [] := List.map_eq_nil_iff.1 hb
    refine Or.inl ⟨2, top, ?_, hl, hm.trans ?_⟩
    · simpa [CouponKind.top] using congrArg List.length ht
    · rw [fan_two]
      rfl
  | edge =>
    rw [hc] at hb ht hm
    obtain rfl : top = [] := List.map_eq_nil_iff.1 ht
    obtain ⟨a, b, rfl⟩ : ∃ a b, bot = [a, b] := List.length_eq_two.1 (by
      simpa [CouponKind.bottom] using congrArg List.length hb)
    exact Or.inr ⟨a, b, hl, hm⟩
  | pair b => exact b.elim
  | bulkField b => exact b.elim
  | boundaryVertex x => exact absurd x.2.1 (notMem_boundary_sheet x.1)
  | boundaryField b => exact b.elim

/-- The ribbons of a network of the sphere carry `A`. -/
theorem colour_of_isFRS {k : Type w} [Semiring k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
    [RightRigidCategory C] {A : C} [FrobeniusObj A] {N : Network (BareSphere.sheet k A)}
    {D : Double (BareSphere.sheet k A)} (h : N.IsFRS D) (r : Fin N.graph.ribbons) :
    N.colouring.ribbon r = A := by
  obtain ⟨c, top, hr⟩ := exists_mem_legs h (r, false)
  obtain ⟨bot, tp, hl, hb, ht, -⟩ := h.1.1 c
  cases top
  · rw [hl.1] at hr
    simp at hr
  · rw [hl.2] at hr
    have hr' : r ∈ tp := by simpa using hr
    have hm : N.colouring.ribbon r ∈ (N.kind c).top := ht ▸ List.mem_map_of_mem hr'
    cases hc : N.kind c with
    | vertex =>
      rw [hc] at hm
      simpa [CouponKind.top] using hm
    | edge =>
      rw [hc] at hm
      simp [CouponKind.top] at hm
    | pair b => exact b.elim
    | bulkField b => exact b.elim
    | boundaryVertex x => exact absurd x.2.1 (notMem_boundary_sheet x.1)
    | boundaryField b => exact b.elim

/-- The drawing of a part with vertices, edges and the colour `A` alone is a planar network. -/
theorem isPlanarNetwork_of_isStripDrawing {k : Type w} [Semiring k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
    [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
    {Γ : ColumnChart X} (hcol : ∀ r, N.colouring.ribbon r = A) (hfan : ∀ c, N.IsFanOrEdge c)
    {B B' : Boundary C} {T : Diagram B B'} (hT : IsStripDrawing Γ N T) : IsPlanarNetwork A T where
  annular := hT.annular
  colour r := by
    obtain ⟨r₀, hcol₀, -⟩ := hT.ribbon r
    exact hcol₀.trans (hcol r₀)
  dir r _ _ _ _ := hT.dir r
  inPlane := hT.inPlane
  upright c := by
    obtain ⟨c₀, -, ⟨l, r, b', t, hlr, hbt, hq⟩, -⟩ := hT.coupon c
    exact ⟨l, r, b', t, hlr, hbt, fun q hq' => (hq q hq').1⟩
  coupon c := by
    obtain ⟨c₀, -, -, hmk, hlegs⟩ := hT.coupon c
    have hmap : ∀ {top e} {M : List (Fin N.graph.ribbons)},
        N.graph.legs c₀ top = M.map (fun r => (r, e)) →
        T.graph.legs c top = ((T.graph.legs c top).map Prod.fst).map (fun r => (r, e)) ∧
          (T.graph.legs c top).length = M.length := by
      intro top e M hM
      have hF := hlegs top
      refine ⟨?_, by rw [hF.length_eq, hM, List.length_map]⟩
      rw [List.map_map]
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      have := (List.forall₂_iff_get.1 hF).2 i h1 (hF.length_eq ▸ h1)
      simp only [List.get_eq_getElem, hM, List.getElem_map] at this
      simp only [List.getElem_map, comp_apply]
      exact Prod.ext rfl this.1
    rcases hfan c₀ with ⟨m, top, hlen, ⟨h0, h1⟩, hA⟩ | ⟨x, y, ⟨h0, h1⟩, hA⟩
    · exact Or.inl ⟨m, _, (List.length_map _).trans ((hmap h1).2.trans hlen),
        List.length_eq_zero_iff.1 ((hlegs false).length_eq.trans (by simp [h0])), (hmap h1).1,
        hmk.trans hA⟩
    · have h0' : N.graph.legs c₀ false = [x, y].map fun r => (r, true) := by simpa using h0
      obtain ⟨hL, hlen⟩ := hmap h0'
      obtain ⟨x', y', hxy⟩ : ∃ x' y', T.graph.legs c false = [x', y'] :=
        List.length_eq_two.1 hlen
      refine Or.inr ⟨x'.1, y'.1, ?_, List.length_eq_zero_iff.1
        ((hlegs true).length_eq.trans (by simp [h1])), hmk.trans hA⟩
      rw [hL, hxy]
      rfl

/-- A drawing between faces without points, as one between empty boundaries. -/
theorem exists_diagram_empty {k : Type w} [Semiring k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
    [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
    {Γ : ColumnChart X} {B B' : Boundary C} (hB : B.pts = ∅) (hB' : B'.pts = ∅)
    {T : Diagram B B'} (hT : IsStripDrawing Γ N T) :
    ∃ Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty, IsStripDrawing Γ N Λ ∧
      Λ.figure = T.figure := by
  have key : ∀ B : Boundary C, B.pts = ∅ → B = Boundary.empty := by
    rintro ⟨P, _, _, _⟩ rfl
    rfl
  obtain rfl := key B hB
  obtain rfl := key B' hB'
  exact ⟨T, hT, rfl⟩

/-- **The drawing of a connected network in a plane is presented with its value.** -/
theorem exists_closedDiagram_of_isPreconnected (hθ : TensorCat.IsRibbon θ) {X : WorldSheet k A}
    {N : Network X} {Γ : ColumnChart X} {a : k} (hc : _root_.IsPreconnected N.trace)
    (hne : N.trace.Nonempty) (h : IsStripPart Γ N (n := 0) (m := 0) Fin.elim0 Fin.elim0)
    (hup : IsUprightIn Γ N) (hT : N.trace ⊆ Γ '' openSquare)
    (hv : ∀ Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty, IsStripDrawing Γ N Λ →
      _root_.IsPreconnected (planarTrace Λ) → (planarTrace Λ).Nonempty →
        Λ.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty = a • 𝟙 _) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) (G : _),
      Λ.figure = (closedPiece h hup).figure ∧ Λ.IsPresentedBy G ∧
        RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C) := by
  have hS : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have hSd : unitSquare ⊆ Γ.dom := unitSquare_subset_columnRect.trans Γ.rect_subset
  have hconn := isPreconnected_preimage_inter hS (Γ.contMDiffOn.continuousOn.mono hSd)
    (Γ.injOn.mono hSd) hc
    (hT.trans (image_mono fun q hq => ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩))
  have hne' : (Γ ⁻¹' N.trace ∩ unitSquare).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨q, hq, rfl⟩ := hT hx
    exact ⟨q, hx, Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
  obtain ⟨Λ, hΛ, hfig⟩ := exists_diagram_empty (range_eq_empty _) (range_eq_empty _)
    (isStripDrawing_pieceDiagram h hup (cola := Fin.elim0) (εa := Fin.elim0) (colb := Fin.elim0)
    (εb := Fin.elim0) (fun i => i.elim0) fun i => i.elim0)
  obtain ⟨G, hG, he⟩ := exists_isPresentedBy hθ (hv Λ hΛ (hΛ.trace_eq ▸ hconn)
    (hΛ.trace_eq ▸ hne'))
  exact ⟨Λ, G, hfig, hG, he⟩

/-- **The drawing of a network of the sphere has the value `η ≫ ε`.** -/
theorem exists_closedDiagram (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {a : k}
    (ha : η[A] ≫ ε[A] = a • 𝟙 (𝟙_ C)) (hN : N.IsFRS D)
    (h : IsStripPart Γ N (n := 0) (m := 0) Fin.elim0 Fin.elim0) (hup : IsUprightIn Γ N)
    (hT : N.trace ⊆ Γ '' openSquare) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) (G : _),
      Λ.figure = (closedPiece h hup).figure ∧ Λ.IsPresentedBy G ∧
        RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C) :=
  exists_closedDiagram_of_isPreconnected hθ (isPreconnected_trace hN) (nonempty_trace hN) h hup hT
    fun _ hΛ hc hne => presentedVal_of_isPreconnected hθ hs hμΔ (isPlanarNetwork_of_isStripDrawing
      (colour_of_isFRS hN) (isFanOrEdge_of_isFRS hN) hΛ) hc hne ha

end Closed

end FurtherTheory.FRSCorrelator

end
