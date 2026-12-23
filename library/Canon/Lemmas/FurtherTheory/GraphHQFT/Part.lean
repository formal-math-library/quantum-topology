/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColouredFilling
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingOfSystem
import Canon.Lemmas.FurtherTheory.GraphHQFT.Union
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Determined

/-!
# Parts of ribbon graphs

The strata of an upright ribbon graph in an open and closed part of the manifold form an upright
ribbon graph.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.partGraph`: the graph in a part.

## Main results

* `FurtherTheory.GraphHQFT.ColouredFilling.exists_split`: a closed coloured graph in a disconnected
  manifold is a disjoint union.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

namespace RibbonGraph

variable {W W' : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (h : Γ.IsUpright) {O : Set W.W}
  (hO : IsClopen O) {r : W.W → W'.W} (hr : ContMDiffOn (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ r O)
  (hp : ∀ w ∈ O, W.orientation.toOrientation.PreservesAt W'.orientation.toOrientation r w)
  (hinj : InjOn r O)

variable (O) in
/-- The stratum lies in the part `O`. -/
def InPart (e : Γ.Stratum) : Prop :=
  Γ.thick e (1 / 2, 1 / 2, 0) ∈ O

theorem mid_mem_box : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ box :=
  ⟨by norm_num, by norm_num, by norm_num⟩

include hO in
/-- A thickened stratum lies in an open and closed part if one of its points does. -/
theorem thick_mem_iff {e : Γ.Stratum} {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    Γ.thick e p ∈ O ↔ Γ.InPart O e := by
  have hc := convex_box.isPreconnected.image _ (Γ.continuousOn_thick e)
  have hm := mem_image_of_mem (Γ.thick e) mid_mem_box
  exact ⟨fun h => hc.subset_isClopen hO ⟨_, mem_image_of_mem _ hp, h⟩ hm,
    fun h => hc.subset_isClopen hO ⟨_, hm, h⟩ (mem_image_of_mem _ hp)⟩

include hO in
/-- An arc lies in an open and closed part if a coupon to which it is attached does. -/
theorem inPart_arc_iff {c : Fin Γ.coupons} {top : Bool} {a : Fin Γ.arcs × Bool}
    (ha : a ∈ Γ.legs c top) : Γ.InPart O (.inl a.1) ↔ Γ.InPart O (.inr c) := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rw [← Γ.thick_mem_iff hO (p := (1 / 2, level ((Γ.legs c top).get i).2, 0))
      ⟨hs, level_mem _, hz⟩, ← Γ.thick_mem_iff hO (joint_mem i _ top hs hz)]
  exact iff_of_eq (congrArg (· ∈ O) (Γ.arc_level c top i hs hz))

variable (O) in
/-- The numbering of the arcs in a part. -/
def partArc : Fin (Nat.card {a // Γ.InPart O (.inl a)}) ≃ {a // Γ.InPart O (.inl a)} :=
  (Finite.equivFin _).symm

variable (O) in
/-- The numbering of the coupons in a part. -/
def partCoupon : Fin (Nat.card {c // Γ.InPart O (.inr c)}) ≃ {c // Γ.InPart O (.inr c)} :=
  (Finite.equivFin _).symm

/-- The arcs on a base of a coupon in a part. -/
def partLegs (c : {c // Γ.InPart O (.inr c)}) (top : Bool) :
    List (Fin (Nat.card {a // Γ.InPart O (.inl a)}) × Bool) :=
  (Γ.legs c.1 top).pmap (fun a ha => ((Γ.partArc O).symm ⟨a.1, ha⟩, a.2))
    fun _ ha => (Γ.inPart_arc_iff hO ha).2 c.2

theorem map_partLegs (c : {c // Γ.InPart O (.inr c)}) (top : Bool) :
    (Γ.partLegs hO c top).map (Prod.map (fun a => (Γ.partArc O a).1) id) = Γ.legs c.1 top := by
  rw [partLegs, List.map_pmap]
  simp

theorem get_partLegs (c : {c // Γ.InPart O (.inr c)}) (top : Bool)
    (i : Fin (Γ.partLegs hO c top).length) (hi : (i : ℕ) < (Γ.legs c.1 top).length) :
    (Γ.legs c.1 top).get ⟨i, hi⟩ =
      Prod.map (fun a => (Γ.partArc O a).1) id ((Γ.partLegs hO c top).get i) := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp [partLegs]

include hO hinj in
/-- A map that is injective on an open and closed part keeps the strata in it disjoint. -/
theorem eq_of_comp_eq {e e' : Γ.Stratum} (he : Γ.InPart O e) (he' : Γ.InPart O e') {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ box) (hq : q ∈ box) (h : r (Γ.thick e p) = r (Γ.thick e' q)) :
    Γ.thick e p = Γ.thick e' q :=
  hinj ((Γ.thick_mem_iff hO hp).2 he) ((Γ.thick_mem_iff hO hq).2 he') h

variable {Γ}

include h in
/-- Every end of an arc in a part is on a coupon in the part. -/
theorem exists_mem_partLegs (a : Fin (Nat.card {a // Γ.InPart O (.inl a)})) (e : Bool) :
    ∃ c, (a, e) ∈ Γ.partLegs hO (Γ.partCoupon O c) !e := by
  obtain ⟨c, hc⟩ := h.1 (Γ.partArc O a) e
  refine ⟨(Γ.partCoupon O).symm ⟨c, (Γ.inPart_arc_iff hO hc).1 (Γ.partArc O a).2⟩, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact List.mem_pmap.2 ⟨_, hc, Prod.ext ((Γ.partArc O).symm_apply_apply a) rfl⟩

/-- **The strata of an upright graph in an open and closed part**, carried to another manifold. -/
def partGraph : RibbonGraph W' where
  arcs := Nat.card {a // Γ.InPart O (.inl a)}
  coupons := Nat.card {c // Γ.InPart O (.inr c)}
  legs c := Γ.partLegs hO (Γ.partCoupon O c)
  arc a := r ∘ Γ.arc (Γ.partArc O a)
  coupon c := r ∘ Γ.coupon (Γ.partCoupon O c)
  isThick_arc a := by
    have h₀ : {e | ∀ c top, (a, e) ∉ Γ.partLegs hO (Γ.partCoupon O c) top} = ∅ :=
      eq_empty_of_forall_notMem fun e he => by
        obtain ⟨c, hc⟩ := exists_mem_partLegs h hO a e
        exact he c _ hc
    rw [h₀]
    exact (h.isThick_arc _).comp hO.isOpen hr hp hinj fun p hp =>
      (Γ.thick_mem_iff hO (e := .inl _) hp).2 (Γ.partArc O a).2
  isThick_coupon c := (Γ.isThick_coupon _).comp hO.isOpen hr hp hinj fun p hp =>
    (Γ.thick_mem_iff hO (e := .inr _) hp).2 (Γ.partCoupon O c).2
  arc_eq_coupon c top i := by
    let d := Γ.partCoupon O c
    have hl : (Γ.partLegs hO d top).length = (Γ.legs d.1 top).length := List.length_pmap
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon d.1 top (i.cast hl)
    have hi := Γ.get_partLegs hO d top i (i.cast hl).2
    refine ⟨δ, hδ, fun s hs z hz t ht => congrArg r ?_⟩
    have := H s hs z hz t ht
    rw [show (Γ.legs d.1 top).get (i.cast hl) = _ from hi] at this
    exact this.trans (congrArg (fun n => Γ.coupon d.1 (joint n i _ top s t z)) hl.symm)
  coupon_disjoint c c' hc := disjoint_left.2 <| by
    rintro _ ⟨p, hp', rfl⟩ ⟨q, hq, he⟩
    exact (Γ.coupon_disjoint _ _ fun h => hc ((Γ.partCoupon O).injective (Subtype.ext h))).ne_of_mem
      (mem_image_of_mem _ hp') (mem_image_of_mem _ hq) (Γ.eq_of_comp_eq hO hinj (e := .inr _)
        (e' := .inr _) (Γ.partCoupon O c').2 (Γ.partCoupon O c).2 hq hp' he).symm
  arc_disjoint a a' ha := disjoint_left.2 <| by
    rintro _ ⟨p, hp', rfl⟩ ⟨q, hq, he⟩
    exact (Γ.arc_disjoint _ _ fun h => ha ((Γ.partArc O).injective (Subtype.ext h))).ne_of_mem
      (mem_image_of_mem _ hp') (mem_image_of_mem _ hq) (Γ.eq_of_comp_eq hO hinj (e := .inl _)
        (e' := .inl _) (Γ.partArc O a').2 (Γ.partArc O a).2 hq hp' he).symm
  arc_coupon a c p hp' q hq he := by
    obtain ⟨e, top, hm, hl⟩ := Γ.arc_coupon _ _ p hp' q hq (Γ.eq_of_comp_eq hO hinj (e := .inl _)
      (e' := .inr _) (Γ.partArc O a).2 (Γ.partCoupon O c).2 hp' hq he)
    exact ⟨e, top, List.mem_pmap.2 ⟨_, hm, Prod.ext ((Γ.partArc O).symm_apply_apply a) rfl⟩, hl⟩
  end_notMem a e ha := by
    obtain ⟨c, hc⟩ := exists_mem_partLegs h hO a e
    exact (ha c _ hc).elim

/-- The graph in a part is upright. -/
theorem isUpright_partGraph : (partGraph h hO hr hp hinj).IsUpright :=
  ⟨exists_mem_partLegs h hO, fun c => by
    have hc := h.2 (Γ.partCoupon O c).1
    simpa [partGraph, partLegs] using hc⟩

/-- The points of the graph in a part. -/
theorem support_partGraph : (partGraph h hO hr hp hinj).support = r '' (O ∩ Γ.support) := by
  ext y
  constructor
  · rintro (hy | hy) <;> obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hy
    · exact ⟨_, ⟨(Γ.thick_mem_iff hO (e := .inr _) (square_subset hq)).2 (Γ.partCoupon O c).2,
        .inl (mem_iUnion.2 ⟨_, q, hq, rfl⟩)⟩, rfl⟩
    · exact ⟨_, ⟨(Γ.thick_mem_iff hO (e := .inl _) (line_subset hq)).2 (Γ.partArc O c).2,
        .inr (mem_iUnion.2 ⟨_, q, hq, rfl⟩)⟩, rfl⟩
  · rintro ⟨_, ⟨hw, hs | hs⟩, rfl⟩ <;> obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hs
    · refine .inl (mem_iUnion.2 ⟨(Γ.partCoupon O).symm
        ⟨c, (Γ.thick_mem_iff hO (e := .inr c) (square_subset hq)).1 hw⟩, q, hq, ?_⟩)
      exact congrArg (fun d => r (Γ.coupon (Subtype.val d) q)) ((Γ.partCoupon O).apply_symm_apply _)
    · refine .inr (mem_iUnion.2 ⟨(Γ.partArc O).symm
        ⟨c, (Γ.thick_mem_iff hO (e := .inl c) (line_subset hq)).1 hw⟩, q, hq, ?_⟩)
      exact congrArg (fun d => r (Γ.arc (Subtype.val d) q)) ((Γ.partArc O).apply_symm_apply _)

end RibbonGraph

theorem range_coe_equiv {α β : Type*} {s : α → Prop} (e : β ≃ {a // s a}) :
    range (fun b => (e b).1) = {a | s a} :=
  Set.ext fun a => ⟨fun ⟨b, hb⟩ => hb ▸ (e b).2, fun ha => ⟨e.symm ⟨a, ha⟩, by simp⟩⟩

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredMappedGraph

/-- **The part of a closed coloured graph** in an open and closed part of the manifold. -/
theorem exists_part (P : ColouredMappedGraph S φ) (hP : P.graph.IsUpright)
    (h₀ : IsEmpty P.space.base₀.M)
    (h₁ : IsEmpty P.space.base₁.M) (V : TopologicalSpace.Opens P.toGGraph.bare.W)
    (hV : IsClosed (V : Set P.toGGraph.bare.W)) (hne : Nonempty V) :
    ∃ (Γ : RibbonGraph (restrictClosed P.toGGraph.bare h₀ h₁ V hV).toCobordism) (_ : Γ.IsUpright)
      (p : Set V) (h₁ : _) (h₂ : _) (m : C(↥Γ.supportᶜ, X)) (h₃ : _)
      (u : Colouring S φ (MappedGraph.ofMap (x := x) Γ p h₁ h₂ m h₃).toGGraph)
      (F : ColouredMappedGraph.Embedding { MappedGraph.ofMap Γ p h₁ h₂ m h₃ with colouring := u } P
        Subtype.val),
      range F.arc = {a | P.graph.InPart (V : Set P.toGGraph.bare.W) (.inl a)} ∧
        range F.coupon = {c | P.graph.InPart (V : Set P.toGGraph.bare.W) (.inr c)} ∧
          Subtype.val '' p = (V : Set P.toGGraph.bare.W) ∩ P.points := by
  classical
  let Z := restrictClosed P.toGGraph.bare h₀ h₁ V hV
  let r : P.toGGraph.bare.W → Z.toCobordism.W := fun y =>
    if h : y ∈ V then ⟨y, h⟩ else Classical.choice hne
  have hr : ∀ y ∈ V, (show V from r y).1 = y := fun y h => by simp [r, h]
  have hO : IsClopen (V : Set P.toGGraph.bare.W) := ⟨hV, V.2⟩
  have hsm : ContMDiffOn (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ r V := fun y hy =>
    Manifold.contMDiffWithinAt_opens_iff.2 (contMDiffWithinAt_id.congr hr (hr y hy))
  have hp : ∀ w ∈ (V : Set P.toGGraph.bare.W),
      P.toGGraph.bare.orientation.toOrientation.PreservesAt Z.orientation.toOrientation r w := by
    intro w hw
    have : IsManifold (𝓡∂ (2 + 1)) 1 ↥V := IsManifold.of_le (n := ∞) (by simp)
    show P.toGGraph.bare.orientation.toOrientation.PreservesAt
      (P.toGGraph.bare.orientation.toOrientation.restrictOpens V) (fun q => (show ↥V from r q)) w
    refine Manifold.Orientation.PreservesAt.of_comp_left
      (g := (Subtype.val : ↥V → P.toGGraph.bare.W))
      (P.toGGraph.bare.orientation.toOrientation.restrictOpens_preserves V _) ?_
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((hsm.contMDiffAt (V.2.mem_nhds hw)).mdifferentiableAt (by simp))
    refine (P.toGGraph.bare.orientation.toOrientation.preservesAt_id w).congr_of_eventuallyEq ?_
    filter_upwards [V.2.mem_nhds hw] with q hq
    exact (hr q hq).symm
  have hinj : InjOn r V := fun a ha b hb e => by
    rw [← hr a ha, ← hr b hb]
    exact congrArg Subtype.val e
  let Γ := RibbonGraph.partGraph (W := P.toGGraph.bare.toCobordism) hP hO hsm hp hinj
  have hoff : ∀ y : V, y ∈ Γ.support ↔ y.1 ∈ P.graph.support := by
    intro y
    rw [show Γ.support = _ from RibbonGraph.support_partGraph ..]
    constructor
    · rintro ⟨w, ⟨hw, hs⟩, rfl⟩
      exact (congrArg (· ∈ P.graph.support) (hr w hw)).mpr hs
    · exact fun hy => ⟨y.1, ⟨y.2, hy⟩, Subtype.ext (hr _ y.2)⟩
  let m : C(↥Γ.supportᶜ, X) := P.map.comp
    ⟨fun y => ⟨y.1.1, fun h => y.2 ((hoff _).2 h)⟩,
      ((continuous_subtype_val (p := fun y => y ∈ V)).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨p, hpA, h₂, h₃⟩ := exists_points (W := Z.toCobordism) (S := Γ.support)
      (A := {y | y.1 ∈ P.points}) fun w hw _ => by
    obtain ⟨q, hq⟩ := P.exists_point ((hoff w).1 hw)
    have hqV : q.1.1 ∈ (V : Set P.toGGraph.bare.W) := hO.connectedComponent_subset w.2 hq
    refine ⟨⟨q.1.1, hqV⟩, ConnectedComponents.coe_eq_coe'.1 ?_, fun h => q.1.2 ((hoff _).1 h), ?_⟩
    · refine injective_connectedComponentsMap V.isOpenEmbedding'
        (by rw [Subtype.range_coe]; exact hV) ?_
      exact ConnectedComponents.coe_eq_coe'.2 hq
    · rcases q.2 with (⟨n, -⟩ | ⟨n, -⟩) | hq
      exacts [h₀.elim n, h₁.elim n, hq]
  let P₁ : MappedGraph X x :=
    { space := Z.toCobordism
      graph := Γ
      points := p
      point_mem := h₂
      existsUnique_point := h₃
      map := m
      map_basepoint := by
        rintro q ((⟨n, -⟩ | ⟨n, -⟩) | hq)
        exacts [h₀.elim n, h₁.elim n, P.map_basepoint ⟨q.1.1, _⟩ (.inr (hpA hq))]
      mapClass := _
      mk_map := rfl }
  let F : P₁.Embedding P.toMappedGraph Subtype.val :=
    { isClosedEmbedding := hV.isClosedEmbedding_subtypeVal
      contMDiff := contMDiff_subtype_val
      isPreserving := isPreserving_val P.toGGraph.bare h₀ h₁ V hV
      arc := fun a => (P.graph.partArc (V : Set P.toGGraph.bare.W) a).1
      coupon := fun c => (P.graph.partCoupon (V : Set P.toGGraph.bare.W) c).1
      legs_eq := fun c top => (P.graph.map_partLegs hO _ top).symm
      arc_eq := fun a q hq =>
        (hr _ ((P.graph.thick_mem_iff hO (e := .inl _) hq).2 (P.graph.partArc _ a).2)).symm
      coupon_eq := fun c q hq =>
        (hr _ ((P.graph.thick_mem_iff hO (e := .inr _) hq).2 (P.graph.partCoupon _ c).2)).symm
      map_eq := fun w w' h => congrArg P.map (Subtype.ext h) }
  obtain ⟨u, E, hE⟩ := MappedGraph.exists_colouring_of_embedding P₁ P Subtype.val F
  refine ⟨Γ, RibbonGraph.isUpright_partGraph .., p, h₂, h₃, m, P₁.map_basepoint, u, E, ?_, ?_,
    Subset.antisymm (image_subset_iff.2 fun q hq => ⟨q.2, hpA hq⟩) fun y ⟨hy, hyp⟩ => ?_⟩
  · rw [hE]
    exact range_coe_equiv (P.graph.partArc (V : Set P.toGGraph.bare.W))
  · rw [hE]
    exact range_coe_equiv (P.graph.partCoupon (V : Set P.toGGraph.bare.W))
  · have hb : ∀ (W : HQFT.Cobordism.{0} 2) (_ : IsEmpty W.base₀.M) (_ : IsEmpty W.base₁.M)
        (w : W.W), Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary W.W) := fun W _ _ w => by
      rw [← W.range_union, range_eq_empty, range_eq_empty, union_empty]
      exact disjoint_empty _
    obtain ⟨-, -, w, hw, hs⟩ := P.point_mem y hyp
    obtain ⟨q, ⟨hq, hqw⟩, -⟩ := h₃ ⟨w, hO.connectedComponent_subset hy hw⟩ ((hoff _).2 hs)
      (hb Z.toCobordism h₀ h₁ _)
    refine ⟨q, hq, (P.existsUnique_point w hs (hb _ h₀ h₁ _)).unique ⟨hpA hq, ?_⟩
      ⟨hyp, connectedComponent_eq hw ▸ mem_connectedComponent⟩⟩
    exact continuous_subtype_val.image_connectedComponent_subset _ ⟨q, hqw, rfl⟩

end ColouredMappedGraph

/-- The class of the maps of an empty surface is unique. -/
theorem eq_of_isEmpty {M : Type*} [TopologicalSpace M] [IsEmpty M] {B : Set M}
    (f g : BasedMap.HomotopyClass X x M B) : f = g := by
  induction f using Quotient.ind with | _ f
  induction g using Quotient.ind with | _ g
  exact congrArg _ (Subtype.ext (ContinuousMap.ext fun m => isEmptyElim m))

/-- **A closed coloured graph in a disconnected manifold is a disjoint union** of two in manifolds
with fewer components. -/
theorem ColouredFilling.exists_split {N : XManifold.{0} X x 2} (h : IsEmpty N.M)
    (P : ColouredFilling S φ N) (hne : Nonempty P.space.W) (hc : ¬ ConnectedSpace P.space.W) :
    ∃ P₁ P₂ : ColouredFilling S φ N,
      Nat.card (ConnectedComponents P₁.space.W) < Nat.card (ConnectedComponents P.space.W) ∧
      Nat.card (ConnectedComponents P₂.space.W) < Nat.card (ConnectedComponents P.space.W) ∧
      Nonempty (Joined (emptyUnion h h h) P₁ P₂ P) := by
  have hP := P.isFilling
  have hN : IsEmpty N.toHomotopy.M := h
  have h₁ : IsEmpty P.space.base₁.M := P.target.toDiffeomorph.toEquiv.symm.isEmpty
  obtain ⟨g, hg⟩ := P.exists_extends
  obtain ⟨p⟩ := hne
  have := finite_connectedComponents P.toXGraph.bare.toCobordism
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) P.toXGraph.bare.W
  obtain ⟨q, hq⟩ : ∃ q, q ∉ connectedComponent p := (ne_univ_iff_exists_notMem _).1 fun he =>
    hc { toPreconnectedSpace := ⟨he ▸ isPreconnected_connectedComponent⟩, toNonempty := ⟨p⟩ }
  let V : TopologicalSpace.Opens P.toXGraph.bare.W :=
    ⟨connectedComponent p, isOpen_connectedComponent⟩
  have hV : IsClosed (V : Set P.toXGraph.bare.W) := isClosed_connectedComponent
  let V' : TopologicalSpace.Opens P.toXGraph.bare.W :=
    ⟨(V : Set P.toXGraph.bare.W)ᶜ, hV.isOpen_compl⟩
  have hV' : IsClosed (V' : Set P.toXGraph.bare.W) := isClosed_compl_iff.2 V.2
  have hcard : ∀ (V : TopologicalSpace.Opens P.toXGraph.bare.W)
      (_ : IsClosed (V : Set P.toXGraph.bare.W)) {q : P.toXGraph.bare.W}
      (_ : q ∉ (V : Set P.toXGraph.bare.W)), Nat.card (ConnectedComponents V) <
        Nat.card (ConnectedComponents P.toXGraph.bare.W) := fun V hV q hq =>
    card_connectedComponents_piece_lt (i := (Subtype.val : V → P.toXGraph.bare.W))
      V.isOpenEmbedding'
      (by rw [Subtype.range_coe]; exact hV) (b := q) (by rw [Subtype.range_coe]; exact hq)
  obtain ⟨Γ₁, hΓ₁, p₁, a₁, b₁, m₁, c₁, u₁, F₁, hF₁⟩ :=
    ColouredMappedGraph.exists_part (P.withMap g) hP.2 hP.1 h₁ V hV ⟨⟨p, mem_connectedComponent⟩⟩
  obtain ⟨Γ₂, hΓ₂, p₂, a₂, b₂, m₂, c₂, u₂, F₂, hF₂⟩ :=
    ColouredMappedGraph.exists_part (P.withMap g) hP.2 hP.1 h₁ V' hV' ⟨⟨q, hq⟩⟩
  let Z₁ := restrictClosed P.toXGraph.bare hP.1 h₁ V hV
  let Z₂ := restrictClosed P.toXGraph.bare hP.1 h₁ V' hV'
  let D₀ : XCobordism.DisjointUnion Z₁ Z₂ P.toXGraph.bare :=
    { i := Subtype.val
      j := Subtype.val
      isLocalDiffeomorph_i := Manifold.isLocalDiffeomorph_subtype_val V
      isLocalDiffeomorph_j := Manifold.isLocalDiffeomorph_subtype_val V'
      injective_i := Subtype.val_injective
      injective_j := Subtype.val_injective
      isPreserving_i := isPreserving_val P.toXGraph.bare hP.1 h₁ V hV
      isPreserving_j := isPreserving_val P.toXGraph.bare hP.1 h₁ V' hV'
      isCompl_range :=
        (congrArg₂ IsCompl (Subtype.range_coe (s := (V : Set P.toXGraph.bare.W)))
          (Subtype.range_coe (s := (V : Set P.toXGraph.bare.W)ᶜ))).mpr isCompl_compl
      charMap_i := fun _ => Subsingleton.elim _ _
      charMap_j := fun _ => Subsingleton.elim _ _
      base₀ := emptyUnion hP.1 hP.1 hP.1
      base₁ := emptyUnion h₁ h₁ h₁
      incl₀_i := fun m => hP.1.elim m
      incl₀_j := fun m => hP.1.elim m
      incl₁_i := fun m => h₁.elim m
      incl₁_j := fun m => h₁.elim m }
  let P₁ : ColouredMappedGraph S φ := { MappedGraph.ofMap Γ₁ p₁ a₁ b₁ m₁ c₁ with colouring := u₁ }
  let P₂ : ColouredMappedGraph S φ := { MappedGraph.ofMap Γ₂ p₂ a₂ b₂ m₂ c₂ with colouring := u₂ }
  let Q₁ : ColouredFilling S φ N :=
    { toColouredXGraph := P₁.toColouredXGraph
      isFilling := ⟨hP.1, hΓ₁⟩
      target := { P.target with charClass_comp := eq_of_isEmpty _ _ } }
  let Q₂ : ColouredFilling S φ N :=
    { toColouredXGraph := P₂.toColouredXGraph
      isFilling := ⟨hP.1, hΓ₂⟩
      target := { P.target with charClass_comp := eq_of_isEmpty _ _ } }
  have ha : IsCompl (range F₁.arc) (range F₂.arc) := by
    rw [hF₁.1, hF₂.1]
    exact isCompl_compl
  have hc' : IsCompl (range F₁.coupon) (range F₂.coupon) := by
    rw [hF₁.2.1, hF₂.2.1]
    exact isCompl_compl
  refine ⟨Q₁, Q₂, hcard V hV hq, hcard V' hV' fun h => h mem_connectedComponent, ⟨{
    union := D₀
    target_i := fun m => h.elim m
    target_j := fun m => h.elim m
    map₀ := P₁.rep
    extends₀ := fun m => h.elim m
    map₁ := P₂.rep
    extends₁ := fun m => h.elim m
    map := g
    embedding₀ := F₁
    embedding₁ := F₂
    isCompl_arc := ha
    isCompl_coupon := hc'
    points_eq := ?_ }⟩⟩
  · have key : ∀ s t : Set P.toXGraph.bare.W, t = s ∩ t ∪ sᶜ ∩ t := fun s t => by
      rw [← union_inter_distrib_right, union_compl_self, univ_inter]
    exact (key V P.points).trans (congrArg₂ (· ∪ ·) hF₁.2.2.symm hF₂.2.2.symm)

end FurtherTheory.GraphHQFT
