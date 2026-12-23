/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.Supplements.GraphHQFT.ConvexHole
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.ThickChart
import Canon.Lemmas.Topology.FillStarHomotopy

/-!
# Coupons without arcs

A ribbon graph may have coupons that carry no arcs.  Without them it is a ribbon graph with the same
arcs, and there are the same homotopy classes of paths off both graphs.  A map from the complement
of the graph to a space with trivial second homotopy groups extends over these coupons, after a
homotopy near them.  If the third homotopy groups are trivial, then the extension is unique up to
homotopy.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.dropLone`: the graph without the coupons that carry no arcs.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.bijective_quotient_map_dropLone`: the classes of paths.
* `FurtherTheory.GraphHQFT.RibbonGraph.exists_extension_dropLone`: the extension.
* `FurtherTheory.GraphHQFT.RibbonGraph.homotopicRel_of_dropLone`: its uniqueness.
-/

open Set Topology RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box)
open FurtherTheorems.GraphHQFT (nonempty_thickChart)
open scoped Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- A coupon without arcs. -/
def IsLone (c : Fin Γ.coupons) : Prop :=
  ∀ top, Γ.legs c top = []

/-- The numbers of the coupons with arcs. -/
def tied : Fin (Nat.card {c // ¬Γ.IsLone c}) ≃ {c // ¬Γ.IsLone c} :=
  (Finite.equivFin _).symm

/-- An end of an arc is on a coupon with arcs. -/
theorem forall_notMem_tied {a : Fin Γ.arcs × Bool} :
    (∀ c top, a ∉ Γ.legs (Γ.tied c) top) ↔ ∀ c top, a ∉ Γ.legs c top := by
  refine ⟨fun h c top hc => ?_, fun h c => h _⟩
  have hl : ¬Γ.IsLone c := fun hl => by simp [hl top] at hc
  exact h (Γ.tied.symm ⟨c, hl⟩) top (by simpa using hc)

/-- **The graph without the coupons that carry no arcs.** -/
def dropLone : RibbonGraph W where
  arcs := Γ.arcs
  coupons := Nat.card {c // ¬Γ.IsLone c}
  legs c := Γ.legs (Γ.tied c)
  arc := Γ.arc
  coupon c := Γ.coupon (Γ.tied c)
  isThick_arc r := by
    simp only [Γ.forall_notMem_tied]
    exact Γ.isThick_arc r
  isThick_coupon c := Γ.isThick_coupon _
  arc_eq_coupon c := Γ.arc_eq_coupon _
  coupon_disjoint c c' h := Γ.coupon_disjoint _ _ fun h' => h (Γ.tied.injective (Subtype.ext h'))
  arc_disjoint := Γ.arc_disjoint
  arc_coupon r c := Γ.arc_coupon r _
  end_notMem r e h := Γ.end_notMem r e (Γ.forall_notMem_tied.1 h)

/-- All coupons of the reduced graph have arcs. -/
theorem not_isLone_dropLone (c : Fin Γ.dropLone.coupons) : ¬Γ.dropLone.IsLone c :=
  (Γ.tied c).2

/-- The points of a coupon, without its thickening. -/
private def face (c : Fin Γ.coupons) : Set W.W :=
  Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})

/-- The coupons without arcs are left out of the graph. -/
theorem support_eq_dropLone : Γ.support = Γ.dropLone.support ∪
    ⋃ c ∈ {c | Γ.IsLone c}, Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) := by
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro (h | h)
    · obtain ⟨c, h⟩ := mem_iUnion.1 h
      by_cases hc : Γ.IsLone c
      · exact Or.inr (mem_biUnion hc h)
      · refine Or.inl (Or.inl (mem_iUnion.2 ⟨Γ.tied.symm ⟨c, hc⟩, ?_⟩))
        simpa [dropLone] using h
    · exact Or.inl (Or.inr h)
  · rintro ((h | h) | h)
    · obtain ⟨c, h⟩ := mem_iUnion.1 h
      exact Or.inl (mem_iUnion.2 ⟨_, h⟩)
    · exact Or.inr h
    · obtain ⟨c, -, h⟩ := mem_iUnion₂.1 h
      exact Or.inl (mem_iUnion.2 ⟨c, h⟩)

/-- The reduced graph is a part of the graph. -/
theorem support_dropLone_subset : Γ.dropLone.support ⊆ Γ.support :=
  Γ.support_eq_dropLone ▸ subset_union_left

/-- The reduced graph with the coupons without arcs that are in the set `s`. -/
private def withLone (s : Finset (Fin Γ.coupons)) : Set W.W :=
  Γ.dropLone.support ∪ ⋃ c ∈ s, Γ.face c

/-- The points of a coupon form a compact set. -/
private theorem isCompact_face (c : Fin Γ.coupons) : IsCompact (Γ.face c) :=
  Γ.isCompact_image (.inr c) isCompact_square square_subset

/-- The reduced graph with some of the other coupons is closed. -/
private theorem isClosed_withLone (s : Finset (Fin Γ.coupons)) : IsClosed (Γ.withLone s) :=
  Γ.dropLone.isClosed_support.union (s.isCompact_biUnion fun c _ => Γ.isCompact_face c).isClosed

/-- A coupon without arcs is disjoint from the rest. -/
private theorem disjoint_face {s : Finset (Fin Γ.coupons)} {c : Fin Γ.coupons} (hc : Γ.IsLone c)
    (hs : c ∉ s) : Disjoint (Γ.face c) (Γ.withLone s) := by
  have hd : ∀ c', c' ≠ c → Disjoint (Γ.face c) (Γ.face c') := fun c' h =>
    (Γ.coupon_disjoint c c' h.symm).mono (image_mono square_subset) (image_mono square_subset)
  refine disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨disjoint_iUnion_right.2 fun c' =>
    hd _ fun h => (Γ.tied c').2 (h ▸ hc), disjoint_iUnion_right.2 fun r => ?_⟩,
    disjoint_iUnion₂_right.2 fun c' hc' => hd _ fun h => hs (h ▸ hc')⟩
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, h⟩
  obtain ⟨e, top, hm, -⟩ := Γ.arc_coupon r c p (line_subset hp) q (square_subset hq) h
  simp [hc top] at hm

/-- A coupon without arcs is disjoint from the reduced graph. -/
theorem disjoint_dropLone {c : Fin Γ.coupons} (hc : Γ.IsLone c) :
    Disjoint (Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) Γ.dropLone.support :=
  (Γ.disjoint_face hc (Finset.notMem_empty c)).mono_right subset_union_left

/-- The points of a coupon form a convex set in its box. -/
private theorem convex_square : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) :=
  (convex_Icc 0 1).prod ((convex_Icc 0 1).prod (convex_singleton 0))

/-- The complement without one more coupon. -/
private theorem compl_withLone_insert [DecidableEq (Fin Γ.coupons)] (s : Finset (Fin Γ.coupons))
    (c : Fin Γ.coupons) : (Γ.withLone (insert c s))ᶜ = (Γ.withLone s)ᶜ \ Γ.face c := by
  ext w
  simp [withLone]
  tauto

open Classical in
/-- The complement of the graph. -/
private theorem compl_withLone_isLone : (Γ.withLone {c | Γ.IsLone c})ᶜ = Γ.supportᶜ := by
  rw [Γ.support_eq_dropLone]
  simp [withLone, face]

/-- A coupon without arcs has a compact convex neighbourhood in a chart that keeps off the rest of
the graph. -/
private theorem exists_chart {A : Set W.W} (hA : IsClosed A) {s : Finset (Fin Γ.coupons)}
    {c : Fin Γ.coupons} (hc : Γ.IsLone c) (hs : c ∉ s) (hcA : Disjoint (Γ.face c) A) :
    ∃ (e : OpenPartialHomeomorph (ℝ × ℝ × ℝ) W.W) (K : Set (ℝ × ℝ × ℝ)), K ⊆ e.source ∧
      Convex ℝ K ∧ IsCompact K ∧ Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} ⊆ interior K ∧
        e '' K ⊆ Aᶜ ∩ (Γ.withLone s)ᶜ ∧ Γ.face c = e '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) := by
  obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon c)
  have hC := C.continuousOn
  have hi := C.continuousOn_inv
  have hie := C.inv_apply
  have hO := C.isOpen_image
  rw [within_empty, inter_univ] at hC hi hie hO
  obtain ⟨δ, hδ, hK⟩ := isCompact_square.exists_cthickening_subset_open
    (hC.isOpen_inter_preimage C.isOpen_dom
      (hA.isOpen_compl.inter (Γ.isClosed_withLone s).isOpen_compl))
    fun q hq => ⟨C.box_subset (square_subset hq), hcA.notMem_of_mem_left (mem_image_of_mem _ hq),
      (Γ.disjoint_face hc hs).notMem_of_mem_left (mem_image_of_mem _ hq)⟩
  exact ⟨
    { toFun := Γ.coupon c
      invFun := C.inv
      source := C.dom
      target := Γ.coupon c '' C.dom
      map_source' := fun p => mem_image_of_mem _
      map_target' := forall_mem_image.2 fun p hp => (hie p hp).symm ▸ hp
      left_inv' := hie
      right_inv' := forall_mem_image.2 fun p hp => congrArg _ (hie p hp)
      open_source := C.isOpen_dom
      open_target := hO
      continuousOn_toFun := hC
      continuousOn_invFun := hi }, _, fun p hp => (hK hp).1, convex_square.cthickening δ,
    isCompact_square.cthickening, (Metric.self_subset_thickening hδ _).trans
      (Metric.thickening_subset_interior_cthickening _ _),
    image_subset_iff.2 fun p hp => (hK hp).2, rfl⟩

/-- Classes of paths off the reduced graph and some of the other coupons. -/
private theorem bijective_quotient_map_withLone (s : Finset (Fin Γ.coupons))
    (hs : ∀ c ∈ s, Γ.IsLone c) {O : Set W.W} (hO : O = (Γ.withLone s)ᶜ)
    (h : O ⊆ Γ.dropLone.supportᶜ) (a b : O) :
    Function.Bijective fun γ : Path.Homotopic.Quotient a b => γ.map (.inclusion h) := by
  classical
  induction s using Finset.induction_on generalizing O with
  | empty =>
    obtain rfl : O = Γ.dropLone.supportᶜ := by simp [hO, withLone]
    have : (fun γ : Path.Homotopic.Quotient a b => γ.map (.inclusion h)) = id := funext fun γ => by
      induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl
    exact this ▸ Function.bijective_id
  | insert c s hcs ih =>
    obtain ⟨e, K, hKe, -, -, hSK, hK, hec⟩ :=
      Γ.exists_chart isClosed_empty (hs c (s.mem_insert_self c)) hcs (disjoint_empty _)
    obtain rfl : O = (Γ.withLone s)ᶜ \ e '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) := by
      rw [← hec, hO, Γ.compl_withLone_insert]
    have hSK' := hSK.trans interior_subset
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace (2 + 1)) W.W
    exact (FundamentalGroup.bijective_quotient_map_comp_iff
      (Supplements.bijective_quotient_map_sdiff (finrank_space ▸ by norm_num) e convex_square
        isCompact_square ⟨(0, 0, 0), by simp⟩ (hSK'.trans hKe) (Γ.isClosed_withLone s).isOpen_compl
        ((image_mono hSK').trans (hK.trans inter_subset_right)) a b)
      (.inclusion (compl_subset_compl.2 subset_union_left))).2
        (ih (fun c' hc' => hs c' (s.mem_insert_of_mem hc')) rfl _ _ _)

/-- **There are the same classes of paths** off a ribbon graph and off the graph without the coupons
that carry no arcs. -/
theorem bijective_quotient_map_dropLone (a b : ↥Γ.supportᶜ) :
    Function.Bijective fun γ : Path.Homotopic.Quotient a b =>
      γ.map (.inclusion (compl_subset_compl.2 Γ.support_dropLone_subset)) := by
  classical
  exact Γ.bijective_quotient_map_withLone {c | Γ.IsLone c} (by simp)
    Γ.compl_withLone_isLone.symm _ a b

variable {X : Type*} [TopologicalSpace X]

/-- **Extension over a coupon without arcs.** -/
private theorem exists_extension_withLone (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin 2) X x))
    {A : Set W.W} (hA : IsClosed A) {s : Finset (Fin Γ.coupons)} {c : Fin Γ.coupons}
    (hc : Γ.IsLone c) (hs : c ∉ s) (hcA : Disjoint (Γ.face c) A)
    (g : C(↥((Γ.withLone s)ᶜ \ Γ.face c), X)) : ∃ g' : C(↥(Γ.withLone s)ᶜ, X), g.HomotopicRel
      (g'.comp (.inclusion sdiff_subset)) (Subtype.val ⁻¹' A) := by
  obtain ⟨e, K, hKe, hKc, hKc', hSK, hK, hec⟩ := Γ.exists_chart hA hc hs hcA
  have hO := e.image_source_eq_target
  have h0 : ((0, 0, 0) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) := by simp
  revert g
  rw [hec]
  intro g
  obtain ⟨g', h⟩ := ContinuousMap.exists_homotopicRel_comp_of_starConvex two_pos finrank_space hπ
    e.continuousOn (hO ▸ e.open_target) (hO ▸ e.continuousOn_symm) (fun p => e.left_inv) hKe hKc
    hKc' h0 (convex_square.starConvex h0) hSK (hK.trans inter_subset_right) g
  exact ⟨g', h.map fun F => ⟨F.toHomotopy, fun t w hw => F.prop t w fun h =>
    (hK (image_mono interior_subset h)).1 hw⟩⟩

/-- Extension over several coupons without arcs. -/
private theorem exists_extension_finset (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin 2) X x))
    {A : Set W.W} (hA : IsClosed A) (hΓ : ∀ c, Γ.IsLone c → Disjoint (Γ.face c) A)
    (s : Finset (Fin Γ.coupons)) (hs : ∀ c ∈ s, Γ.IsLone c) (g : C(↥(Γ.withLone s)ᶜ, X)) :
    ∃ g' : C(↥Γ.dropLone.supportᶜ, X), g.HomotopicRel
      (g'.comp (.inclusion (compl_subset_compl.2 subset_union_left))) (Subtype.val ⁻¹' A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : Γ.dropLone.supportᶜ ⊆ (Γ.withLone ∅)ᶜ := by simp [withLone]
    exact ⟨g.comp (.inclusion h), .refl _⟩
  | insert c s hcs ih =>
    have hc := hs c (Finset.mem_insert_self c s)
    have h := Γ.compl_withLone_insert s c
    obtain ⟨g₁, h₁⟩ := Γ.exists_extension_withLone hπ hA hc hcs (hΓ c hc)
      (g.comp (.inclusion h.ge))
    obtain ⟨g', h₂⟩ := ih (fun c' hc' => hs c' (Finset.mem_insert_of_mem hc')) g₁
    exact ⟨g', (h₁.comp_right (.inclusion h.le)).trans
      (h₂.comp_right (.inclusion (h.le.trans sdiff_subset)))⟩

/-- **Extension over the coupons without arcs.**  A map from the complement of a ribbon graph to a
space with trivial second homotopy groups is homotopic to one that extends over the coupons without
arcs.  The homotopy is constant on a given closed set that meets none of these coupons. -/
theorem exists_extension_dropLone (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin 2) X x))
    {A : Set W.W} (hA : IsClosed A)
    (hΓ : ∀ c, Γ.IsLone c → Disjoint (Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) A)
    (g : C(↥Γ.supportᶜ, X)) : ∃ g' : C(↥Γ.dropLone.supportᶜ, X), g.HomotopicRel
      (g'.comp (.inclusion (compl_subset_compl.2 Γ.support_dropLone_subset)))
        (Subtype.val ⁻¹' A) := by
  classical
  have h := Γ.compl_withLone_isLone
  obtain ⟨g', h'⟩ := Γ.exists_extension_finset hπ hA hΓ {c | Γ.IsLone c} (by simp)
    (g.comp (.inclusion h.le))
  exact ⟨g', h'.comp_right (.inclusion h.ge)⟩

/-- Uniqueness of the extension over several coupons without arcs. -/
private theorem homotopicRel_of_withLone
    (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin 3) X x)) {A : Set W.W} (hA : IsClosed A)
    (hΓ : ∀ c, Γ.IsLone c → Disjoint (Γ.face c) A) (s : Finset (Fin Γ.coupons))
    (hs : ∀ c ∈ s, Γ.IsLone c) {O : Set W.W} (hO : O = (Γ.withLone s)ᶜ)
    (h : O ⊆ Γ.dropLone.supportᶜ) {g₀ g₁ : C(↥Γ.dropLone.supportᶜ, X)}
    (H : (g₀.comp (.inclusion h)).HomotopicRel (g₁.comp (.inclusion h)) (Subtype.val ⁻¹' A)) :
    g₀.HomotopicRel g₁ (Subtype.val ⁻¹' A) := by
  classical
  induction s using Finset.induction_on generalizing O with
  | empty =>
    obtain rfl : O = Γ.dropLone.supportᶜ := by simp [hO, withLone]
    exact H
  | insert c s hcs ih =>
    have hc := hs c (s.mem_insert_self c)
    obtain ⟨e, K, hKe, hKc, hKc', hSK, hK, hec⟩ := Γ.exists_chart hA hc hcs (hΓ c hc)
    obtain rfl : O = (Γ.withLone s)ᶜ \ e '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) := by
      rw [← hec, hO, Γ.compl_withLone_insert]
    have he := e.image_source_eq_target
    have h0 : ((0, 0, 0) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) := by simp
    refine ih (fun c' hc' => hs c' (s.mem_insert_of_mem hc')) rfl
      (compl_subset_compl.2 subset_union_left) ?_
    exact ContinuousMap.homotopicRel_of_comp_starConvex three_pos finrank_space hπ e.continuousOn
      (he ▸ e.open_target) (he ▸ e.continuousOn_symm) (fun p => e.left_inv) hKe hKc hKc' h0
      (convex_square.starConvex h0) (hec ▸ (Γ.isCompact_face c).isClosed) hSK
      (hK.trans inter_subset_right) (fun w hw h => (hK h).1 hw) H

/-- **Uniqueness of the extension over the coupons without arcs.**  Maps from the complement of the
reduced graph that are homotopic off the whole graph are homotopic if the target has trivial third
homotopy groups. -/
theorem homotopicRel_of_dropLone (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin 3) X x))
    {A : Set W.W} (hA : IsClosed A)
    (hΓ : ∀ c, Γ.IsLone c → Disjoint (Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) A)
    {g₀ g₁ : C(↥Γ.dropLone.supportᶜ, X)}
    (H : (g₀.comp (.inclusion (compl_subset_compl.2 Γ.support_dropLone_subset))).HomotopicRel
      (g₁.comp (.inclusion (compl_subset_compl.2 Γ.support_dropLone_subset))) (Subtype.val ⁻¹' A)) :
    g₀.HomotopicRel g₁ (Subtype.val ⁻¹' A) := by
  classical
  exact Γ.homotopicRel_of_withLone hπ hA hΓ {c | Γ.IsLone c} (by simp)
    Γ.compl_withLone_isLone.symm _ H

end FurtherTheory.GraphHQFT.RibbonGraph

end
