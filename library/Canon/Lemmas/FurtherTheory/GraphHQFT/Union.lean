/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponOrientation
import Canon.Lemmas.FurtherTheory.GraphHQFT.Embedding
import Canon.Lemmas.FurtherTheory.GraphHQFT.Inner
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.FillingUnion

/-!
# Unions of ribbon graphs

Upright ribbon graphs in manifolds that are carried into one manifold with disjoint images form an
upright ribbon graph in it.

## Main definitions

* `FurtherTheory.GraphHQFT.unionGraph`: the graph formed by the images.
* `FurtherTheory.GraphHQFT.MappedGraph.union`: the same for `G`-graphs.
-/

open Set HQFT RibbonGraphB FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff

noncomputable section

/-- A map that preserves the orientation has bijective differentials. -/
theorem HQFT.ManifoldOrientation.IsPreserving.bijective_mfderiv {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I 1 N] [FiniteDimensional ℝ E] {o : ManifoldOrientation I M}
    {o' : ManifoldOrientation I N} {f : M → N} (h : o.IsPreserving o' f) (m : M) :
    Function.Bijective (mfderiv I I f m) :=
  (LinearMap.equivOfDetNeZero (show E →L[ℝ] E from mfderiv I I f m).toLinearMap
    fun h₀ => (h m).ne' (by rw [h₀, mul_zero])).bijective

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- A closed component of a manifold that is carried into another one is a closed component there,
too. -/
theorem image_connectedComponent {V W : HQFT.Cobordism.{0} 2} {j : V.W → W.W}
    (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hp : V.orientation.IsPreserving W.orientation j) {w : V.W}
    (hw : Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary V.W)) :
    j '' connectedComponent w = connectedComponent (j w) ∧
      Disjoint (connectedComponent (j w)) ((𝓡∂ (2 + 1)).boundary W.W) := by
  have hi : ∀ y ∈ connectedComponent w, y ∈ (𝓡∂ (2 + 1)).interior V.W := fun y hy => by
    rw [← ModelWithCorners.compl_boundary]
    exact disjoint_left.1 hw hy
  have hc : j '' connectedComponent w = connectedComponent (j w) := by
    refine (hj.continuous.image_connectedComponent_subset w).antisymm
      (IsClopen.connectedComponent_subset ⟨?_, ?_⟩ ⟨w, mem_connectedComponent, rfl⟩)
    · exact (isClosed_connectedComponent.isCompact.image hj.continuous).isClosed
    · have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) V.W
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      have hd := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) (hi y hy)
        (.of_forall fun y => hj y) (hp.bijective_mfderiv y)
      rw [← hd.map_nhds_eq']
      exact Filter.image_mem_map (isOpen_connectedComponent.mem_nhds hy)
  refine ⟨hc, hc ▸ disjoint_left.2 ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := W.W))
    ((hj.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (hp.bijective_mfderiv y).2 (hi y hy))

/-- A thickened stratum that is not used at the boundary lies in the interior. -/
theorem IsThick.mem_interior {W : HQFT.Cobordism.{0} 2} {f : ℝ × ℝ × ℝ → W.W} (hf : IsThick W ∅ f)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : f p ∈ (𝓡∂ (2 + 1)).interior W.W := by
  obtain ⟨U, -, hbox, -, -, H⟩ := hf
  rw [← ModelWithCorners.compl_boundary]
  intro hb
  obtain ⟨e, he, -⟩ := (H p ⟨hbox hp, by simp [within]⟩).2.1.1 hb
  exact he

/-- A thickened stratum in the interior, followed by a smooth injection that preserves the
orientation on an open set in which the stratum lies. -/
theorem IsThick.comp {W W' : HQFT.Cobordism.{0} 2} {j : W.W → W'.W} {O : Set W.W} (hO : IsOpen O)
    (hj : ContMDiffOn (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j O)
    (hp : ∀ w ∈ O, W.orientation.toOrientation.PreservesAt W'.orientation.toOrientation j w)
    (hinj : InjOn j O) {f : ℝ × ℝ × ℝ → W.W} (hf : IsThick W ∅ f) (hfO : ∀ p ∈ box, f p ∈ O) :
    IsThick W' ∅ (j ∘ f) := by
  obtain ⟨U, hU, hbox, hsm, hi, H⟩ := hf
  have hw : within ∅ = univ := by simp [within]
  rw [hw, inter_univ] at hsm hi H
  refine ⟨U ∩ f ⁻¹' O, hsm.continuousOn.isOpen_inter_preimage hU hO,
    fun p hp => ⟨hbox hp, hfO p hp⟩, ?_, ?_, fun p hp' => ?_⟩
  · rw [hw, inter_univ]
    exact hj.comp (hsm.mono inter_subset_left) inter_subset_right
  · rw [hw, inter_univ]
    exact fun p hp q hq h => hi hp.1 hq.1 (hinj hp.2 hq.2 h)
  rw [hw, inter_univ] at hp'
  obtain ⟨h₁, h₂, h₃⟩ := H p hp'.1
  have hint : f p ∈ (𝓡∂ (2 + 1)).interior W.W := by
    rw [← ModelWithCorners.compl_boundary]
    exact fun hb => (h₂.1 hb).elim fun e he => he.1
  have hd : Function.Bijective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (f p)) :=
    (LinearMap.equivOfDetNeZero (show EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 + 1)) from mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (f p)).toLinearMap
        fun h0 => ((W.orientation.preservesAt_toOrientation_iff W'.orientation (f p)).1
          (hp _ hp'.2)).ne' (by rw [h0, mul_zero])).bijective
  have hjd := (hj.contMDiffAt (hO.mem_nhds hp'.2)).mdifferentiableAt (n := ∞) (by simp)
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p :=
    (hsm.contMDiffAt (hU.mem_nhds hp'.1)).mdifferentiableAt (by simp)
  refine ⟨?_, ⟨fun hb => ?_, fun ⟨e, he, _⟩ => he.elim⟩,
    fun _ => (hp _ hp'.2).neg.comp (h₃ hint) hjd hfd⟩
  · rw [mfderivWithin_univ] at h₁
    rw [hw, mfderivWithin_univ, mfderiv_comp p hjd hfd]
    exact hd.1.comp h₁
  · exact (disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := W'.W))
      (hjd.isInteriorPoint_of_surjective_mfderiv hd.2 hint) hb).elim

/-- No arc of an upright graph is used at the boundary. -/
theorem RibbonGraph.IsUpright.isThick_arc {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}
    (h : Γ.IsUpright) (r : Fin Γ.arcs) : IsThick W ∅ (Γ.arc r) := by
  have h₀ : {e | ∀ c top, (r, e) ∉ Γ.legs c top} = ∅ := eq_empty_of_forall_notMem fun e he => by
    obtain ⟨c, hc⟩ := h.1 r e
    exact he c _ hc
  exact h₀ ▸ Γ.isThick_arc r

/-- The entries of the image of a list. -/
theorem get_map {α β : Type*} (f : α → β) (l : List α) (i : Fin (l.map f).length) :
    (l.map f).get i = f (l.get (i.cast (List.length_map f))) := by
  simp

section Union

variable {ι : Type} [Fintype ι] {V : ι → HQFT.Cobordism.{0} 2} (Γ : ∀ i, RibbonGraph (V i))
  (h : ∀ i, (Γ i).IsUpright) {W : HQFT.Cobordism.{0} 2} (j : ∀ i, (V i).W → W.W)
  (hj : ∀ i, ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (j i))
  (hp : ∀ i, (V i).orientation.IsPreserving W.orientation (j i))
  (hinj : ∀ i, Function.Injective (j i))
  (hdisj : Pairwise fun i i' =>
    Disjoint (j i '' (𝓡∂ (2 + 1)).interior (V i).W) (range (j i')))

omit [Fintype ι] in
include hj hp hinj in
theorem isThick_image {i : ι} {f : ℝ × ℝ × ℝ → (V i).W} (hf : IsThick (V i) ∅ f) :
    IsThick W ∅ (j i ∘ f) :=
  hf.comp isOpen_univ (hj i).contMDiffOn
    (fun w _ => ((V i).orientation.preservesAt_toOrientation_iff W.orientation w).2 (hp i w))
    (hinj i).injOn fun _ _ => mem_univ _

/-- The numbering of the arcs of a family of graphs. -/
def arcEquiv : Fin (Nat.card (Σ i, Fin (Γ i).arcs)) ≃ Σ i, Fin (Γ i).arcs :=
  (Finite.equivFin _).symm

/-- The numbering of the coupons of a family of graphs. -/
def couponEquiv : Fin (Nat.card (Σ i, Fin (Γ i).coupons)) ≃ Σ i, Fin (Γ i).coupons :=
  (Finite.equivFin _).symm

/-- The arcs on a base of a coupon in the union of a family of graphs. -/
def unionLegs (d : Σ i, Fin (Γ i).coupons) (top : Bool) :
    List (Fin (Nat.card (Σ i, Fin (Γ i).arcs)) × Bool) :=
  ((Γ d.1).legs d.2 top).map (Prod.map (fun r => (arcEquiv Γ).symm ⟨d.1, r⟩) id)

include h in
/-- Every end of an arc is on a coupon. -/
theorem exists_mem_unionLegs (r : Fin (Nat.card (Σ i, Fin (Γ i).arcs))) (e : Bool) :
    ∃ c, (r, e) ∈ unionLegs Γ (couponEquiv Γ c) !e := by
  obtain ⟨c, hc⟩ := (h (arcEquiv Γ r).1).1 (arcEquiv Γ r).2 e
  refine ⟨(couponEquiv Γ).symm ⟨_, c⟩, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact List.mem_map.2 ⟨_, hc, Prod.ext ((arcEquiv Γ).symm_apply_apply r) rfl⟩

omit [Fintype ι] in
include hinj hdisj in
/-- The images of different strata of one kind are disjoint. -/
theorem disjoint_images {κ : ι → Type*} (f : ∀ i, κ i → ℝ × ℝ × ℝ → (V i).W)
    (ht : ∀ i a, IsThick (V i) ∅ (f i a))
    (hf : ∀ i a a', a ≠ a' → Disjoint (f i a '' box) (f i a' '' box)) {b b' : Σ i, κ i}
    (hb : b ≠ b') : Disjoint ((j b.1 ∘ f b.1 b.2) '' box) ((j b'.1 ∘ f b'.1 b'.2) '' box) := by
  obtain ⟨i, a⟩ := b
  obtain ⟨i', a'⟩ := b'
  rw [image_comp, image_comp]
  by_cases hi : i = i'
  · subst hi
    exact disjoint_image_of_injective (hinj i) (hf i a a' fun ha => hb (by rw [ha]))
  · refine (hdisj hi).mono (image_mono ?_) (image_subset_range _ _)
    rintro _ ⟨p, hp, rfl⟩
    exact (ht i a).mem_interior hp

/-- **The union of the images of upright graphs.** -/
def unionGraph : RibbonGraph W where
  arcs := Nat.card (Σ i, Fin (Γ i).arcs)
  coupons := Nat.card (Σ i, Fin (Γ i).coupons)
  legs c := unionLegs Γ (couponEquiv Γ c)
  arc r := j _ ∘ (Γ (arcEquiv Γ r).1).arc (arcEquiv Γ r).2
  coupon c := j _ ∘ (Γ (couponEquiv Γ c).1).coupon (couponEquiv Γ c).2
  isThick_arc r := by
    have h₀ : {e | ∀ c top, (r, e) ∉ unionLegs Γ (couponEquiv Γ c) top} = ∅ :=
      eq_empty_of_forall_notMem fun e he => by
        obtain ⟨c, hc⟩ := exists_mem_unionLegs Γ h r e
        exact he c _ hc
    rw [h₀]
    exact isThick_image j hj hp hinj ((h _).isThick_arc _)
  isThick_coupon c := isThick_image j hj hp hinj ((Γ _).isThick_coupon _)
  arc_eq_coupon c top i := by
    let d := couponEquiv Γ c
    have hl : (unionLegs Γ d top).length = ((Γ d.1).legs d.2 top).length := List.length_map _
    let i' : Fin ((Γ d.1).legs d.2 top).length := i.cast hl
    have hi : (unionLegs Γ d top).get i = Prod.map (fun r => (arcEquiv Γ).symm ⟨d.1, r⟩) id
        (((Γ d.1).legs d.2 top).get i') := get_map _ _ i
    obtain ⟨δ, hδ, H⟩ := (Γ d.1).arc_eq_coupon d.2 top i'
    refine ⟨δ, hδ, fun s hs z hz t ht => ?_⟩
    have key : ∀ b : Σ i, Fin (Γ i).arcs, ∀ p, (j (arcEquiv Γ ((arcEquiv Γ).symm b)).1 ∘
        (Γ (arcEquiv Γ ((arcEquiv Γ).symm b)).1).arc (arcEquiv Γ ((arcEquiv Γ).symm b)).2) p =
          j b.1 ((Γ b.1).arc b.2 p) := fun b p => by rw [Equiv.apply_symm_apply]; rfl
    have hn : joint (unionLegs Γ d top).length i = joint ((Γ d.1).legs d.2 top).length i' :=
      congrArg (fun n => joint n (i : ℕ)) hl
    rw [hi, hn]
    exact (key _ _).trans (congrArg (j d.1) (H s hs z hz t ht))
  coupon_disjoint c c' hc := disjoint_images j hinj hdisj (fun i => (Γ i).coupon)
    (fun i => (Γ i).isThick_coupon) (fun i => (Γ i).coupon_disjoint)
    ((couponEquiv Γ).injective.ne hc)
  arc_disjoint r r' hr := disjoint_images j hinj hdisj (fun i => (Γ i).arc)
    (fun i => (h i).isThick_arc) (fun i => (Γ i).arc_disjoint) ((arcEquiv Γ).injective.ne hr)
  arc_coupon r c p hp q hq he := by
    have key : ∀ (b : Σ i, Fin (Γ i).arcs) (d : Σ i, Fin (Γ i).coupons),
        j b.1 ((Γ b.1).arc b.2 p) = j d.1 ((Γ d.1).coupon d.2 q) →
        ∃ e top, ((arcEquiv Γ).symm b, e) ∈ unionLegs Γ d top ∧ p.2.1 = level e := by
      rintro ⟨i, a⟩ ⟨i', c⟩ he
      by_cases hi : i = i'
      · subst hi
        obtain ⟨e, top, hm, hl⟩ := (Γ i).arc_coupon a c p hp q hq (hinj i he)
        exact ⟨e, top, List.mem_map.2 ⟨_, hm, rfl⟩, hl⟩
      · exact ((hdisj hi).ne_of_mem (mem_image_of_mem _ (((h i).isThick_arc a).mem_interior hp))
          (mem_range_self _) he).elim
    simpa using key (arcEquiv Γ r) (couponEquiv Γ c) he
  end_notMem r e hr := by
    obtain ⟨c, hc⟩ := exists_mem_unionLegs Γ h r e
    exact (hr c _ hc).elim

/-- The union of upright graphs is upright. -/
theorem isUpright_unionGraph : (unionGraph Γ h j hj hp hinj hdisj).IsUpright :=
  ⟨exists_mem_unionLegs Γ h, fun c => by
    have hc := (h (couponEquiv Γ c).1).2 (couponEquiv Γ c).2
    simpa [unionGraph, unionLegs] using hc⟩

/-- The points of the union are those of the images. -/
theorem support_unionGraph :
    (unionGraph Γ h j hj hp hinj hdisj).support = ⋃ i, j i '' (Γ i).support := by
  ext w
  constructor
  · rintro (hw | hw) <;> obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hw
    · exact mem_iUnion.2 ⟨_, _, .inl (mem_iUnion.2 ⟨_, q, hq, rfl⟩), rfl⟩
    · exact mem_iUnion.2 ⟨_, _, .inr (mem_iUnion.2 ⟨_, q, hq, rfl⟩), rfl⟩
  · intro hw
    obtain ⟨i, _, hi, rfl⟩ := mem_iUnion.1 hw
    rcases hi with hi | hi <;> obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hi
    · refine .inl (mem_iUnion.2 ⟨(couponEquiv Γ).symm ⟨i, c⟩, q, hq, ?_⟩)
      exact congrArg (fun d : Σ i, Fin (Γ i).coupons => j d.1 ((Γ d.1).coupon d.2 q))
        ((couponEquiv Γ).apply_symm_apply _)
    · refine .inr (mem_iUnion.2 ⟨(arcEquiv Γ).symm ⟨i, c⟩, q, hq, ?_⟩)
      exact congrArg (fun d : Σ i, Fin (Γ i).arcs => j d.1 ((Γ d.1).arc d.2 q))
        ((arcEquiv Γ).apply_symm_apply _)

end Union

/-- One point with a given property can be chosen in every closed component that meets a set, if
there are such points off the set. -/
theorem exists_points {W : HQFT.Cobordism.{0} 2} {S A : Set W.W}
    (h : ∀ w ∈ S, Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary W.W) →
      ∃ p ∈ connectedComponent w, p ∉ S ∧ p ∈ A) :
    ∃ points ⊆ A, (∀ p ∈ points, p ∉ S ∧
      Disjoint (connectedComponent p) ((𝓡∂ (2 + 1)).boundary W.W) ∧
        (connectedComponent p ∩ S).Nonempty) ∧
      ∀ w ∈ S, Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary W.W) →
        ∃! p, p ∈ points ∧ p ∈ connectedComponent w := by
  let K : Set (ConnectedComponents W.W) := {c | ∃ w ∈ S,
    Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary W.W) ∧ ConnectedComponents.mk w = c}
  have hK : ∀ c : K, ∃ p : W.W, ConnectedComponents.mk p = c.1 ∧ p ∉ S ∧ p ∈ A := by
    rintro ⟨_, w, hw, hd, rfl⟩
    obtain ⟨p, hp, hpA⟩ := h w hw hd
    exact ⟨p, ConnectedComponents.coe_eq_coe'.2 hp, hpA⟩
  choose f hf hfS hfA using hK
  refine ⟨range f, ?_, ?_, fun w hw hd => ⟨f ⟨_, w, hw, hd, rfl⟩, ⟨mem_range_self _, ?_⟩, ?_⟩⟩
  · rintro _ ⟨c, rfl⟩
    exact hfA c
  · rintro _ ⟨c, rfl⟩
    obtain ⟨w, hw, hd, hc⟩ := c.2
    have he : connectedComponent (f c) = connectedComponent w :=
      ConnectedComponents.coe_eq_coe.1 ((hf c).trans hc.symm)
    exact ⟨hfS c, he ▸ hd, w, he ▸ mem_connectedComponent, hw⟩
  · exact ConnectedComponents.coe_eq_coe'.1 (hf _)
  · rintro _ ⟨⟨c, rfl⟩, hc⟩
    refine congrArg f (Subtype.ext ?_)
    exact (hf c).symm.trans (ConnectedComponents.coe_eq_coe'.2 hc)

namespace MappedGraph

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The `G`-graph given by a ribbon graph, its base points and a map on its complement. -/
abbrev ofMap {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (points : Set W.W)
    (h₁ : ∀ p ∈ points, p ∉ Γ.support ∧ Disjoint (connectedComponent p)
      ((𝓡∂ (2 + 1)).boundary W.W) ∧ (connectedComponent p ∩ Γ.support).Nonempty)
    (h₂ : ∀ w ∈ Γ.support, Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary W.W) →
      ∃! p, p ∈ points ∧ p ∈ connectedComponent w)
    (m : C(↥Γ.supportᶜ, X))
    (h₃ : ∀ p : ↥Γ.supportᶜ, (p : W.W) ∈ boundaryPoints W ∪ points → m p = x) :
    MappedGraph X x where
  space := W
  graph := Γ
  points := points
  point_mem := h₁
  existsUnique_point := h₂
  map := m
  map_basepoint := h₃
  mapClass := _
  mk_map := rfl

/-- Every component of the manifold that meets the graph has a base point. -/
theorem exists_point (P : MappedGraph X x) {w : P.space.W} (hw : w ∈ P.graph.support) :
    ∃ p : P.Point, (p.1 : P.space.W) ∈ connectedComponent w := by
  by_cases hd : Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary P.space.W)
  · obtain ⟨p, ⟨hp, hpw⟩, -⟩ := P.existsUnique_point w hw hd
    exact ⟨⟨⟨p, (P.point_mem p hp).1⟩, .inr hp⟩, hpw⟩
  · obtain ⟨p, hp, hpw⟩ := exists_boundaryPoint hd
    exact ⟨⟨⟨p, P.graph.boundaryPoint_notMem hp⟩, .inl hp⟩, hpw⟩

variable {ι : Type} [Fintype ι] (P : ι → MappedGraph X x) (h : ∀ i, (P i).graph.IsUpright)
  {W : HQFT.Cobordism.{0} 2} (j : ∀ i, (P i).space.W → W.W)
  (hj : ∀ i, ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (j i))
  (hp : ∀ i, (P i).space.orientation.IsPreserving W.orientation (j i))
  (hinj : ∀ i, Function.Injective (j i))
  (hdisj : Pairwise fun i i' =>
    Disjoint (j i '' (𝓡∂ (2 + 1)).interior (P i).space.W) (range (j i')))
  (g : C(↥(⋃ i, j i '' (P i).graph.support)ᶜ, X))
  (hg : ∀ i w h h', g ⟨j i w, h'⟩ = (P i).map ⟨w, h⟩)
  (hb : ∀ p ∈ boundaryPoints W, ∀ h, g ⟨p, h⟩ = x)

omit [Fintype ι] in
include h hinj hdisj in
theorem map_notMem_iUnion {i : ι} {w : (P i).space.W} (hw : w ∉ (P i).graph.support) :
    j i w ∉ ⋃ i, j i '' (P i).graph.support := by
  intro hu
  obtain ⟨i', w', hw', he⟩ := mem_iUnion.1 hu
  by_cases hi : i' = i
  · subst hi
    exact hw (hinj i' he ▸ hw')
  · exact (hdisj hi).ne_of_mem (mem_image_of_mem _ ((h i').support_subset hw'))
      (mem_range_self _) he

omit [Fintype ι] in
include h hj hp hinj hdisj in
/-- The base points of the pieces are base points for the union, together with some of the base
points of their boundaries. -/
theorem exists_unionPoints : ∃ p ⊆ ⋃ i, j i '' boundaryPoints (P i).space,
    (∀ q ∈ (⋃ i, j i '' (P i).points) ∪ p, q ∉ ⋃ i, j i '' (P i).graph.support ∧
      Disjoint (connectedComponent q) ((𝓡∂ (2 + 1)).boundary W.W) ∧
        (connectedComponent q ∩ ⋃ i, j i '' (P i).graph.support).Nonempty) ∧
      ∀ w ∈ ⋃ i, j i '' (P i).graph.support,
        Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary W.W) →
          ∃! q, q ∈ (⋃ i, j i '' (P i).points) ∪ p ∧ q ∈ connectedComponent w := by
  set U : Set W.W := ⋃ i, j i '' (P i).points
  obtain ⟨points, hA, h₁, h₂⟩ := exists_points (S := ⋃ i, j i '' (P i).graph.support)
    (A := U ∪ {q ∈ ⋃ i, j i '' boundaryPoints (P i).space | Disjoint (connectedComponent q) U})
    fun w hw _ => by
      by_cases hU : Disjoint (connectedComponent w) U
      · obtain ⟨i, w, hi, rfl⟩ := mem_iUnion.1 hw
        obtain ⟨p, hpw⟩ := (P i).exists_point hi
        have hpw' := (hj i).continuous.image_connectedComponent_subset w (mem_image_of_mem _ hpw)
        exact ⟨j i p.1, hpw', map_notMem_iUnion P h j hinj hdisj p.1.2,
          .inr ⟨mem_iUnion.2 ⟨i, p.1, p.2.resolve_right fun hp => disjoint_left.1 hU hpw'
            (mem_iUnion.2 ⟨i, p.1, hp, rfl⟩), rfl⟩, connectedComponent_eq hpw' ▸ hU⟩⟩
      · obtain ⟨q, hqw, hq⟩ := not_disjoint_iff.1 hU
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
        exact ⟨_, hqw, map_notMem_iUnion P h j hinj hdisj ((P i).point_mem p hp).1, .inl hq⟩
  have hU : U ⊆ points := fun q hq => by
    obtain ⟨i, q, hqi, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨-, hd, w, hwq, hw⟩ := (P i).point_mem q hqi
    rw [connectedComponent_eq hwq] at hd
    obtain ⟨hc, hd'⟩ := image_connectedComponent (hj i) (hp i) hd
    have hqw : q ∈ connectedComponent w := connectedComponent_eq hwq ▸ mem_connectedComponent
    obtain ⟨p, ⟨hp', hpw⟩, -⟩ := h₂ _ (mem_iUnion.2 ⟨i, w, hw, rfl⟩) hd'
    rcases hA hp' with hp₀ | hp₀
    · obtain ⟨i', p, hpi, rfl⟩ := mem_iUnion.1 hp₀
      obtain ⟨p', hp'w, he⟩ := hc.ge hpw
      obtain rfl : i = i' := by
        by_contra hi
        refine (hdisj hi).ne_of_mem ⟨p', ?_, rfl⟩ ⟨p, rfl⟩ he
        rw [← ModelWithCorners.compl_boundary]
        exact disjoint_left.1 hd hp'w
      obtain rfl := hinj i he
      rwa [((P i).existsUnique_point w hw hd).unique ⟨hqi, hqw⟩ ⟨hpi, hp'w⟩]
    · exact (disjoint_left.1 hp₀.2 (connectedComponent_eq hpw ▸ hc.le ⟨q, hqw, rfl⟩) hq).elim
  refine ⟨points \ U, fun q hq => ((hA hq.1).resolve_left hq.2).1, ?_⟩
  rw [union_sdiff_cancel hU]
  exact ⟨h₁, h₂⟩

omit [Fintype ι] in
include hg in
theorem map_unionPoint {p : W.W} (hp : p ∈ ⋃ i, j i '' (boundaryPoints (P i).space ∪ (P i).points))
    (hp') : g ⟨p, hp'⟩ = x := by
  obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
  have hq' : q ∉ (P i).graph.support := fun hs => hp' (mem_iUnion.2 ⟨i, q, hs, rfl⟩)
  exact (hg i q hq' hp').trans ((P i).map_basepoint ⟨q, hq'⟩ hq)

/-- **The union of upright `G`-graphs** in manifolds that are carried into one manifold with
disjoint images, for a map on the complement of the images. -/
def union : MappedGraph X x :=
  have hs := support_unionGraph (fun i => (P i).graph) h j hj hp hinj hdisj
  have hP := exists_unionPoints P h j hj hp hinj hdisj
  { space := W
    graph := unionGraph (fun i => (P i).graph) h j hj hp hinj hdisj
    points := (⋃ i, j i '' (P i).points) ∪ hP.choose
    point_mem := by rw [hs]; exact hP.choose_spec.2.1
    existsUnique_point := by rw [hs]; exact hP.choose_spec.2.2
    map := g.comp ⟨fun w => ⟨w, hs ▸ w.2⟩, continuous_subtype_val.subtype_mk _⟩
    map_basepoint := fun p hp' => hp'.elim (fun h' => hb p h' _) fun h' =>
      map_unionPoint P j g hg (h'.elim
        (fun h' => iUnion_mono (fun _ => image_mono subset_union_right) h')
        fun h' => iUnion_mono (fun _ => image_mono subset_union_left) (hP.choose_spec.1 h')) _
    mapClass := _
    mk_map := rfl }

/-- The base points of the union are those of the pieces and some of those of their boundaries. -/
theorem exists_union_points_eq : ∃ p ⊆ ⋃ i, j i '' boundaryPoints (P i).space,
    (union P h j hj hp hinj hdisj g hg hb).points = (⋃ i, j i '' (P i).points) ∪ p :=
  ⟨_, (exists_unionPoints P h j hj hp hinj hdisj).choose_spec.1, rfl⟩

/-- The pieces of the union. -/
def unionEmbedding (i : ι) : (P i).Embedding (union P h j hj hp hinj hdisj g hg hb) (j i) where
  isClosedEmbedding := (hj i).continuous.isClosedEmbedding (hinj i)
  contMDiff := hj i
  isPreserving := hp i
  arc r := (arcEquiv fun i => (P i).graph).symm ⟨i, r⟩
  coupon c := (couponEquiv fun i => (P i).graph).symm ⟨i, c⟩
  legs_eq _ top := congrArg (unionLegs (fun i => (P i).graph) · top) (Equiv.apply_symm_apply _ _)
  arc_eq _ p _ := congrArg (fun d : Σ i, Fin (P i).graph.arcs => j d.1 ((P d.1).graph.arc d.2 p))
    (Equiv.apply_symm_apply _ _)
  coupon_eq _ p _ :=
    congrArg (fun d : Σ i, Fin (P i).graph.coupons => j d.1 ((P d.1).graph.coupon d.2 p))
      (Equiv.apply_symm_apply _ _)
  map_eq w _ hw := (congrArg g (Subtype.ext hw)).trans
    (hg i w w.2 (map_notMem_iUnion P h j hinj hdisj w.2))

/-- The strata of the union are those of the pieces. -/
theorem bijective_unionEmbedding : Function.Bijective fun e : Σ i, (P i).graph.Stratum =>
    (unionEmbedding P h j hj hp hinj hdisj g hg hb e.1).stratum e.2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, r | c⟩ ⟨i', r' | c'⟩ he
    · have := (arcEquiv fun i => (P i).graph).symm.injective (Sum.inl_injective he)
      cases this
      rfl
    · exact (Sum.inl_ne_inr he).elim
    · exact (Sum.inr_ne_inl he).elim
    · have := (couponEquiv fun i => (P i).graph).symm.injective (Sum.inr_injective he)
      cases this
      rfl
  · rintro (r | c)
    · exact ⟨⟨(arcEquiv (fun i => (P i).graph) r).1, .inl (arcEquiv (fun i => (P i).graph) r).2⟩,
        congrArg Sum.inl (Equiv.symm_apply_apply _ _)⟩
    · exact ⟨⟨(couponEquiv (fun i => (P i).graph) c).1,
        .inr (couponEquiv (fun i => (P i).graph) c).2⟩,
        congrArg Sum.inr (Equiv.symm_apply_apply _ _)⟩

end MappedGraph

end FurtherTheory.GraphHQFT

end
