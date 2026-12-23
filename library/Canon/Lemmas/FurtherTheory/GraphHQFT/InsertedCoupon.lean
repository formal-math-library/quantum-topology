/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.FurtherTheory.GraphHQFT.SurfaceMaps
import Canon.Lemmas.Manifold.FiniteComplementJoined
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Graph

/-!
# The coupons inserted between glued `G`-graphs

Two coloured `G`-graphs are glued along a surface, and at every marked point of the surface a coupon
is inserted.  Its morphism is given by the isomorphism of the colours of the marked point, along any
track of this point in the surface.  There is always such a track.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_tip_eq`: the marked points are the ends of arcs.
* `FurtherTheory.GraphHQFT.GGraph.exists_surfacePath`: tracks in the surface.
* `FurtherTheory.GraphHQFT.GGraph.IsPart.eq_of_coupon`: the end of an arc on the middle line of an
  inserted coupon.
* `FurtherTheorems.GraphHQFT.ExactGraph.Gluing.isIso_hom`: the morphism is an isomorphism.
-/

open Set Topology CategoryTheory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

theorem level_injective : Function.Injective level := fun e e' h => by
  cases e <;> cases e' <;> simp [level] at h ⊢

/-- A point of an arc on the boundary is one of its free ends. -/
theorem level_of_mem_boundary {r : Fin Γ.arcs} {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : Γ.arc r p ∈ (𝓡∂ (2 + 1)).boundary W.W) :
    ∃ e, (∀ c top, (r, e) ∉ Γ.legs c top) ∧ p.2.1 = level e := by
  obtain ⟨U, -, hbU, -, -, H⟩ := Γ.isThick_arc r
  exact (H p ⟨hbU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩).2.1.1 h

theorem tip_mem_boundary_iff {a : Fin Γ.arcs × Bool} :
    Γ.tip a ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ ∀ c top, a ∉ Γ.legs c top := by
  refine ⟨fun h => ?_, fun h => Γ.end_mem_boundary h (by norm_num) (by norm_num)⟩
  obtain ⟨e, he, hl⟩ := level_of_mem_boundary (p := (1 / 2, level a.2, 0))
    ⟨by norm_num, level_mem _, by norm_num⟩ h
  rwa [← level_injective hl] at he

/-- **The marked points** of the boundary are the free ends of the arcs. -/
theorem exists_tip_eq {w : W.W} (hw : w ∈ Γ.support) (hb : w ∈ (𝓡∂ (2 + 1)).boundary W.W) :
    ∃ a, Γ.tip a = w := by
  rcases hw with h | h
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
    obtain ⟨U, -, hbU, -, -, H⟩ := Γ.isThick_coupon c
    obtain ⟨e, he, -⟩ := (H q ⟨hbU (square_subset hq), by simp [within]⟩).2.1.1 hb
    exact he.elim
  · obtain ⟨r, ⟨s, t, z⟩, hq, rfl⟩ := mem_iUnion.1 h
    obtain ⟨e, -, rfl : t = level e⟩ := level_of_mem_boundary (line_subset hq) hb
    obtain ⟨rfl : s = 1 / 2, -, rfl : z = 0⟩ := hq
    exact ⟨(r, e), rfl⟩

/-- The framing of an end on the outgoing surface lies in this surface. -/
theorem exists_incl₁_eq (a : Γ.TipIn (range W.incl₁)) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    ∃ m, W.incl₁ m = Γ.arc a.1.1 (1 / 2, level a.1.2, z) := by
  have hb : ∀ z ∈ Icc (-1 : ℝ) 1, ((1 / 2, level a.1.2, z) : ℝ × ℝ × ℝ) ∈ box := fun z hz =>
    ⟨by norm_num, level_mem _, hz⟩
  have hc : IsPreconnected ((fun z => Γ.arc a.1.1 (1 / 2, level a.1.2, z)) '' Icc (-1 : ℝ) 1) :=
    isPreconnected_Icc.image _ ((Γ.continuousOn_thick (.inl a.1.1)).comp (by fun_prop) hb)
  have hf := tip_mem_boundary_iff.1 (W.range_union.subset (.inr a.2))
  have hs : (fun z => Γ.arc a.1.1 (1 / 2, level a.1.2, z)) '' Icc (-1 : ℝ) 1 ⊆
      range W.incl₀ ∪ range W.incl₁ := by
    rw [W.range_union]
    rintro _ ⟨z, hz, rfl⟩
    exact Γ.end_mem_boundary hf (by norm_num) hz
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hc _ _ W.isClosedEmbedding₀.isClosed_range
    W.isClosedEmbedding₁.isClosed_range hs (by rw [W.disjoint_range.inter_eq, inter_empty])
    with h | h
  · exact (disjoint_left.1 W.disjoint_range (h ⟨0, by norm_num, rfl⟩) a.2).elim
  · exact h ⟨z, hz, rfl⟩

/-- An arc that is alone on a base of a coupon ends in the middle of the base. -/
theorem end_eq_coupon {c : Fin Γ.coupons} {top : Bool} {a : Fin Γ.arcs × Bool}
    (h : Γ.legs c top = [a]) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Γ.arc a.1 (1 / 2, level a.2, z) = Γ.coupon c (1 / 2, level top, z) := by
  have hn : (Γ.legs c top).length = 1 := by rw [h]; rfl
  let i : Fin (Γ.legs c top).length := ⟨0, hn ▸ one_pos⟩
  have hi : (Γ.legs c top).get i = a := List.mem_singleton.1
    ((congrArg ((Γ.legs c top).get i ∈ ·) h).mp (List.get_mem _ i))
  have hc := Γ.arc_level c top i (s := 1 / 2) (by norm_num) hz
  rw [hi] at hc
  refine hc.trans (congrArg (Γ.coupon c) ?_)
  unfold joint
  split_ifs <;> norm_num [portPlace, i, hn]

/-- A path along the image of the parallel copy of an arc, from an end to the middle, comes from a
path in the class of the straight one. -/
theorem exists_path_eq {V : HQFT.Cobordism.{0} 2} {Γ' : RibbonGraph V} {j : W.W → V.W}
    (hj : Continuous j) (hji : Function.Injective j) {r : Fin Γ.arcs} {e : Bool}
    {w v : ↥Γ'.supportᶜ} (δ' : Path w v)
    (hδ : ∀ s, ∃ t ∈ Icc (0 : ℝ) 1, (δ' s : V.W) = j (Γ.arc r (1 / 2, t, 1)))
    (hw : (w : V.W) = j (Γ.arc r (1 / 2, level e, 1)))
    (hv : (v : V.W) = j (Γ.arc r (1 / 2, 1 / 2, 1))) :
    ∃ δ : Path (Γ.copyPoint (.inl r) (endPlace e)) (Γ.copy (.inl r)),
      Path.Homotopic.Quotient.mk δ = .mk (Γ.copyPath (.inl r) (endPlace e) centre) ∧
        ∀ s, (δ' s : V.W) = j (δ s) := by
  have hb : ∀ t : I, ((1 / 2, (t : ℝ), 1) : ℝ × ℝ × ℝ) ∈ box := fun t =>
    ⟨by norm_num, t.2, by norm_num⟩
  let l : C(I, ↥Γ.supportᶜ) := ⟨fun t => Γ.copyPoint (.inl r) ⟨(1 / 2, t), (hb t).1, (hb t).2.1⟩,
    (Γ.continuous_copyPoint (.inl r)).comp (by fun_prop)⟩
  have hl : IsClosedEmbedding fun t => j (l t) := by
    refine Continuous.isClosedEmbedding (by fun_prop) fun t t' h => Subtype.ext ?_
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (Γ.injOn_thick (.inl r) (hb t) (hb t') (hji h))
  have hu : ∀ s, ∃ t : I, j (l t) = δ' s := fun s =>
    (hδ s).elim fun t ht => ⟨⟨t, ht.1⟩, ht.2.symm⟩
  choose u hu using hu
  have hc : Continuous u := by
    refine hl.isInducing.continuous_iff.2 ?_
    rw [show (fun t => (j (l t) : V.W)) ∘ u = fun s => (δ' s : V.W) from funext hu]
    fun_prop
  let p : Path (⟨level e, level_mem e⟩ : I) ⟨1 / 2, by norm_num⟩ := ⟨⟨u, hc⟩,
    hl.injective ((hu 0).trans ((congrArg Subtype.val δ'.source).trans hw)),
    hl.injective ((hu 1).trans ((congrArg Subtype.val δ'.target).trans hv))⟩
  let q : Path (⟨level e, level_mem e⟩ : I) ⟨1 / 2, by norm_num⟩ :=
    ⟨⟨fun s => ⟨AffineMap.lineMap (level e) (1 / 2) (s : ℝ),
      (convex_Icc (0 : ℝ) 1).lineMap_mem (level_mem e) (by norm_num) s.2⟩, by fun_prop⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩
  have hq : Γ.copyPath (.inl r) (endPlace e) centre = q.map l.continuous :=
    Path.ext (funext fun s => congrArg (Γ.copyPoint (.inl r)) (Subtype.ext (by
      simp [endPlace, centre, q, AffineMap.lineMap_apply])))
  refine ⟨p.map l.continuous, ?_, fun s => (hu s).symm⟩
  rw [hq]
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  exact Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic p q).map l)

/-- The path from a coupon with one arc on a base to this arc runs along their middle lines. -/
theorem legPath_mem {c : Fin Γ.coupons} {top e : Bool} {r : Fin Γ.arcs}
    (hl : Γ.legs c top = [(r, e)]) {S : Set W.W}
    (hc : ∀ t ∈ uIcc (1 / 2) (level top), Γ.coupon c (1 / 2, t, 1) ∈ S)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, Γ.arc r (1 / 2, t, 1) ∈ S) (i : Fin (Γ.legs c top).length) (s : I) :
    (Γ.legPath c top i s : W.W) ∈ S := by
  have hn : (Γ.legs c top).length = 1 := by rw [hl]; rfl
  have hi : (Γ.legs c top).get i = (r, e) := List.mem_singleton.1
    ((congrArg ((Γ.legs c top).get i ∈ ·) hl).mp (List.get_mem _ i))
  have hp : portPlace (Γ.legs c top).length i 2⁻¹ = 2⁻¹ := by
    have h : (i : ℕ) = 0 := by have := i.2; omega
    norm_num [portPlace, hn, h]
  rw [legPath, Path.trans_apply]
  split_ifs with hs
  · have h : ∀ s : I, (Γ.copyPath (.inr c) centre (legPlace i top) s : W.W) =
        Γ.coupon c (1 / 2, AffineMap.lineMap (1 / 2) (level top) (s : ℝ), 1) := fun s =>
      congrArg (Γ.coupon c) (by simp [centre, legPlace, hp, AffineMap.lineMap_apply])
    rw [h]
    refine hc _ ?_
    rw [← segment_eq_uIcc, segment_eq_image_lineMap]
    exact mem_image_of_mem _ (Subtype.prop _)
  · have h : ∀ (a : Fin Γ.arcs × Bool) (s : I),
        (Γ.copyPath (.inl a.1) (endPlace a.2) centre s : W.W) =
          Γ.arc a.1 (1 / 2, AffineMap.lineMap (level a.2) (1 / 2) (s : ℝ), 1) := fun a s =>
      congrArg (Γ.arc a.1) (by simp [centre, endPlace, AffineMap.lineMap_apply])
    refine (h _ _).symm ▸ ?_
    rw [hi]
    exact ha _ ((convex_Icc (0 : ℝ) 1).lineMap_mem (level_mem e) (by norm_num) (Subtype.prop _))

end RibbonGraph

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- **Every marked point has a track** in the surface: a path from a base point to the parallel copy
of the end that misses the marked points. -/
theorem GGraph.exists_surfacePath (P : GGraph X x) (a : P.graph.TipIn (range P.space.incl₁)) :
    ∃ (b m : P.Surface₁) (_ : b.1 ∈ P.space.base₁.basepoints) (_ : Path b m),
      P.space.incl₁ m = P.graph.copyPoint (.inl a.1.1) (RibbonGraph.endPlace a.1.2) := by
  obtain ⟨m, hm⟩ := RibbonGraph.exists_incl₁_eq a (z := 1) (by norm_num)
  have hmS : P.space.incl₁ m ∉ P.graph.support := by
    rw [hm]
    exact (P.graph.copyPoint (.inl a.1.1) (RibbonGraph.endPlace a.1.2)).2
  obtain ⟨b, ⟨hb, hbm⟩, -⟩ := P.space.base₁.existsUnique_basepoint m
  have hbS : P.space.incl₁ b ∉ P.graph.support :=
    P.graph.boundaryPoint_notMem (.inr ⟨b, hb, rfl⟩)
  have hF : {m | P.space.incl₁ m ∈ P.graph.support}.Finite :=
    ((finite_range P.graph.tip).preimage
      P.space.isClosedEmbedding₁.injective.injOn).subset fun m hm =>
        P.graph.exists_tip_eq hm (P.space.range_union.subset (.inr ⟨m, rfl⟩))
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast one_lt_two
  have hj := Manifold.joinedIn_compl_finite hr hF hbS hmS
    (connectedComponent_eq hbm ▸ mem_connectedComponent)
  exact ⟨⟨b, hbS⟩, ⟨m, hmS⟩, hb, ((joinedIn_iff_joined hbS hmS).1 hj).somePath, hm⟩

variable {G : Type*} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}

namespace GGraph

/-- Only the image in the target of a path matters. -/
theorem DiffersBy.congr {P P' Q : GGraph X x} {h : Q.mapClass.Rep} {g : P.mapClass.Rep}
    {g' : P'.mapClass.Rep} {q : Q.Point} {w : ↥Q.graph.supportᶜ}
    {γ : Path.Homotopic.Quotient q.1 w} {p : P.Point} {v : ↥P.graph.supportᶜ} {δ : Path p.1 v}
    {p' : P'.Point} {v' : ↥P'.graph.supportᶜ} {δ' : Path p'.1 v'} {a : G}
    (ha : DiffersBy φ h g γ (.mk δ) a) (hδ : ∀ s, g'.1.1 (δ' s) = g.1.1 (δ s)) :
    DiffersBy φ h g' γ (.mk δ') a := by
  obtain ⟨e, rfl⟩ := ha
  have hv : g'.1.1 v' = g.1.1 v := by simpa using hδ 1
  refine ⟨hv.trans e, congrArg (fun t => φ (.op (FundamentalGroup.fromPath
    ((image h γ).trans (.mk t))))) (Path.ext (funext fun s => ?_))⟩
  exact hδ _

section IsPart

variable {P Q : GGraph X x} {g : P.mapClass.Rep} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
  {arc : Fin P.graph.arcs → Fin Q.graph.arcs} {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
  (F : IsPart g h j arc coupon)

include F

/-- The middle of an arc is kept. -/
theorem IsPart.arc_eq_mid (r : Fin P.graph.arcs) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Q.graph.arc (arc r) (1 / 2, 1 / 2, z) = j (P.graph.arc r (1 / 2, 1 / 2, z)) := by
  obtain ⟨t, -, ht, rfl | ⟨e, -, -, he, -⟩⟩ :=
    F.2.2.1 r (1 / 2, 1 / 2, z) ⟨by norm_num, by norm_num, hz⟩
  · exact ht
  · cases e <;> norm_num [level, abs_lt] at he

/-- An end of an arc stays on its half. -/
theorem IsPart.arc_eq_end (r : Fin P.graph.arcs) (e : Bool) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, |t - level e| < 1 / 2 ∧
      Q.graph.arc (arc r) (1 / 2, level e, z) = j (P.graph.arc r (1 / 2, t, z)) := by
  obtain ⟨t, ht, hj, rfl | ⟨e', -, -, he, he'⟩⟩ :=
    F.2.2.1 r (1 / 2, level e, z) ⟨by norm_num, RibbonGraph.level_mem e, hz⟩
  · exact ⟨_, ht, by simp, hj⟩
  · obtain rfl : e' = e := by
      cases e <;> cases e' <;> first | rfl | norm_num [level, abs_lt] at he
    exact ⟨t, ht, he', hj⟩

/-- **The middle line of an inserted coupon.**  A coupon is attached to the end `a` of an arc of a
part, and its half next to this arc runs along the same arc.  If it reaches an end, then this is
`a`. -/
theorem IsPart.eq_of_coupon (hj : IsClosedEmbedding j)
    {a : Fin P.graph.arcs × Bool} {c : Fin Q.graph.coupons} {top : Bool}
    (hl : Q.graph.legs c top = [(arc a.1, a.2)]) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1)
    (hc : ∀ t ∈ uIcc (1 / 2) (level top), ∃ t' ∈ Icc (0 : ℝ) 1,
      Q.graph.coupon c (1 / 2, t, z) = j (P.graph.arc a.1 (1 / 2, t', z))) {t : ℝ}
    (ht : t ∈ uIcc (1 / 2) (level top)) {e : Bool}
    (he : Q.graph.coupon c (1 / 2, t, z) = j (P.graph.arc a.1 (1 / 2, level e, z))) :
    e = a.2 := by
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2, t, z) : ℝ × ℝ × ℝ) ∈ box := fun t ht =>
    ⟨by norm_num, ht, hz⟩
  by_contra hne
  let l : I → Q.space.W := fun t => j (P.graph.arc a.1 (1 / 2, t, z))
  have hle : IsClosedEmbedding l := by
    refine Continuous.isClosedEmbedding (hj.continuous.comp
      ((P.graph.continuousOn_thick (.inl a.1)).comp_continuous (by fun_prop) fun t => hb t t.2))
      fun t t' h => Subtype.ext ?_
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (P.graph.injOn_thick (.inl a.1) (hb t t.2)
      (hb t' t'.2) (hj.injective h))
  let K : Set Q.space.W := (fun t => Q.graph.coupon c (1 / 2, t, z)) '' uIcc (1 / 2) (level top)
  have hI : uIcc (1 / 2) (level top) ⊆ Icc 0 1 :=
    uIcc_subset_Icc (by norm_num) (RibbonGraph.level_mem top)
  have hK : _root_.IsPreconnected K := isPreconnected_uIcc.image _
    ((Q.graph.continuousOn_thick (.inr c)).comp (by fun_prop) fun t ht => hb t (hI ht))
  have hKl : K ⊆ range l := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨v, hv, h⟩ := hc t ht
    exact ⟨⟨v, hv⟩, h.symm⟩
  have hp : _root_.IsPreconnected (l ⁻¹' K) := hle.isInducing.isPreconnected_image.1
    (by rwa [image_preimage_eq_of_subset hKl])
  obtain ⟨t₀, ht₀, hd, h₂⟩ := F.arc_eq_end a.1 a.2 hz
  have h₃ : (⟨t₀, ht₀⟩ : I) ∈ l ⁻¹' K :=
    ⟨level top, right_mem_uIcc, (Q.graph.end_eq_coupon hl hz).symm.trans h₂⟩
  have h₄ : (⟨level e, RibbonGraph.level_mem e⟩ : I) ∈ l ⁻¹' K := ⟨t, ht, he⟩
  obtain ⟨t, ht, h₅⟩ : (⟨1 / 2, by norm_num⟩ : I) ∈ l ⁻¹' K := by
    refine hp.ordConnected.uIcc_subset h₃ h₄ ?_
    obtain ⟨h₅, h₆⟩ := abs_lt.1 hd
    obtain rfl : e = !a.2 := by cases e <;> cases h : a.2 <;> simp_all
    rcases h : a.2 with _ | _ <;> simp only [h, level, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_true, if_false] at h₅ h₆ ⊢
    · exact Icc_subset_uIcc ⟨Subtype.coe_le_coe.1 (by linarith),
        Subtype.coe_le_coe.1 (by norm_num)⟩
    · exact Icc_subset_uIcc' ⟨Subtype.coe_le_coe.1 (by norm_num),
        Subtype.coe_le_coe.1 (by linarith)⟩
  obtain ⟨e', -, -, h₆⟩ := Q.graph.arc_coupon _ _ (1 / 2, 1 / 2, z) (hb _ (by norm_num)) _
    (hb t (hI ht)) ((F.arc_eq_mid _ hz).trans h₅.symm)
  cases e' <;> norm_num [level] at h₆

/-- Hence it meets the boundary of the part only in this end. -/
theorem IsPart.coupon_eq_of_mem_boundary (hj : IsClosedEmbedding j)
    {a : Fin P.graph.arcs × Bool} {c : Fin Q.graph.coupons} {top : Bool}
    (hl : Q.graph.legs c top = [(arc a.1, a.2)]) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1)
    (hc : ∀ t ∈ uIcc (1 / 2) (level top), ∃ t' ∈ Icc (0 : ℝ) 1,
      Q.graph.coupon c (1 / 2, t, z) = j (P.graph.arc a.1 (1 / 2, t', z))) {t : ℝ}
    (ht : t ∈ uIcc (1 / 2) (level top))
    (hb : Q.graph.coupon c (1 / 2, t, z) ∈ j '' (𝓡∂ (2 + 1)).boundary P.space.W) :
    Q.graph.coupon c (1 / 2, t, z) = j (P.graph.arc a.1 (1 / 2, level a.2, z)) := by
  obtain ⟨t', ht', h⟩ := hc t ht
  obtain ⟨y, hy, hyh⟩ := hb
  obtain rfl := hj.injective (hyh.trans h)
  obtain ⟨e, -, rfl : t' = level e⟩ := RibbonGraph.level_of_mem_boundary ⟨by norm_num, ht', hz⟩ hy
  rw [h, F.eq_of_coupon hj hl hz hc ht h]

/-- A track of an end carried over to a coupon that is inserted there gives the track of the arc. -/
theorem IsPart.differsBy_leg_of_mem (hj : IsClosedEmbedding j)
    {a : Fin P.graph.arcs × Bool} {c : Fin Q.graph.coupons} {top : Bool}
    (hl : Q.graph.legs c top = [(arc a.1, a.2)])
    (hc : ∀ t ∈ uIcc (1 / 2) (level top), Q.graph.coupon c (1 / 2, t, 1) ∈
      j '' (P.graph.arc a.1 '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {1})))
    (he : Q.graph.coupon c (1 / 2, 1 / 2, 1) = j (P.graph.arc a.1 (1 / 2, level a.2, 1)))
    {p : P.Point} {τ : P.TipTrack p a} {q : Q.Point} {γ : Q.Track q (.inr c)} {b : G}
    (hb : DiffersBy φ h g γ τ b) (i) : DiffersBy φ h g (leg γ top i) τ.track b := by
  have hi : (Q.graph.legs c top).get i = (arc a.1, a.2) := List.mem_singleton.1
    ((congrArg ((Q.graph.legs c top).get i ∈ ·) hl).mp (List.get_mem _ i))
  have hm : ∀ s, ∃ t ∈ Icc (0 : ℝ) 1, (Q.graph.legPath c top i s : Q.space.W) =
      j (P.graph.arc a.1 (1 / 2, t, 1)) := by
    refine RibbonGraph.legPath_mem hl
      (S := {w | ∃ t ∈ Icc (0 : ℝ) 1, w = j (P.graph.arc a.1 (1 / 2, t, 1))}) (fun t ht => ?_)
      (fun t ht => ?_) i
    · obtain ⟨_, ⟨⟨s, u, z⟩, ⟨rfl : s = 1 / 2, hu, rfl : z = 1⟩, rfl⟩, h⟩ := hc t ht
      exact ⟨u, hu, h.symm⟩
    · obtain ⟨u, hu, h, -⟩ := F.2.2.1 a.1 (1 / 2, t, 1) ⟨by norm_num, ht, by norm_num⟩
      exact ⟨u, hu, h⟩
  have hv : (Q.graph.copy (.inl ((Q.graph.legs c top).get i).1) : Q.space.W) =
      j (P.graph.arc a.1 (1 / 2, 1 / 2, 1)) := by
    rw [hi]
    exact F.arc_eq_mid _ (by norm_num)
  obtain ⟨δ, hδ, hj⟩ := RibbonGraph.exists_path_eq hj.continuous hj.injective _ hm he hv
  have ht : Path.Homotopic.Quotient.trans τ (.mk δ) = τ.track :=
    congrArg (Path.Homotopic.Quotient.trans τ) hδ
  exact ht ▸ hb.trans_mk (Q.graph.legPath c top i) δ fun s => F.2.2.2 _ _ (hj s)

end IsPart

end GGraph

end FurtherTheory.GraphHQFT

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT
open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type*} [Field k] {C : Type*} [Category C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C}

namespace ExactGraph.Gluing

variable {P₀ P₁ Q : ExactGraph S φ} {f : P₀.bare.xBase₁.XHomeomorph P₁.bare.xBase₀}
  (F : P₀.Gluing P₁ Q f)

include F

/-- **The marked points of the glued surface.**  An inserted coupon has its middle in the end of an
arc in this surface. -/
theorem join_eq (a) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Q.graph.coupon (F.join a) (1 / 2, 1 / 2, z) =
      F.j₀ (P₀.graph.arc a.1.1 (1 / 2, level a.1.2, z)) := by
  have hc : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∃ t' ∈ Icc (0 : ℝ) 1,
      Q.graph.coupon (F.join a) (1 / 2, t, z) = F.j₀ (P₀.graph.arc a.1.1 (1 / 2, t', z)) :=
    fun t ht => by
      obtain ⟨_, ⟨⟨s, u, y⟩, ⟨rfl : s = 1 / 2, hu, rfl : y = z⟩, rfl⟩, h⟩ := F.join_mem₀ a t ht z hz
      exact ⟨u, hu, h.symm⟩
  obtain ⟨u, -, h₀⟩ := hc (1 / 2) (by norm_num)
  obtain ⟨q, -, h₁⟩ := F.join_mem₁ a (1 / 2) (by norm_num) z hz
  obtain ⟨m, hm⟩ : Q.graph.coupon (F.join a) (1 / 2, 1 / 2, z) ∈ range (F.j₀ ∘ P₀.bare.incl₁) :=
    F.range_inter ▸ ⟨⟨_, h₀.symm⟩, q, h₁⟩
  exact F.isPart₀.coupon_eq_of_mem_boundary F.isClosedEmbedding₀ (F.legs_join₀ a) hz
    (by simpa [level, uIcc_comm, uIcc_of_le] using hc) left_mem_uIcc
    ⟨_, P₀.space.range_union.subset (.inr ⟨m, rfl⟩), hm⟩

/-- The map along which graphs are glued keeps the points off the graphs. -/
theorem notMem_support {m : P₀.space.base₁.M} (hm : P₀.space.incl₁ m ∉ P₀.graph.support) :
    P₁.space.incl₀ (f.toDiffeomorph m) ∉ P₁.graph.support := fun h => by
  obtain ⟨a', ha'⟩ := P₁.graph.exists_tip_eq h (P₁.space.range_union.subset (.inl ⟨_, rfl⟩))
  obtain ⟨a, ha⟩ := F.mark.surjective ⟨a', ha' ▸ ⟨_, rfl⟩⟩
  obtain ⟨m', hm'⟩ := RibbonGraph.exists_incl₁_eq a (z := 0) (by norm_num)
  have hf := F.framing_eq a m' 0 (by norm_num) hm'
  rw [ha] at hf
  obtain rfl := f.toDiffeomorph.injective
    (P₁.space.isClosedEmbedding₀.injective (hf.trans ha'))
  refine hm (hm' ▸ .inr (mem_iUnion.2 ⟨a.1.1, mem_image_of_mem _ ?_⟩))
  exact ⟨rfl, RibbonGraph.level_mem _, rfl⟩

/-- **The inserted coupons are coloured by isomorphisms.** -/
theorem isIso_hom {a} {q : Q.Point} (γ : Q.Track q (.inr (F.join a))) :
    IsIso (Q.colouring.hom γ) := by
  obtain ⟨b, m, hb, δ, hm⟩ := P₀.exists_surfacePath a
  have hn : ∀ m : P₀.Surface₁, P₁.space.incl₀ (f.toDiffeomorph m.1) ∉ P₁.graph.support :=
    fun m => F.notMem_support m.2
  let i₀ : C(P₀.Surface₁, ↥P₀.graph.supportᶜ) := ⟨fun m => ⟨P₀.space.incl₁ m.1, m.2⟩, by
    have := P₀.space.isClosedEmbedding₁.continuous
    fun_prop⟩
  let i : C(P₀.Surface₁, ↥P₁.graph.supportᶜ) :=
    ⟨fun m => ⟨P₁.space.incl₀ (f.toDiffeomorph m.1), hn m⟩, by
      have := P₁.space.isClosedEmbedding₀.continuous
      have := f.toDiffeomorph.continuous
      fun_prop⟩
  let p₀ : P₀.Point := ⟨i₀ b, .inl (.inr ⟨b, hb, rfl⟩)⟩
  let p₁ : P₁.Point := ⟨i b, .inl (.inl ⟨_, f.image_basepoints.subset ⟨b.1, hb, rfl⟩, rfl⟩)⟩
  have hi : i m = P₁.graph.copyPoint (.inl (F.mark a).1.1) (RibbonGraph.endPlace (F.mark a).1.2) :=
    Subtype.ext (F.framing_eq a m.1 1 (by norm_num) hm)
  let γ₀ : P₀.TipTrack p₀ a.1 := .mk ((δ.map i₀.continuous).cast rfl (Subtype.ext hm.symm))
  let γ₁ : P₁.TipTrack p₁ (F.mark a).1 := .mk ((δ.map i.continuous).cast rfl hi.symm)
  have hγ : GGraph.Carries f γ₀ γ₁ := ⟨_, _, rfl, rfl, fun s => ⟨(δ s).1, rfl, rfl⟩⟩
  have h₀ : GGraph.DiffersBy φ F.g.1 F.g₀.1 γ γ₀ _ :=
    ⟨(F.isPart₀.2.2.2 _ _ (F.join_eq a (z := 1) (by norm_num))).symm, rfl⟩
  have hg : ∀ s, F.g₁.1.1.1 (i (δ s)) = F.g₀.1.1.1 (i₀ (δ s)) := fun s =>
    (F.g₁.2.1 ⟨_, hn (δ s)⟩).trans ((F.charMap_eq (δ s) ⟨_, hn (δ s)⟩ rfl).trans
      (F.g₀.2.2 (δ s)).symm)
  have h₁ : GGraph.DiffersBy φ F.g.1 F.g₁.1 γ γ₁ _ := h₀.congr hg
  have hc : Q.graph.coupon (F.join a) (1 / 2, 1 / 2, 1) =
      F.j₁ (P₁.graph.arc (F.mark a).1.1 (1 / 2, level (F.mark a).1.2, 1)) :=
    (F.join_eq a (z := 1) (by norm_num)).trans ((congrArg F.j₀ hm).symm.trans
      ((F.glue m.1).trans (congrArg F.j₁ (congrArg Subtype.val hi))))
  have h := F.hom_join γ hγ
    (F.isPart₀.differsBy_leg_of_mem F.isClosedEmbedding₀ (F.legs_join₀ a) (fun t ht =>
      F.join_mem₀ a t (by rwa [uIcc_comm, uIcc_of_le (by norm_num [level])] at ht) 1 (by norm_num))
      (F.join_eq a (by norm_num)) h₀)
    (F.isPart₁.differsBy_leg_of_mem F.isClosedEmbedding₁ (F.legs_join₁ a) (fun t ht =>
      F.join_mem₁ a t (by rwa [uIcc_of_le (by norm_num [level])] at ht) 1 (by norm_num)) hc h₁)
  extract_lets E at h
  exact h ▸ E.isIso_hom

end ExactGraph.Gluing

end FurtherTheorems.GraphHQFT
