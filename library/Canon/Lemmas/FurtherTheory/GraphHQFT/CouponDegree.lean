/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponSlab
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfSystem

/-!
# The degrees of the arcs around a coupon

Along a track of a coupon the product of the degrees of the arcs on its bottom base, with their
signs and from left to right, is that of the arcs on its top base: both are the element of a loop
around the coupon.  For the proof the meridian of an arc is moved to the coupon, where it passes the
plane of the coupon once on either side of the arc.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.prod_degree_leg`: the law of the degrees.
* `FurtherTheory.GraphHQFT.Precolouring.exists_base_mem`: the products of the colours on the two
  bases of a coupon have the same degree.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open scoped Manifold Topology unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Map

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)) {a b c : Y}

theorem quotient_map_trans (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p with | _ p =>
  induction q with | _ q =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans p q f.continuous)

theorem quotient_map_symm (p : Path.Homotopic.Quotient a b) : p.symm.map f = (p.map f).symm := by
  induction p with | _ p =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_symm p f.continuous)

theorem conj_of_conj_cast {a' d w w' : Y} {p : Path.Homotopic.Quotient a b}
    {q : Path.Homotopic.Quotient a' d} {m : Path.Homotopic.Quotient d d}
    {r r' : Path.Homotopic.Quotient b w} {h : a' = b} {h' : w' = w}
    (H : (q.trans m).trans q.symm = (r.cast h h').trans (r'.cast h h').symm) :
    ((p.trans (q.cast h.symm rfl)).trans m).trans (p.trans (q.cast h.symm rfl)).symm =
      (p.trans (r.trans r'.symm)).trans p.symm := by
  subst h h'
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at H ⊢
  rw [← H]
  simp only [Path.Homotopic.Quotient.symm_trans_rev, Path.Homotopic.Quotient.trans_assoc]

theorem conj_trans {d w : Y} (p : Path.Homotopic.Quotient a b) {q : Path.Homotopic.Quotient b d}
    {m : Path.Homotopic.Quotient d d} {r r' : Path.Homotopic.Quotient b w}
    (H : (q.trans m).trans q.symm = r.trans r'.symm) :
    ((p.trans q).trans m).trans (p.trans q).symm = (p.trans r).trans (p.trans r').symm := by
  have h := congrArg (fun q => p.trans (q.trans p.symm)) H
  simpa only [Path.Homotopic.Quotient.symm_trans_rev, Path.Homotopic.Quotient.trans_assoc] using h

end Map

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The map of a slab into the complement of the graph given by `f`. -/
def slabMap {O S : Set (ℝ × ℝ)} {f : ℝ × ℝ × ℝ → W.W} (hf : ContinuousOn f (slab O S))
    (hΓ : MapsTo f (slab O S) Γ.supportᶜ) : C(↥(slab O S), ↥Γ.supportᶜ) :=
  ⟨fun p => ⟨f p, hΓ p.2⟩, (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _⟩

/-- The places on the middle line of an arc or on its ends. -/
def arcShadow : Set (ℝ × ℝ) :=
  {y | y.1 = 1 / 2 ∨ y.2 ∉ Ioo (0 : ℝ) 1}

theorem convex_unitSquare : Convex ℝ unitSquare :=
  (convex_Icc _ _).prod (convex_Icc _ _)

theorem slab_subset_box {S : Set (ℝ × ℝ)} : slab unitSquare S ⊆ box :=
  fun _ hp => ⟨hp.1.1, hp.1.2, hp.2.1⟩

/-- The box of an arc off the graph. -/
def arcMap (r : Fin Γ.arcs) : C(↥(slab unitSquare arcShadow), ↥Γ.supportᶜ) :=
  Γ.slabMap (f := Γ.arc r) ((Γ.continuousOn_thick (.inl r)).mono slab_subset_box) fun p hp => by
    by_cases hz : p.2.2 = 0
    · have h := hp.2.2 hz
      rw [arcShadow, mem_ofPred_eq, not_or, not_not] at h
      exact Γ.arc_notMem r (slab_subset_box hp) h.2 fun h' => h.1 (congrArg Prod.fst h')
    · exact Γ.thick_notMem (.inl r) (slab_subset_box hp) hz

theorem end_mem (e : Bool) : ((1 / 2 : ℝ), level e) ∈ unitSquare :=
  (endPlace e).2

theorem side_mem {s t : ℝ} (hs : s = 0 ∨ s = 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (s, t) ∈ unitSquare ∧ (s, t) ∉ arcShadow := by
  rcases hs with rfl | rfl <;>
    exact ⟨⟨by norm_num, Ioo_subset_Icc_self ht⟩, by norm_num [arcShadow, ht.1, ht.2]⟩

/-- The class of the paths from the parallel copy of an arc to the other side that pass beside the
arc. -/
def beside (r : Fin Γ.arcs) (e : Bool) {s t : ℝ} (hs : s = 0 ∨ s = 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Path.Homotopic.Quotient (Γ.copyPoint (.inl r) (endPlace e))
      (Γ.arcMap r ⟨(1 / 2, level e, -1), level_mem_slab (end_mem e) (.inr rfl)⟩) :=
  (Path.Homotopic.Quotient.mk (passPath convex_unitSquare (end_mem e) (side_mem hs ht).1
    (side_mem hs ht).2)).map (Γ.arcMap r)

theorem conj_meridian (r : Fin Γ.arcs) (e : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((Path.Homotopic.Quotient.mk (Γ.copyPath (.inl r) (endPlace e) centre)).trans
      (.mk (Γ.meridian r))).trans
        (Path.Homotopic.Quotient.mk (Γ.copyPath (.inl r) (endPlace e) centre)).symm =
      (Γ.beside r e (.inl rfl) ht).trans (Γ.beside r e (.inr rfl) ht).symm := by
  have hc : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := centre.2
  have hm : ∀ {s : ℝ}, s = 0 ∨ s = 1 → (s, (1 / 2 : ℝ)) ∈ unitSquare ∧ (s, 1 / 2) ∉ arcShadow :=
    fun hs => side_mem hs (by norm_num)
  have hl := hm (s := 1 / 2 - 1 / 2) (.inl (by norm_num))
  have hr := hm (s := 1 / 2 - -(1 / 2)) (.inr (by norm_num))
  have h₁ : Γ.copyPath (.inl r) (endPlace e) centre =
      (straight (segment_level_subset_slab convex_unitSquare (end_mem e) hc (.inl rfl))).map
        (Γ.arcMap r).continuous :=
    Path.ext (funext fun s => Subtype.ext (congrArg (Γ.arc r) (by
      simp [AffineMap.lineMap_apply, endPlace, centre])))
  have h₂ : Γ.meridian r = (ellipse convex_unitSquare hc hl.1 hl.2 hr.1 hr.2).map
      (Γ.arcMap r).continuous :=
    Path.ext (funext fun s => Subtype.ext (congrArg (Γ.arc r) (by
      rw [ellipse_apply]
      ring_nf)))
  have h₃ := congrArg (fun p => Path.Homotopic.Quotient.map p (Γ.arcMap r))
    (conj_ellipse convex_unitSquare (end_mem e) hc hl.1 hl.2 hr.1 hr.2)
  simp only [quotient_map_trans, quotient_map_symm] at h₃
  rw [h₁, h₂]
  refine h₃.trans ?_
  have h₄ : ∀ {s s' : ℝ} (hs : s = 0 ∨ s = 1) (h' : s' = s),
      Path.Homotopic.Quotient.mk (passPath convex_unitSquare (end_mem e) (hm (h' ▸ hs)).1
        (hm (h' ▸ hs)).2) = .mk (passPath convex_unitSquare (end_mem e) (side_mem hs ht).1
          (side_mem hs ht).2) := by
    rintro _ s' hs rfl
    refine Path.Homotopic.Quotient.eq.2 (passPath_homotopic convex_unitSquare (end_mem e) _ _ ?_)
    refine disjoint_left.2 fun y hy => ?_
    obtain ⟨rfl : y.1 = s', ht'⟩ := ((convex_singleton s').prod
      (convex_Ioo (0 : ℝ) 1)).segment_subset (x := (s', 1 / 2)) (y := (s', t))
        ⟨rfl, by norm_num⟩ ⟨rfl, ht⟩ hy
    exact (side_mem hs ht').2
  rw [h₄ (.inl rfl) (by norm_num), h₄ (.inr rfl) (by norm_num)]
  rfl

section Coupon

variable {Γ} {c : Fin Γ.coupons} {ε : ℝ} (hε : 0 < ε)
  (hf : ContinuousOn (Γ.coupon c) (slab (room ε) (Γ.shadow c)))
  (hΓ : MapsTo (Γ.coupon c) (slab (room ε) (Γ.shadow c)) Γ.supportᶜ)

include hε in
theorem mem_room {y : ℝ × ℝ} (hy : y ∈ unitSquare) : y ∈ room ε :=
  ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, by linarith [hy.2.1], by linarith [hy.2.2]⟩

/-- The class of the paths from the parallel copy of a coupon to the other side that pass the plane
of the coupon at `y`. -/
def around (a : unitSquare) {y : ℝ × ℝ} (hy : y ∈ room ε) (hS : y ∉ Γ.shadow c) :
    Path.Homotopic.Quotient (Γ.copyPoint (.inr c) a)
      (Γ.slabMap hf hΓ ⟨(a.1.1, a.1.2, -1), level_mem_slab (mem_room hε a.2) (.inr rfl)⟩) :=
  (Path.Homotopic.Quotient.mk (passPath (convex_room ε) (mem_room hε a.2) hy hS)).map
    (Γ.slabMap hf hΓ)

/-- The place of a point near an attached end of an arc in the plane of the coupon. -/
def spot (n i : ℕ) (e top : Bool) (s t : ℝ) : ℝ × ℝ :=
  ((joint n i e top s (t - level e) 0).1, (joint n i e top s (t - level e) 0).2.1)

theorem arc_minus (top : Bool) (i : Fin (Γ.legs c top).length) :
    Γ.arcMap ((Γ.legs c top).get i).1 ⟨(1 / 2, level ((Γ.legs c top).get i).2, -1),
      level_mem_slab (end_mem _) (.inr rfl)⟩ =
      Γ.slabMap hf hΓ ⟨((legPlace i top).1.1, (legPlace i top).1.2, -1),
        level_mem_slab (mem_room hε (legPlace i top).2) (.inr rfl)⟩ := by
  refine Subtype.ext ((Γ.arc_level c top i (s := 1 / 2) (z := -1) (by norm_num)
    (by norm_num)).trans (congrArg (Γ.coupon c) ?_))
  unfold joint
  split_ifs <;> norm_num [legPlace]

theorem exists_beside_eq (top : Bool) (i : Fin (Γ.legs c top).length) : ∃ δ > 0, ∀ {s t : ℝ}
    (hs : s = 0 ∨ s = 1) (ht : t ∈ Ioo (0 : ℝ) 1), |t - level ((Γ.legs c top).get i).2| < δ →
    ∀ (hy : spot (Γ.legs c top).length i ((Γ.legs c top).get i).2 top s t ∈ room ε)
      (hS : spot (Γ.legs c top).length i ((Γ.legs c top).get i).2 top s t ∉ Γ.shadow c),
      Γ.beside ((Γ.legs c top).get i).1 ((Γ.legs c top).get i).2 hs ht =
        (around hε hf hΓ (legPlace i top) hy hS).cast (Γ.copyPoint_endPlace c top i).symm
          (arc_minus hε hf hΓ top i) := by
  obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon c top i
  refine ⟨δ, hδ, fun {s t} hs ht htδ hy hS => congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun τ => Subtype.ext ?_))⟩
  obtain ⟨u, hu, z, hz, h⟩ := exists_passPath_apply τ
  refine (congrArg (Γ.arc _) (h convex_unitSquare (end_mem _) (side_mem hs ht).1
    (side_mem hs ht).2)).trans (Eq.trans ?_ (congrArg (Γ.coupon c) (h (convex_room ε)
      (mem_room hε (legPlace i top).2) hy hS)).symm)
  have h₁ := H (AffineMap.lineMap (1 / 2) s u) ((convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num)
    (side_mem hs ht).1.1 hu) z hz (u * (t - level ((Γ.legs c top).get i).2)) (by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt htδ)
  refine Eq.trans ?_ (h₁.trans ?_)
  · simp [AffineMap.lineMap_apply, add_comm]
  · refine congrArg (Γ.coupon c) ?_
    unfold spot joint legPlace portPlace
    split_ifs <;> simp [AffineMap.lineMap_apply]
    · constructor <;> ring
    · constructor <;> ring

theorem exists_conj_legPath (top : Bool) (i : Fin (Γ.legs c top).length) : ∃ δ > 0, ∀ {t : ℝ},
    t ∈ Ioo (0 : ℝ) 1 → |t - level ((Γ.legs c top).get i).2| < δ →
    ∀ (hy : spot (Γ.legs c top).length i ((Γ.legs c top).get i).2 top 0 t ∈ room ε)
      (hS : spot (Γ.legs c top).length i ((Γ.legs c top).get i).2 top 0 t ∉ Γ.shadow c)
      (hy' : spot (Γ.legs c top).length i ((Γ.legs c top).get i).2 top 1 t ∈ room ε)
      (hS' : spot (Γ.legs c top).length i ((Γ.legs c top).get i).2 top 1 t ∉ Γ.shadow c),
      ((Path.Homotopic.Quotient.mk (Γ.legPath c top i)).trans (.mk (Γ.meridian _))).trans
        (Path.Homotopic.Quotient.mk (Γ.legPath c top i)).symm =
        (around hε hf hΓ centre hy hS).trans (around hε hf hΓ centre hy' hS').symm := by
  obtain ⟨δ, hδ, H⟩ := exists_beside_eq hε hf hΓ top i
  refine ⟨δ, hδ, fun {t} ht htδ hy hS hy' hS' => ?_⟩
  have h₁ := Γ.conj_meridian ((Γ.legs c top).get i).1 ((Γ.legs c top).get i).2 ht
  rw [H (.inl rfl) ht htδ hy hS, H (.inr rfl) ht htδ hy' hS'] at h₁
  have h₂ := congrArg (fun p => Path.Homotopic.Quotient.map p (Γ.slabMap hf hΓ))
    (conj_passPath (convex_room ε) (mem_room hε centre.2) (mem_room hε (legPlace i top).2)
      hy hS hy' hS')
  simp only [quotient_map_trans, quotient_map_symm] at h₂
  have h₃ : Path.Homotopic.Quotient.mk (Γ.copyPath (.inr c) centre (legPlace i top)) =
      (Path.Homotopic.Quotient.mk (straight (segment_level_subset_slab (convex_room ε)
        (mem_room hε centre.2) (mem_room hε (legPlace i top).2) (.inl rfl)))).map
          (Γ.slabMap hf hΓ) :=
    congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => Subtype.ext
      (congrArg (Γ.coupon c) (by simp [AffineMap.lineMap_apply]))))
  refine (conj_of_conj_cast (p := .mk (Γ.copyPath (.inr c) centre (legPlace i top))) h₁).trans ?_
  rw [h₃]
  exact h₂

theorem around_eq {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hd : Disjoint K (Γ.shadow c))
    {y y' : ℝ × ℝ} (hy : y ∈ K) (hy' : y' ∈ K) (h : y ∈ room ε) (h' : y' ∈ room ε) :
    around hε hf hΓ centre h (hd.notMem_of_mem_left hy) =
      around hε hf hΓ centre h' (hd.notMem_of_mem_left hy') :=
  congrArg (fun p => Path.Homotopic.Quotient.map p (Γ.slabMap hf hΓ))
    (Path.Homotopic.Quotient.eq.2 (passPath_homotopic (convex_room ε) _ h h'
      (hd.mono_left (hK.segment_subset hy hy'))))

end Coupon

section Gap

variable (c : Fin Γ.coupons) (top : Bool)

/-- The places beyond a base of a coupon with `j` arcs on their left. -/
def gap (j : ℕ) : Set (ℝ × ℝ) :=
  {y | (if top then 1 < y.2 else y.2 < 0) ∧ ∀ i : Fin (Γ.legs c top).length,
    if (i : ℕ) < j then portPlace (Γ.legs c top).length i (1 / 2) < y.1
    else y.1 < portPlace (Γ.legs c top).length i (1 / 2)}

theorem convex_gap (j : ℕ) : Convex ℝ (Γ.gap c top j) := by
  rintro y ⟨hy, h⟩ y' ⟨hy', h'⟩ a b ha hb hab
  refine ⟨?_, fun i => ?_⟩
  · cases top
    · exact convex_Iio (0 : ℝ) hy hy' ha hb hab
    · exact convex_Ioi (1 : ℝ) hy hy' ha hb hab
  · have h₁ := h i
    have h₂ := h' i
    split_ifs at h₁ h₂ ⊢
    · exact convex_Ioi (portPlace (Γ.legs c top).length i (1 / 2)) h₁ h₂ ha hb hab
    · exact convex_Iio (portPlace (Γ.legs c top).length i (1 / 2)) h₁ h₂ ha hb hab

theorem disjoint_gap (j : ℕ) : Disjoint (Γ.gap c top j) (Γ.shadow c) := by
  refine disjoint_left.2 ?_
  rintro y ⟨hy, h⟩ (⟨-, h₀, h₁⟩ | ⟨top', i, hi, h'⟩)
  · cases top <;> simp at hy <;> linarith
  · by_cases ht : top' = top
    · subst ht
      have := h i
      split_ifs at this <;> linarith
    · cases top <;> cases top' <;> simp at ht hy h' <;> linarith

theorem spot_mem_gap (i : Fin (Γ.legs c top).length) (e : Bool) {s t : ℝ} (hs : s = 0 ∨ s = 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : spot (Γ.legs c top).length i e top s t ∈
      Γ.gap c top (i + if e = top ↔ s = 0 then 1 else 0) := by
  obtain ⟨h₀, h₁⟩ := ht
  have hp : ∀ (i' : Fin (Γ.legs c top).length) (b : Bool),
      if (i' : ℕ) < i + b.toNat then portPlace (Γ.legs c top).length i' (1 / 2) <
        portPlace (Γ.legs c top).length i b.toNat
      else portPlace (Γ.legs c top).length i b.toNat <
        portPlace (Γ.legs c top).length i' (1 / 2) := by
    intro i' b
    have hn : (0 : ℝ) < 4 * (Γ.legs c top).length - 1 := by
      have : ((i : ℕ) : ℝ) + 1 ≤ (Γ.legs c top).length := by exact_mod_cast i.2
      have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      linarith
    unfold portPlace
    split_ifs with h <;> refine div_lt_div_of_pos_right ?_ hn
    · have : ((i' : ℕ) : ℝ) + 1 ≤ i + b.toNat := by exact_mod_cast h
      cases b <;>
        simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero] at * <;> linarith
    · have : ((i : ℕ) : ℝ) + b.toNat ≤ i' := by exact_mod_cast not_lt.1 h
      cases b <;>
        simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero] at * <;> linarith
  refine ⟨?_, fun i' => ?_⟩
  · cases e <;> cases top <;> simp [spot, joint, level] <;> linarith
  · have h := hp i' (decide (e = top ↔ s = 0))
    rcases hs with rfl | rfl <;> by_cases he : e = top <;> simpa [spot, joint, he] using h

end Gap

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

namespace MappedGraph

open RibbonGraph GGraph

variable {P : MappedGraph X x} {p : P.Point} {c : Fin P.graph.coupons}
  (γ : P.Track p (.inr c)) {ε : ℝ}
  (hε : 0 < ε) (hf : ContinuousOn (P.graph.coupon c) (slab (room ε) (P.graph.shadow c)))
  (hΓ : MapsTo (P.graph.coupon c) (slab (room ε) (P.graph.shadow c)) P.graph.supportᶜ)

/-- The track of a coupon, followed by a path that passes the plane of the coupon at `y`. -/
def past (y : ↥(room ε \ P.graph.shadow c)) :
    Path.Homotopic.Quotient p.1 (P.graph.slabMap hf hΓ ⟨(centre.1.1, centre.1.2, -1),
      level_mem_slab (mem_room hε centre.2) (.inr rfl)⟩) :=
  γ.trans (around hε hf hΓ centre y.2.1 y.2.2)

theorem past_eq {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hd : Disjoint K (P.graph.shadow c))
    {y y' : ↥(room ε \ P.graph.shadow c)} (hy : y.1 ∈ K) (hy' : y'.1 ∈ K) :
    past γ hε hf hΓ y = past γ hε hf hΓ y' :=
  congrArg γ.trans (around_eq hε hf hΓ hK hd hy hy' y.2.1 y'.2.1)

theorem exists_degree_leg (top : Bool) (i : Fin (P.graph.legs c top).length) :
    ∃ y y' : ↥(room ε \ P.graph.shadow c), y.1 ∈ P.graph.gap c top i ∧
      y'.1 ∈ P.graph.gap c top (i + 1) ∧
      (if ((P.graph.legs c top).get i).2 = top then (degree φ (leg γ top i))⁻¹
        else degree φ (leg γ top i)) =
        quot φ (image (past γ hε hf hΓ y)) (image (past γ hε hf hΓ y')) := by
  obtain ⟨δ, hδ, H⟩ := exists_conj_legPath hε hf hΓ top i
  set e := ((P.graph.legs c top).get i).2 with he
  have h₁ : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      ∀ᶠ t in 𝓝 (level e), spot (P.graph.legs c top).length i e top s t ∈ room ε := by
    intro s hs
    have hc : Continuous fun t => spot (P.graph.legs c top).length i e top s t := by
      unfold spot joint
      split_ifs <;> fun_prop
    refine hc.continuousAt.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (mem_room hε ?_))
    have := joint_mem i e top hs (z := 0) (by norm_num)
    simp only [spot, sub_self]
    exact ⟨this.1, this.2.1⟩
  have h₂ : ∀ᶠ t in 𝓝 (level e), |t - level e| < δ := Metric.ball_mem_nhds _ hδ
  have : (𝓝[Ioo (0 : ℝ) 1] (level e)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    rw [closure_Ioo zero_ne_one]
    exact level_mem e
  have h₃ : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] (level e), t ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  obtain ⟨t, ht, hy, hy', htδ⟩ := (h₃.and (((h₁ (s := 0) (by norm_num)).and ((h₁ (s := 1)
    (by norm_num)).and h₂)).filter_mono nhdsWithin_le_nhds)).exists
  have hg := P.graph.spot_mem_gap c top i e (.inl rfl) ht
  have hg' := P.graph.spot_mem_gap c top i e (.inr rfl) ht
  have hS := (P.graph.disjoint_gap c top _).notMem_of_mem_left hg
  have hS' := (P.graph.disjoint_gap c top _).notMem_of_mem_left hg'
  have h : degree φ (leg γ top i) = quot φ (image (past γ hε hf hΓ ⟨_, hy, hS⟩))
      (image (past γ hε hf hΓ ⟨_, hy', hS'⟩)) :=
    (congrArg (elem φ) (conj_trans γ (H ht htδ hy hS hy' hS'))).trans (elem_trans_symm φ _ _)
  by_cases he' : e = top
  · exact ⟨⟨_, hy', hS'⟩, ⟨_, hy, hS⟩, by simpa [he'] using hg', by simpa [he'] using hg,
      by rw [if_pos he', h, quot_inv]⟩
  · exact ⟨⟨_, hy, hS⟩, ⟨_, hy', hS'⟩, by simpa [he'] using hg, by simpa [he'] using hg',
      by rw [if_neg he', h]⟩

theorem prod_eq (top : Bool) {y y' : ↥(room ε \ P.graph.shadow c)} (hy : y.1 ∈ P.graph.gap c top 0)
    (hy' : y'.1 ∈ P.graph.gap c top (P.graph.legs c top).length) :
    (List.ofFn fun i => if ((P.graph.legs c top).get i).2 = top then (degree φ (leg γ top i))⁻¹
        else degree φ (leg γ top i)).prod =
      quot φ (image (past γ hε hf hΓ y)) (image (past γ hε hf hΓ y')) := by
  set f : Fin (P.graph.legs c top).length → G := fun i =>
    if ((P.graph.legs c top).get i).2 = top then (degree φ (leg γ top i))⁻¹
    else degree φ (leg γ top i)
  have h : ∀ (j : Fin ((P.graph.legs c top).length + 1)) (y' : ↥(room ε \ P.graph.shadow c)),
      y'.1 ∈ P.graph.gap c top j → Fin.partialProd f j =
        quot φ (image (past γ hε hf hΓ y)) (image (past γ hε hf hΓ y')) := by
    intro j
    induction j using Fin.induction with
    | zero =>
      intro y' hy'
      rw [past_eq γ hε hf hΓ (P.graph.convex_gap c top 0) (P.graph.disjoint_gap c top 0) hy hy',
        quot_self, Fin.partialProd_zero]
    | succ i ih =>
      intro y' hy'
      obtain ⟨z, z', hz, hz', h⟩ := exists_degree_leg φ γ hε hf hΓ top i
      rw [Fin.partialProd_succ, ih z hz, past_eq γ hε hf hΓ (P.graph.convex_gap c top (i + 1))
        (P.graph.disjoint_gap c top (i + 1)) hy' hz']
      exact (congrArg (_ * ·) h).trans (quot_mul φ _ _ _)
  have h' := h (Fin.last _) y' hy'
  rwa [Fin.partialProd, Fin.val_last, List.take_of_length_le (by simp)] at h'

theorem prod_degree_leg :
    (List.ofFn fun i => if ((P.graph.legs c false).get i).2 = false then
      (degree φ (leg γ false i))⁻¹ else degree φ (leg γ false i)).prod =
    (List.ofFn fun i => if ((P.graph.legs c true).get i).2 = true then
      (degree φ (leg γ true i))⁻¹ else degree φ (leg γ true i)).prod := by
  obtain ⟨ε, hε, hf, hΓ⟩ := P.graph.exists_room c
  -- the places beyond the corners of the square
  have hr : ∀ b : Bool, (bif b then 1 + ε / 2 else -(ε / 2)) ∈ Ioo (-ε) (1 + ε) := by
    rintro (_ | _) <;> constructor <;> simp only [cond_true, cond_false] <;> linarith
  let y (b top : Bool) : ℝ × ℝ :=
    (bif b then 1 + ε / 2 else -(ε / 2), bif top then 1 + ε / 2 else -(ε / 2))
  have hg : ∀ b top, y b top ∈
      P.graph.gap c top (bif b then (P.graph.legs c top).length else 0) := by
    intro b top
    refine ⟨?_, fun i => ?_⟩
    · cases top <;> simp [y, hε]
    · have := portPlace_mem i (s := 1 / 2) (by norm_num)
      cases b
      · simp [y]
        linarith [this.1]
      · simp [y]
        linarith [this.2]
  let z (b top : Bool) : ↥(room ε \ P.graph.shadow c) :=
    ⟨y b top, ⟨hr b, hr top⟩, (P.graph.disjoint_gap c top _).notMem_of_mem_left (hg b top)⟩
  have h₀ : past γ hε hf hΓ (z false false) = past γ hε hf hΓ (z false true) := by
    refine past_eq γ hε hf hΓ (K := Iio 0 ×ˢ univ) ((convex_Iio _).prod convex_univ)
      (disjoint_left.2 ?_) ?_ ?_
    · rintro a ⟨ha : a.1 < 0, -⟩ (⟨h, -⟩ | ⟨top, i, hi, -⟩)
      · exact ha.not_ge h.1
      · exact ha.not_ge (hi ▸ (portPlace_mem i (s := 1 / 2) (by norm_num)).1)
    · simp [z, y, hε]
    · simp [z, y, hε]
  have h₁ : past γ hε hf hΓ (z true false) = past γ hε hf hΓ (z true true) := by
    refine past_eq γ hε hf hΓ (K := Ioi 1 ×ˢ univ) ((convex_Ioi _).prod convex_univ)
      (disjoint_left.2 ?_) ?_ ?_
    · rintro a ⟨ha : 1 < a.1, -⟩ (⟨h, -⟩ | ⟨top, i, hi, -⟩)
      · exact ha.not_ge h.2
      · exact ha.not_ge (hi ▸ (portPlace_mem i (s := 1 / 2) (by norm_num)).2)
    · simp [z, y, hε]
    · simp [z, y, hε]
  rw [prod_eq φ γ hε hf hΓ false (y := z false false) (y' := z true false) (hg false false)
    (hg true false), prod_eq φ γ hε hf hΓ true (y := z false true) (y' := z true true)
    (hg false true) (hg true true), h₀, h₁]

end MappedGraph

namespace GGraph

variable {P : GGraph X x} {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c))

/-- **The law of the degrees.**  Along a track of a coupon the product of the degrees of the arcs on
the bottom base, from left to right and inverted for the arcs that run into the coupon, is that of
the degrees of the arcs on the top base, inverted for the arcs that run out of it. -/
theorem prod_degree_leg :
    (List.ofFn fun i => if ((P.graph.legs c false).get i).2 = false then
      (degree φ (leg γ false i))⁻¹ else degree φ (leg γ false i)).prod =
    (List.ofFn fun i => if ((P.graph.legs c true).get i).2 = true then
      (degree φ (leg γ true i))⁻¹ else degree φ (leg γ true i)).prod := by
  obtain ⟨f, hf⟩ := P.mapClass.exists_rep
  exact MappedGraph.prod_degree_leg φ
    (P := { toGGraph := P, map := f.1, map_basepoint := f.2, mk_map := hf }) γ

end GGraph

section Base

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

theorem tensorObj_mem (S : BraidedGCrossed k G C) : ∀ {n : ℕ} {g : Fin n → G} {Y : Fin n → C},
    (∀ i, S.grading.component (g i) (Y i)) →
      S.grading.component (List.ofFn g).prod (tensorObj Y)
  | 0, _, _, _ => by
    rw [List.ofFn_zero, List.prod_nil]
    exact S.grading.unit_mem
  | _ + 1, _, _, h => by
    rw [List.ofFn_succ, List.prod_cons]
    exact S.grading.tensor_mem (h 0) (tensorObj_mem S fun i => h i.succ)

variable [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ} {P : GGraph X x} {p : P.Point}
  {c : Fin P.graph.coupons}

theorem Precolouring.base_mem (u : Precolouring S φ P)
    (hS : ∀ g X, S.grading.component g X → S.grading.component g⁻¹ (Xᘁ : C))
    (γ : P.Track p (.inr c)) (top : Bool) :
    S.grading.component (List.ofFn fun i => if ((P.graph.legs c top).get i).2 = top then
      (GGraph.degree φ (GGraph.leg γ top i))⁻¹ else GGraph.degree φ (GGraph.leg γ top i)).prod
        (u.base γ top) :=
  tensorObj_mem S fun i => by
    have h := u.colour_mem (GGraph.leg γ top i)
    split_ifs with he
    · rw [he, bne_self_eq_false]
      exact hS _ _ h
    · rw [bne_iff_ne.2 he]
      exact h

/-- The products of the colours of the arcs on the two bases of a coupon have the same degree. -/
theorem Precolouring.exists_base_mem (u : Precolouring S φ P)
    (hS : ∀ g X, S.grading.component g X → S.grading.component g⁻¹ (Xᘁ : C))
    (γ : P.Track p (.inr c)) : ∃ g, ∀ top, S.grading.component g (u.base γ top) :=
  ⟨_, fun | true => u.base_mem hS γ true
          | false => GGraph.prod_degree_leg φ γ ▸ u.base_mem hS γ false⟩

end Base

end FurtherTheory.GraphHQFT
