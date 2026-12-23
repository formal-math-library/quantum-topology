/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.Frontier
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Half
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMultiples

/-!
# The boundary of a closed upright graph is not simply connected

In an upright graph none of whose arcs is cut one can go upwards for ever, along coupons and arcs
in turn.  As there are finitely many coupons, this gives a loop on the boundary of the thickened
graph, and the level, taken round a circle, shows that it is not contractible.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.nontrivial_fundamentalGroup`
-/

open Set RibbonGraphB unitInterval
open HQFTExterior (couponOuter arcOuter portPlace_mem_Ioo)
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open FurtherTheory.GraphHQFT (IsThick within)

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-! ### Paths that rise in a circle -/

section Rise

variable {X : Type*} [TopologicalSpace X] {ℓ : C(X, AddCircle (1 : ℝ))}

variable (ℓ) in
/-- There is a path from `x` to `y` along which the value of `ℓ` runs by `k` in the positive
direction. -/
def Climbs (x y : X) (k : ℝ) : Prop :=
  ∃ (γ : Path x y) (L : Path (0 : ℝ) k), ∀ t, ℓ (γ t) = ℓ x + (L t : AddCircle (1 : ℝ))

theorem Climbs.joined {x y : X} {k : ℝ} (h : Climbs ℓ x y k) : Joined x y :=
  ⟨h.choose⟩

theorem Climbs.refl (x : X) : Climbs ℓ x x 0 :=
  ⟨Path.refl x, Path.refl 0, fun t => by simp⟩

theorem Climbs.trans {x y z : X} {k k' : ℝ} (h : Climbs ℓ x y k) (h' : Climbs ℓ y z k') :
    Climbs ℓ x z (k + k') := by
  obtain ⟨γ, L, hL⟩ := h
  obtain ⟨γ', L', hL'⟩ := h'
  have hy : ℓ y = ℓ x + (k : AddCircle (1 : ℝ)) := by simpa using hL 1
  refine ⟨γ.trans γ', L.trans ((L'.map (continuous_const_add k)).cast (add_zero k).symm rfl),
    fun t => ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hL _
  · rw [hL', hy]
    simp [add_assoc]

/-- A loop along which the value runs round the circle is not contractible. -/
theorem Climbs.nontrivial {x : X} {k : ℝ} (h : Climbs ℓ x x k) (hk : k ≠ 0) :
    Nontrivial (FundamentalGroup X x) := by
  obtain ⟨γ, L, hL⟩ := h
  refine ⟨⟨FundamentalGroup.fromPath ⟦γ⟧, 1, fun he => ?_⟩⟩
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (ℓ x)
  have hom : (γ.map ℓ.continuous).toContinuousMap.HomotopicRel
      ((Path.refl x).map ℓ.continuous).toContinuousMap {0, 1} :=
    (Quotient.exact he).map ℓ
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have h₀ : (γ.map ℓ.continuous).toContinuousMap 0 = ((r : ℝ) : AddCircle (1 : ℝ)) := by
    simpa using hr.symm
  have h₁ : ((Path.refl x).map ℓ.continuous).toContinuousMap 0 =
      ((r : ℝ) : AddCircle (1 : ℝ)) := by
    simpa using hr.symm
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hom r h₀ h₁
  have e₀ : (fun t => r + L t) = cov.liftPath _ r h₀ :=
    (cov.eq_liftPath_iff h₀).2 ⟨by fun_prop, funext fun t => by
      simpa [hr] using (hL t).symm, by simp⟩
  have e₁ : (fun _ => r) = cov.liftPath _ r h₁ :=
    (cov.eq_liftPath_iff h₁).2 ⟨by fun_prop, funext fun t => by simpa using hr, rfl⟩
  rw [← e₀, ← e₁] at key
  simp at key
  exact hk key

end Rise

/-- In a convex set of places the straight path between two points climbs half the difference of
their heights, if the level is half the height up to a constant. -/
theorem climbs_of_convex {X : Type*} [TopologicalSpace X] (ℓ : C(X, AddCircle (1 : ℝ)))
    {K : Set (ℝ × ℝ × ℝ)} (hK : Convex ℝ K) (f : C(K, X)) (r : ℝ)
    (hf : ∀ p : K, ℓ (f p) = ((r + p.1.2.1 / 2 : ℝ) : AddCircle (1 : ℝ))) (p q : K) :
    Climbs ℓ (f p) (f q) ((q.1.2.1 - p.1.2.1) / 2) := by
  have hmem : ∀ t : I, AffineMap.lineMap p.1 q.1 (t : ℝ) ∈ K := fun t =>
    hK.lineMap_mem p.2 q.2 t.2
  let γ : Path p q :=
    { toFun := fun t => ⟨AffineMap.lineMap p.1 q.1 (t : ℝ), hmem t⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact AffineMap.lineMap_continuous.comp continuous_subtype_val
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let L : Path (0 : ℝ) ((q.1.2.1 - p.1.2.1) / 2) :=
    { toFun := fun t => (t : ℝ) * ((q.1.2.1 - p.1.2.1) / 2)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  refine ⟨γ.map f.continuous, L, fun t => ?_⟩
  change ℓ (f (γ t)) = ℓ (f p) + ((t : ℝ) * ((q.1.2.1 - p.1.2.1) / 2) : ℝ)
  rw [hf, hf, ← AddCircle.coe_add]
  congr 1
  change r + (AffineMap.lineMap p.1 q.1 (t : ℝ)).2.1 / 2 = _
  simp only [AffineMap.lineMap_apply_module', Prod.snd_add, Prod.fst_add, Prod.smul_snd,
    Prod.smul_fst, Prod.snd_sub, Prod.fst_sub, smul_eq_mul]
  ring

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-- Where an arc meets a coupon, their levels agree in the circle. -/
theorem level_eq_of_eq {a : Γ.Arc} {e : Bool} {c : Fin Γ.coupons} {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ box) (hq : q ∈ box) (h : Γ.arc a e p = Γ.coupon c q) :
    ((1 / 2 + p.2.1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((0 + q.2.1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨e', he, hpe, rfl⟩ := Γ.exists_foot_of_eq hp hq h
  obtain ⟨δ, hδ, H⟩ := Γ.arc_foot a e'
  have key := H p.1 hp.1 p.2.2 hp.2.2 0 (by simpa using hδ)
  rw [add_zero, ← hpe, mul_zero, add_zero, he] at key
  have hy : (portPlace (Γ.size (Γ.foot a e').1) (Γ.foot a e').2 p.1, level e', p.2.2) ∈ box :=
    ⟨Ioo_subset_Icc_self (portPlace_mem_Ioo _ hp.1), by cases e' <;> simp [level], hp.2.2⟩
  rw [hpe, Γ.injOn_coupon _ hq hy (h.symm.trans key)]
  cases e'
  · norm_num [level]
  · norm_num [level]

/-- **The level** of a closed graph as a map to the circle: on coupons it runs over the first half
of the circle and on arcs over the second. -/
theorem exists_level (h : Γ.cut = ∅) : ∃ ℓ : C(Γ.body, AddCircle (1 : ℝ)),
    (∀ (x : Γ.body) (c : Fin Γ.coupons), ∀ p ∈ box, x.1 = Γ.coupon c p →
      ℓ x = ((0 + p.2.1 / 2 : ℝ) : AddCircle (1 : ℝ))) ∧
    ∀ (x : Γ.body) (a : Γ.Arc) (e : Bool), ∀ p ∈ box, x.1 = Γ.arc a e p →
      ℓ x = ((1 / 2 + p.2.1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  have harc : ∀ a e, Γ.arc a e = Γ.arc a false := fun a e => by
    cases e
    · rfl
    · exact (Γ.arc_eq a (by simp [h])).symm
  let f : Fin Γ.coupons ⊕ Γ.Arc → box → W.W :=
    Sum.elim (fun c p => Γ.coupon c p) fun a p => Γ.arc a false p
  have hf : ∀ i, Continuous (f i) := by
    rintro (c | a)
    · obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon c)
      exact (C.continuousOn.mono fun y hy => ⟨C.box_subset hy, box_subset_within _ hy⟩).domRestrict
    · obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_arc a false)
      exact (C.continuousOn.mono fun y hy => ⟨C.box_subset hy, box_subset_within _ hy⟩).domRestrict
  have hb : ∀ i p, f i p ∈ Γ.body := by
    rintro (c | a) p
    · exact Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ p.2⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨a, false, mem_image_of_mem _ p.2⟩)
  let φ : C(Σ _ : Fin Γ.coupons ⊕ Γ.Arc, box, Γ.body) :=
    ⟨fun k => ⟨f k.1 k.2, hb k.1 k.2⟩, continuous_sigma fun i => (hf i).subtype_mk _⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨x, hx | hx⟩
    · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact ⟨⟨.inl c, p, hp⟩, rfl⟩
    · obtain ⟨a, e, p, hp, rfl⟩ := mem_iUnion₂.1 hx
      exact ⟨⟨.inr a, p, hp⟩, Subtype.ext (congrFun (harc a e) p).symm⟩
  have : CompactSpace box := isCompact_iff_compactSpace.1 isCompact_box
  have hq : Topology.IsQuotientMap φ := φ.continuous.isClosedMap.isQuotientMap φ.continuous hsurj
  let lev : Fin Γ.coupons ⊕ Γ.Arc → box → AddCircle (1 : ℝ) := fun i p =>
    ((Sum.elim (fun _ => 0) (fun _ => 1 / 2) i + p.1.2.1 / 2 : ℝ) : AddCircle (1 : ℝ))
  have hlev : ∀ i j p q, f i p = f j q → lev i p = lev j q := by
    rintro (c | a) (c' | a') p q hpq
    · obtain rfl : c = c' := by
        by_contra hne
        exact (Γ.coupon_disjoint c c' hne).ne_of_mem (mem_image_of_mem _ p.2)
          (mem_image_of_mem _ q.2) hpq
      rw [Subtype.ext (Γ.injOn_coupon c p.2 q.2 hpq)]
    · exact (Γ.level_eq_of_eq q.2 p.2 hpq.symm).symm
    · exact Γ.level_eq_of_eq p.2 q.2 hpq
    · obtain rfl : a = a' := by
        by_contra hne
        exact (Γ.arc_disjoint a a' false false hne).ne_of_mem (mem_image_of_mem _ p.2)
          (mem_image_of_mem _ q.2) hpq
      rw [Subtype.ext (Γ.injOn_arc a false p.2 q.2 hpq)]
  let g : C(Σ _ : Fin Γ.coupons ⊕ Γ.Arc, box, AddCircle (1 : ℝ)) :=
    ⟨fun k => lev k.1 k.2, continuous_sigma fun i => by fun_prop⟩
  have hg : Function.FactorsThrough g φ := fun k k' hk =>
    hlev _ _ _ _ (congrArg Subtype.val hk)
  have key : ∀ k, hq.lift g hg (φ k) = g k := fun k =>
    congrArg (fun u => u k) (hq.lift_comp g hg)
  refine ⟨hq.lift g hg, fun x c p hp hx => ?_, fun x a e p hp hx => ?_⟩
  · exact (congrArg _ (Subtype.ext hx : x = φ ⟨.inl c, p, hp⟩)).trans (key _)
  · exact (congrArg _ (Subtype.ext (hx.trans (congrFun (harc a e) p)) :
      x = φ ⟨.inr a, p, hp⟩)).trans (key _)

/-! ### The front -/

/-- The places on the front of a box. -/
def frontFace : Set (ℝ × ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc 0 1 ×ˢ {1}

theorem convex_frontFace : Convex ℝ frontFace :=
  (convex_Icc 0 1).prod ((convex_Icc 0 1).prod (convex_singleton 1))

theorem frontFace_subset : frontFace ⊆ arcOuter := fun p hp => by
  have h : p.2.2 = 1 := hp.2.2
  exact ⟨⟨hp.1, hp.2.1, by norm_num [h]⟩, Or.inr (Or.inr (Or.inr h))⟩

theorem arcOuter_subset (n : ℕ) : arcOuter ⊆ couponOuter n := fun p hp =>
  ⟨hp.1, by rcases hp.2 with h | h | h | h <;> simp [h]⟩

theorem mem_frontFace {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : (p.1, p.2.1, (1 : ℝ)) ∈ frontFace :=
  ⟨hp.1, hp.2.1, rfl⟩

/-- Points of a convex part of a set are joined in the set. -/
theorem joinedIn_of_convex {C K : Set (ℝ × ℝ × ℝ)} (hC : Convex ℝ C) (h : C ⊆ K)
    {p q : ℝ × ℝ × ℝ} (hp : p ∈ C) (hq : q ∈ C) : JoinedIn K p q :=
  JoinedIn.of_segment_subset ((hC.segment_subset hp hq).trans h)

/-- A point over which the box is in the set is joined to the front. -/
theorem joinedIn_front {K : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : ∀ z ∈ Icc (-1 : ℝ) 1, (p.1, p.2.1, z) ∈ K) : JoinedIn K p (p.1, p.2.1, 1) := by
  refine joinedIn_of_convex (C := {p.1} ×ˢ {p.2.1} ×ˢ Icc (-1) 1)
    ((convex_singleton _).prod ((convex_singleton _).prod (convex_Icc _ _))) ?_
    ⟨rfl, rfl, hp.2.2⟩ ⟨rfl, rfl, by norm_num⟩
  rintro ⟨s, t, z⟩ ⟨rfl, rfl, hz⟩
  exact h z hz

/-- The long sides of an arc are joined to the front. -/
theorem exists_joinedIn_arcOuter {p : ℝ × ℝ × ℝ} (hp : p ∈ arcOuter) :
    ∃ q ∈ frontFace, JoinedIn arcOuter p q := by
  have hside : ∀ q ∈ box, q.1 = 0 ∨ q.1 = 1 → JoinedIn arcOuter q (q.1, q.2.1, 1) :=
    fun q hq hs => joinedIn_front hq fun z hz => ⟨⟨hq.1, hq.2.1, hz⟩, by
      rcases hs with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)⟩
  rcases hp.2 with h | h | h | h
  · exact ⟨(p.1, p.2.1, 1), mem_frontFace hp.1, hside p hp.1 (Or.inl h)⟩
  · exact ⟨(p.1, p.2.1, 1), mem_frontFace hp.1, hside p hp.1 (Or.inr h)⟩
  · have hq : ((0 : ℝ), p.2.1, (-1 : ℝ)) ∈ box :=
      ⟨left_mem_Icc.2 zero_le_one, hp.1.2.1, left_mem_Icc.2 (by norm_num)⟩
    refine ⟨(0, p.2.1, 1), mem_frontFace hq, JoinedIn.trans ?_ (hside _ hq (Or.inl rfl))⟩
    refine joinedIn_of_convex (C := Icc 0 1 ×ˢ {p.2.1} ×ˢ {-1})
      ((convex_Icc _ _).prod ((convex_singleton _).prod (convex_singleton _))) ?_
      ⟨hp.1.1, rfl, h⟩ ⟨hq.1, rfl, rfl⟩
    rintro ⟨s, t, z⟩ ⟨hs, rfl, rfl⟩
    exact ⟨⟨hs, hp.1.2.1, hq.2.2⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨p, ⟨hp.1.1, hp.1.2.1, h⟩, JoinedIn.refl hp⟩

/-- The outer sides of a coupon are joined to the front. -/
theorem exists_joinedIn_couponOuter {n : ℕ} {p : ℝ × ℝ × ℝ} (hp : p ∈ couponOuter n) :
    ∃ q ∈ frontFace, JoinedIn (couponOuter n) p q := by
  by_cases h : p ∈ arcOuter
  · obtain ⟨q, hq, hpq⟩ := exists_joinedIn_arcOuter h
    exact ⟨q, hq, hpq.mono (arcOuter_subset n)⟩
  · have h' : (p.2.1 = 0 ∨ p.2.1 = 1) ∧
        ∀ i : Fin n, p.1 ∉ Ioo (portPlace n i 0) (portPlace n i 1) := by
      rcases hp.2 with e | e | e | e | e
      · exact absurd ⟨hp.1, Or.inl e⟩ h
      · exact absurd ⟨hp.1, Or.inr (Or.inl e)⟩ h
      · exact absurd ⟨hp.1, Or.inr (Or.inr (Or.inl e))⟩ h
      · exact absurd ⟨hp.1, Or.inr (Or.inr (Or.inr e))⟩ h
      · exact e
    exact ⟨(p.1, p.2.1, 1), mem_frontFace hp.1, joinedIn_front hp.1 fun z hz =>
      ⟨⟨hp.1.1, hp.1.2.1, hz⟩, Or.inr (Or.inr (Or.inr (Or.inr h')))⟩⟩

/-! ### The loop -/

/-- The point of the boundary of the thickened graph at a place on the front of a coupon. -/
def couponFront (c : Fin Γ.coupons) : C(frontFace, ↥(Γ.body ∩ Γ.exterior)) where
  toFun p := ⟨Γ.coupon c p, Γ.body_inter_exterior ▸ Or.inl (mem_iUnion.2
    ⟨c, mem_image_of_mem _ (arcOuter_subset _ (frontFace_subset p.2))⟩)⟩
  continuous_toFun := by
    obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon c)
    exact ((C.continuousOn.mono fun y hy => ⟨C.box_subset (frontFace_subset hy).1,
      box_subset_within _ (frontFace_subset hy).1⟩).domRestrict).subtype_mk _

/-- The point of the boundary of the thickened graph at a place on the front of an arc. -/
def arcFront (a : Γ.Arc) : C(frontFace, ↥(Γ.body ∩ Γ.exterior)) where
  toFun p := ⟨Γ.arc a false p, Γ.body_inter_exterior ▸ Or.inr (mem_iUnion₂.2
    ⟨a, false, mem_image_of_mem _ (frontFace_subset p.2)⟩)⟩
  continuous_toFun := by
    obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_arc a false)
    exact ((C.continuousOn.mono fun y hy => ⟨C.box_subset (frontFace_subset hy).1,
      box_subset_within _ (frontFace_subset hy).1⟩).domRestrict).subtype_mk _

/-- The middle of the lower edge of the front. -/
def lowPlace : frontFace :=
  ⟨(1 / 2, 0, 1), ⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- The middle of the upper edge of the front. -/
def highPlace : frontFace :=
  ⟨(1 / 2, 1, 1), ⟨by norm_num, by norm_num⟩, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- The place on the front of a coupon at which an arc is attached. -/
def footPlace (a : Γ.Arc) (e : Bool) : frontFace :=
  ⟨(portPlace (Γ.size (Γ.foot a e).1) (Γ.foot a e).2 (1 / 2), level e, 1),
    Ioo_subset_Icc_self (portPlace_mem_Ioo _ ⟨by norm_num, by norm_num⟩),
    by cases e <;> simp [level], rfl⟩

/-- The front of an arc ends on those of the coupons. -/
theorem arcFront_eq (h : Γ.cut = ∅) (a : Γ.Arc) :
    Γ.arcFront a lowPlace = Γ.couponFront (Γ.foot a true).1 (Γ.footPlace a true) ∧
      Γ.arcFront a highPlace = Γ.couponFront (Γ.foot a false).1 (Γ.footPlace a false) := by
  have key : ∀ e, Γ.arc a e (1 / 2, level (!e), 1) = Γ.coupon (Γ.foot a e).1 (Γ.footPlace a e) := by
    intro e
    obtain ⟨δ, hδ, H⟩ := Γ.arc_foot a e
    have key := H (1 / 2) ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, le_rfl⟩ 0 (by simpa using hδ)
    rwa [mul_zero, add_zero, add_zero] at key
  have ha : Γ.arc a false = Γ.arc a true := Γ.arc_eq a (by simp [h])
  exact ⟨Subtype.ext ((congrFun ha _).trans (key true)), Subtype.ext (key false)⟩

/-- Along an arc one climbs once round the circle, from the coupon at its end to that at its
start. -/
theorem climbs_arc (h : Γ.cut = ∅) {ℓ : C(↥(Γ.body ∩ Γ.exterior), AddCircle (1 : ℝ))}
    (hc : ∀ c p, ℓ (Γ.couponFront c p) = ((0 + p.1.2.1 / 2 : ℝ) : AddCircle (1 : ℝ)))
    (ha : ∀ a p, ℓ (Γ.arcFront a p) = ((1 / 2 + p.1.2.1 / 2 : ℝ) : AddCircle (1 : ℝ)))
    (a : Γ.Arc) :
    Climbs ℓ (Γ.couponFront (Γ.foot a true).1 lowPlace)
      (Γ.couponFront (Γ.foot a false).1 lowPlace) 1 := by
  have h₁ := climbs_of_convex ℓ convex_frontFace _ 0 (hc (Γ.foot a true).1) lowPlace
    (Γ.footPlace a true)
  have h₂ := climbs_of_convex ℓ convex_frontFace _ (1 / 2) (ha a) lowPlace highPlace
  have h₃ := climbs_of_convex ℓ convex_frontFace _ 0 (hc (Γ.foot a false).1)
    (Γ.footPlace a false) lowPlace
  rw [(Γ.arcFront_eq h a).1, (Γ.arcFront_eq h a).2] at h₂
  have h₄ := (h₁.trans h₂).trans h₃
  norm_num [lowPlace, highPlace, footPlace, level] at h₄
  exact h₄

/-- Every point of the boundary of the thickened graph is joined to the front of a coupon. -/
theorem exists_joined_couponFront (h : Γ.cut = ∅) (q : ↥(Γ.body ∩ Γ.exterior)) :
    ∃ c, Joined q (Γ.couponFront c lowPlace) := by
  have hfront : ∀ c p, Joined (Γ.couponFront c p) (Γ.couponFront c lowPlace) := fun c p =>
    ((joinedIn_iff_joined p.2 lowPlace.2).1 (joinedIn_of_convex convex_frontFace subset_rfl p.2
      lowPlace.2)).map (Γ.couponFront c).continuous
  obtain ⟨q, hq⟩ := q
  rcases (Γ.body_inter_exterior ▸ hq : q ∈ (⋃ c, Γ.coupon c '' couponOuter (Γ.size c)) ∪
    ⋃ a, ⋃ e, Γ.arc a e '' arcOuter) with hq' | hq'
  · obtain ⟨c, y, hy, rfl⟩ := mem_iUnion.1 hq'
    obtain ⟨p, hp, hyp⟩ := exists_joinedIn_couponOuter hy
    obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon c)
    have hj := (hyp.map_continuousOn (C.continuousOn.mono fun y hy =>
      ⟨C.box_subset hy.1, box_subset_within _ hy.1⟩)).mono
      (show Γ.coupon c '' couponOuter (Γ.size c) ⊆ Γ.body ∩ Γ.exterior from
        Γ.body_inter_exterior ▸ fun x hx => Or.inl (mem_iUnion.2 ⟨c, hx⟩))
    exact ⟨c, ((joinedIn_iff_joined hq (Γ.couponFront c ⟨p, hp⟩).2).1 hj).trans (hfront c _)⟩
  · obtain ⟨a, e, y, hy, rfl⟩ := mem_iUnion₂.1 hq'
    have hae : Γ.arc a e = Γ.arc a false := by
      cases e
      · rfl
      · exact (Γ.arc_eq a (by simp [h])).symm
    obtain ⟨p, hp, hyp⟩ := exists_joinedIn_arcOuter hy
    obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_arc a e)
    have hj := (hyp.map_continuousOn (C.continuousOn.mono fun y hy =>
      ⟨C.box_subset hy.1, box_subset_within _ hy.1⟩)).mono
      (show Γ.arc a e '' arcOuter ⊆ Γ.body ∩ Γ.exterior from
        Γ.body_inter_exterior ▸ fun x hx => Or.inr (mem_iUnion₂.2 ⟨a, e, hx⟩))
    have hp' : Γ.arc a e p = Γ.arcFront a ⟨p, hp⟩ := congrFun hae p
    rw [hp'] at hj
    refine ⟨(Γ.foot a false).1, ((joinedIn_iff_joined hq (Γ.arcFront a ⟨p, hp⟩).2).1 hj).trans
      (Joined.trans ?_ (hfront _ (Γ.footPlace a false)))⟩
    rw [← (Γ.arcFront_eq h a).2]
    exact ((joinedIn_iff_joined hp highPlace.2).1 (joinedIn_of_convex convex_frontFace subset_rfl hp
      highPlace.2)).map (Γ.arcFront a).continuous

/-- **The boundary of a thickened closed graph is not simply connected**, at any of its points. -/
theorem nontrivial_fundamentalGroup (h : Γ.cut = ∅) (q : ↥(Γ.body ∩ Γ.exterior)) :
    Nontrivial (FundamentalGroup ↥(Γ.body ∩ Γ.exterior) q) := by
  obtain ⟨ℓ₀, hc₀, ha₀⟩ := Γ.exists_level h
  let ℓ : C(↥(Γ.body ∩ Γ.exterior), AddCircle (1 : ℝ)) :=
    ℓ₀.comp ⟨inclusion inter_subset_left, continuous_inclusion _⟩
  have hc : ∀ c p, ℓ (Γ.couponFront c p) = ((0 + p.1.2.1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
    fun c p => hc₀ _ c p (frontFace_subset p.2).1 rfl
  have ha : ∀ a p, ℓ (Γ.arcFront a p) = ((1 / 2 + p.1.2.1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
    fun a p => ha₀ _ a false p (frontFace_subset p.2).1 rfl
  have hnext : ∀ c, ∃ c', Climbs ℓ (Γ.couponFront c lowPlace) (Γ.couponFront c' lowPlace) 1 := by
    intro c
    obtain ⟨a, ha'⟩ := Γ.exists_foot_eq ⟨c, 0, Γ.size_pos c⟩ true
    have := Γ.climbs_arc h hc ha a
    rw [ha'] at this
    exact ⟨_, this⟩
  choose next hnext using hnext
  have hiter : ∀ (n : ℕ) (c : Fin Γ.coupons),
      Climbs ℓ (Γ.couponFront c lowPlace) (Γ.couponFront (next^[n] c) lowPlace) n := by
    intro n
    induction n with
    | zero => exact fun c => by simpa using Climbs.refl (ℓ := ℓ) _
    | succ n ih =>
      intro c
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      exact (ih c).trans (hnext _)
  obtain ⟨c, hqc⟩ := Γ.exists_joined_couponFront h q
  obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => next^[n] c
  wlog hlt : m < n generalizing m n
  · exact this n m hmn.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)
  have hloop := hiter (n - m) (next^[m] c)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, ← he] at hloop
  have := hloop.nontrivial (by simpa using Nat.sub_ne_zero_of_lt hlt)
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (hqc.trans (hiter m c).joined).somePath).toEquiv.nontrivial

end CutGraph

end FurtherTheorems.GraphHQFT

end
