/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ArcPart

/-!
# Ribbon graphs with a divided arc

An arc of a ribbon graph is divided in two parts by a small coupon in its middle.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.divide`: the graph with this coupon.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_arc_divide`: its arcs run along those of the old one.
* `FurtherTheory.GraphHQFT.RibbonGraph.arc_subset_divide`: with the new coupon they make up the old
  arcs.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2}

namespace RibbonGraph

variable (Γ : RibbonGraph W) (r : Fin Γ.arcs)

/-- The arc with the end `a` when the arc `r` is divided and `none` is its upper part. -/
def divided (a : Fin Γ.arcs × Bool) : Option (Fin Γ.arcs) :=
  if a = (r, true) then none else some a.1

/-- The ends of arcs on the bases of the coupons when a coupon divides the arc `r`. -/
def dividedLegs (u : Bool) : Option (Fin Γ.coupons) → Bool → List (Option (Fin Γ.arcs) × Bool)
  | none, top => [(if top = u then some r else none, top == u)]
  | some c, top => (Γ.legs c top).map fun a => (Γ.divided r a, a.2)

/-- The place of an arc on the arc of the old graph. -/
def dividedPlace (w : ℝ) (o : Option (Fin Γ.arcs)) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  if o.getD r = r then part w o.isNone else id

variable {Γ r}

theorem divided_eq_iff {a : Fin Γ.arcs × Bool} {o : Option (Fin Γ.arcs)} :
    Γ.divided r a = o ↔ o.getD r = a.1 ∧ (a.1 = r → a.2 = o.isNone) := by
  obtain ⟨r', e⟩ := a
  unfold divided
  by_cases hr : r' = r
  · subst hr
    cases e <;> cases o <;> simp [eq_comm]
  · have hr' : r ≠ r' := Ne.symm hr
    cases o <;> simp [hr, hr', eq_comm]

theorem mem_dividedLegs_some {u : Bool} {c : Fin Γ.coupons} {top e : Bool}
    {o : Option (Fin Γ.arcs)} : (o, e) ∈ Γ.dividedLegs r u (some c) top ↔
      (o.getD r, e) ∈ Γ.legs c top ∧ (o.getD r = r → e = o.isNone) := by
  simp only [dividedLegs, List.mem_map, Prod.mk.injEq, divided_eq_iff]
  constructor
  · rintro ⟨⟨r', e⟩, hm, ⟨h₁, h₂⟩, rfl⟩
    rw [h₁]
    exact ⟨hm, h₂⟩
  · exact fun ⟨hm, h⟩ => ⟨_, hm, ⟨rfl, h⟩, rfl⟩

theorem mem_dividedLegs_none {u top e : Bool} {o : Option (Fin Γ.arcs)} :
    (o, e) ∈ Γ.dividedLegs r u none top ↔ o.getD r = r ∧ e = !o.isNone ∧ o.isNone = (top != u) := by
  cases top <;> cases u <;> cases o <;> cases e <;> simp [dividedLegs]

/-- The free ends are the old ones. -/
theorem forall_notMem_dividedLegs_iff {u e : Bool} {o : Option (Fin Γ.arcs)} :
    (∀ c top, (o, e) ∉ Γ.dividedLegs r u c top) ↔
      (o.getD r = r → e = o.isNone) ∧ ∀ c top, (o.getD r, e) ∉ Γ.legs c top := by
  rw [Option.forall]
  simp only [mem_dividedLegs_none, mem_dividedLegs_some]
  constructor
  · rintro ⟨h₁, h₂⟩
    have h : o.getD r = r → e = o.isNone := fun hr => by
      by_contra he
      have h₃ := h₁ (o.isNone != u)
      simp only [hr, true_and, not_and] at h₃
      exact h₃ (by cases e <;> cases o <;> simp at he ⊢) (by cases u <;> cases o <;> rfl)
    exact ⟨h, fun c top hm => h₂ c top ⟨hm, h⟩⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun top => ?_, fun c top h => h₂ c top h.1⟩
    rintro ⟨hr, he, -⟩
    have := h₁ hr
    cases e <;> cases o <;> simp at he this

theorem mapsTo_dividedPlace {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) (o : Option (Fin Γ.arcs)) :
    MapsTo (Γ.dividedPlace r w o) box box := by
  unfold dividedPlace
  split_ifs
  exacts [mapsTo_part hw _, mapsTo_id _]

theorem dividedPlace_eq {w : ℝ} {o : Option (Fin Γ.arcs)} (h : o.getD r = r) :
    Γ.dividedPlace r w o = part w o.isNone :=
  if_pos h

/-- A free end, or one on an old coupon, is kept with its surroundings. -/
theorem dividedPlace_of_le {w : ℝ} {o : Option (Fin Γ.arcs)} {e : Bool}
    (h : o.getD r = r → e = o.isNone) {p : ℝ × ℝ × ℝ} (hp : fromEnd e p.2.1 ≤ 1 / 10) :
    Γ.dividedPlace r w o p = p := by
  unfold dividedPlace
  split_ifs with hr
  · exact part_of_le (h hr ▸ hp)
  · rfl

theorem dividedPlace_eq_level {w : ℝ} {o : Option (Fin Γ.arcs)} {e : Bool} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ box) (h : (Γ.dividedPlace r w o p).2.1 = level e) :
    p.2.1 = level e ∧ (o.getD r = r → e = o.isNone) := by
  unfold dividedPlace at h
  split_ifs at h with hr
  · obtain ⟨h, h'⟩ := (part_eq_level_iff ((fromEnd_mem hp.2.1).2.trans_lt (by norm_num))).1 h
    exact ⟨h', fun _ => h⟩
  · exact ⟨h, fun h => absurd h hr⟩

theorem mem_map_symm {n : ℕ} {l : List (Option (Fin n) × Bool)} {o : Option (Fin n)} {e : Bool} :
    (finSuccEquivLast.symm o, e) ∈ l.map (Prod.map finSuccEquivLast.symm id) ↔ (o, e) ∈ l :=
  List.mem_map_of_injective (a := (o, e))
    (finSuccEquivLast.symm.injective.prodMap Function.injective_id)

theorem forall_notMem_iff {u e : Bool} {o : Option (Fin Γ.arcs)} :
    (∀ c top, (finSuccEquivLast.symm o, e) ∉
      (Γ.dividedLegs r u (finSuccEquivLast c) top).map (Prod.map finSuccEquivLast.symm id)) ↔
      (o.getD r = r → e = o.isNone) ∧ ∀ c top, (o.getD r, e) ∉ Γ.legs c top := by
  simp only [mem_map_symm]
  exact (finSuccEquivLast.forall_congr_right
    (q := fun c => ∀ top, (o, e) ∉ Γ.dividedLegs r u c top)).trans forall_notMem_dividedLegs_iff

variable (Γ r) in
/-- The graph with a small coupon in the middle of the arc `r`. -/
def divide {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) (u : Bool) : RibbonGraph W where
  arcs := Γ.arcs + 1
  coupons := Γ.coupons + 1
  legs c top := (Γ.dividedLegs r u (finSuccEquivLast c) top).map (Prod.map finSuccEquivLast.symm id)
  arc a := Γ.arc ((finSuccEquivLast a).getD r) ∘ Γ.dividedPlace r w (finSuccEquivLast a)
  coupon c := (finSuccEquivLast c).elim (Γ.arc r ∘ plate w u) Γ.coupon
  isThick_arc a := by
    obtain ⟨o, rfl⟩ := finSuccEquivLast.symm.surjective a
    simp only [forall_notMem_iff, Equiv.apply_symm_apply]
    have h := Γ.isThick_arc (o.getD r)
    unfold dividedPlace
    split_ifs with hr
    · simpa [hr] using h.comp_part hw o.isNone
    · simpa [hr] using h
  isThick_coupon c := by
    obtain ⟨_ | c, rfl⟩ := finSuccEquivLast.symm.surjective c
    · simpa using (Γ.isThick_arc r).comp_plate hw u
    · simpa using Γ.isThick_coupon c
  arc_eq_coupon c := by
    obtain ⟨_ | c, rfl⟩ := finSuccEquivLast.symm.surjective c
    · rw [Equiv.apply_symm_apply]
      intro top i
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      refine ⟨1 / 2, by norm_num, fun s _ z _ t ht => ?_⟩
      have h := congrArg (Γ.arc r) (part_eq_plate w u top (s := s) (z := z) ht)
      cases top <;> cases u <;> simpa [dividedLegs, dividedPlace_eq] using h
    · rw [Equiv.apply_symm_apply]
      intro top
      have hl : (Γ.dividedLegs r u (some c) top).map (Prod.map finSuccEquivLast.symm id) =
          (Γ.legs c top).map fun a => (finSuccEquivLast.symm (Γ.divided r a), a.2) := List.map_map
      rw [hl]
      intro i
      obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon c top (i.cast (List.length_map _))
      refine ⟨min δ (1 / 10), by positivity, fun s hs z hz t ht => ?_⟩
      have h := H s hs z hz t (ht.trans_le (min_le_left _ _))
      set a := (Γ.legs c top).get (i.cast (List.length_map _))
      obtain ⟨h₁, h₂⟩ := divided_eq_iff (r := r) (a := a).1 rfl
      have h₃ : Γ.dividedPlace r w (Γ.divided r a) (s, level a.2 + t, z) =
          (s, level a.2 + t, z) := by
        refine dividedPlace_of_le (e := a.2) (fun h' => h₂ (h₁ ▸ h')) ?_
        obtain ⟨h₄, h₅⟩ := abs_lt.1 (ht.trans_le (min_le_right _ _))
        cases a.2 <;> simp only [fromEnd, level, if_true, Bool.false_eq_true, if_false] <;> linarith
      have hi : ((Γ.legs c top).map fun a => (finSuccEquivLast.symm (Γ.divided r a), a.2)).get i =
          (finSuccEquivLast.symm (Γ.divided r a), a.2) := by simp [a]
      simp only [hi, List.length_map, Equiv.apply_symm_apply, Function.comp, h₃, h₁]
      exact h
  coupon_disjoint c c' h := by
    have key : ∀ c, Disjoint ((Γ.arc r ∘ plate w u) '' box) (Γ.coupon c '' box) := fun c => by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
      obtain ⟨e, -, -, he⟩ := Γ.arc_coupon r c _ (mapsTo_plate hw u hp) q hq h.symm
      have h' := (plate_mem hw.1 u hp).2.1
      rw [he] at h'
      cases e <;> norm_num [level] at h'
    obtain ⟨_ | c, rfl⟩ := finSuccEquivLast.symm.surjective c <;>
      obtain ⟨_ | c', rfl⟩ := finSuccEquivLast.symm.surjective c' <;>
      simp only [Equiv.apply_symm_apply, Option.elim]
    exacts [absurd rfl h, key c', (key c).symm, Γ.coupon_disjoint _ _ fun h' => h (by rw [h'])]
  arc_disjoint a a' h := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h'⟩
    obtain ⟨o, rfl⟩ := finSuccEquivLast.symm.surjective a
    obtain ⟨o', rfl⟩ := finSuccEquivLast.symm.surjective a'
    simp only [Equiv.apply_symm_apply] at h'
    have hp' := mapsTo_dividedPlace (Γ := Γ) (r := r) hw o hp
    have hq' := mapsTo_dividedPlace (Γ := Γ) (r := r) hw o' hq
    by_cases ho : o.getD r = o'.getD r
    · obtain ⟨hr, hr', hn⟩ : o.getD r = r ∧ o'.getD r = r ∧ o'.isNone = !o.isNone := by
        cases o <;> cases o' <;> simp_all
      have h₁ := fromEnd_part_le w o.isNone hp
      have h₂ := fromEnd_part_le w o'.isNone hq
      rw [← dividedPlace_eq hr] at h₁
      rw [← dividedPlace_eq hr', (Γ.isThick_arc r).injOn_box hq' hp' (by simpa [hr, hr'] using h'),
        hn] at h₂
      cases h : o.isNone <;> simp only [fromEnd, h, if_true, Bool.false_eq_true, if_false,
        Bool.not_true, Bool.not_false] at h₁ h₂ <;> linarith
    · exact (Γ.arc_disjoint _ _ ho).ne_of_mem (mem_image_of_mem _ hp') (mem_image_of_mem _ hq')
        h'.symm
  arc_coupon a c p hp q hq h := by
    obtain ⟨o, rfl⟩ := finSuccEquivLast.symm.surjective a
    have hp' := mapsTo_dividedPlace (Γ := Γ) (r := r) hw o hp
    obtain ⟨_ | c, rfl⟩ := finSuccEquivLast.symm.surjective c <;>
      simp only [Equiv.apply_symm_apply, mem_map_symm] at h ⊢
    · have hr : o.getD r = r := by
        by_contra hr
        exact (Γ.arc_disjoint _ _ hr).ne_of_mem (mem_image_of_mem _ hp')
          (mem_image_of_mem _ (mapsTo_plate hw u hq)) h
      have h' := (Γ.isThick_arc r).injOn_box hp' (mapsTo_plate hw u hq) (by simpa [hr] using h)
      have h'' := (plate_mem hw.1 u hq).2.1
      rw [← h', dividedPlace_eq hr] at h''
      exact ⟨_, o.isNone != u, mem_dividedLegs_none.2 ⟨hr, rfl, by simp⟩,
        eq_level_of_part_mem hp h''⟩
    · obtain ⟨e, top, hm, he⟩ := Γ.arc_coupon _ c _ hp' q hq h
      obtain ⟨he, ho⟩ := dividedPlace_eq_level hp he
      exact ⟨e, top, mem_dividedLegs_some.2 ⟨hm, ho⟩, he⟩
  end_notMem a e he := by
    obtain ⟨o, rfl⟩ := finSuccEquivLast.symm.surjective a
    obtain ⟨ho, he⟩ := forall_notMem_iff.1 he
    rw [Equiv.apply_symm_apply, Function.comp_apply, dividedPlace_of_le ho
      ((fromEnd_eq_zero_iff.2 rfl).trans_le (by norm_num))]
    exact Γ.end_notMem _ e he

theorem exists_partHeight (e : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : fromEnd e t ≤ 29 / 60) : ∃ t' ∈ Icc (0 : ℝ) 1, partHeight e t' = t := by
  obtain ⟨x, hx, h'⟩ := intermediate_value_Icc zero_le_one contDiff_rise.continuous.continuousOn
    (by rw [rise_zero, rise_one]; exact ⟨(fromEnd_mem ht).1, h⟩ : fromEnd e t ∈ _)
  exact ⟨fromEnd e x, fromEnd_mem hx, by rw [partHeight, fromEnd_fromEnd, h', fromEnd_fromEnd]⟩

section Divide

variable {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) (u : Bool)

/-- The arcs of the new graph, with `none` for the upper part of the divided one. -/
def dividedArcs : Option (Fin Γ.arcs) ≃ Fin (Γ.divide r hw u).arcs :=
  finSuccEquivLast.symm

/-- The coupons of the new graph, with `none` for the new one. -/
def dividedCoupons : Option (Fin Γ.coupons) ≃ Fin (Γ.divide r hw u).coupons :=
  finSuccEquivLast.symm

theorem arc_divide (o : Option (Fin Γ.arcs)) : (Γ.divide r hw u).arc (dividedArcs hw u o) =
    Γ.arc (o.getD r) ∘ Γ.dividedPlace r w o :=
  congrArg (fun o : Option (Fin Γ.arcs) => Γ.arc (o.getD r) ∘ Γ.dividedPlace r w o)
    (finSuccEquivLast.apply_symm_apply o)

theorem coupon_divide (c : Option (Fin Γ.coupons)) :
    (Γ.divide r hw u).coupon (dividedCoupons hw u c) = c.elim (Γ.arc r ∘ plate w u) Γ.coupon :=
  congrArg (Option.elim · (Γ.arc r ∘ plate w u) Γ.coupon) (finSuccEquivLast.apply_symm_apply c)

theorem legs_divide (c : Option (Fin Γ.coupons)) (top : Bool) :
    (Γ.divide r hw u).legs (dividedCoupons hw u c) top =
      (Γ.dividedLegs r u c top).map (Prod.map (dividedArcs hw u) id) :=
  congrArg (fun c => (Γ.dividedLegs r u c top).map (Prod.map finSuccEquivLast.symm id))
    (finSuccEquivLast.apply_symm_apply c)

/-- The middle line of the arc consists of those of its parts and of the coupon. -/
theorem mem_divide {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Γ.arc r (1 / 2, t, 0) ∈
    (⋃ a, (Γ.divide r hw u).arc a '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) ∪
      (Γ.divide r hw u).coupon (dividedCoupons hw u none) '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) := by
  have key : ∀ o : Option (Fin Γ.arcs), o.getD r = r → fromEnd o.isNone t ≤ 29 / 60 →
      Γ.arc r (1 / 2, t, 0) ∈ ⋃ a, (Γ.divide r hw u).arc a '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) :=
    fun o hr h => by
      obtain ⟨t', ht', h'⟩ := exists_partHeight o.isNone ht h
      refine mem_iUnion.2 ⟨dividedArcs hw u o, (1 / 2, t', 0), ⟨rfl, ht', rfl⟩, ?_⟩
      rw [arc_divide, Function.comp_apply, dividedPlace_eq hr, hr]
      exact congrArg (Γ.arc r) (Prod.ext (by simp [part, reshape]) (Prod.ext h' rfl))
  rcases le_total t (29 / 60) with h | h
  · exact .inl (key (some r) rfl h)
  rcases le_total (31 / 60) t with h' | h'
  · exact .inl (key none rfl (by simp only [Option.isNone_none, fromEnd, if_true]; linarith))
  refine .inr ⟨(1 / 2, if u then 31 / 2 - 30 * t else 30 * t - 29 / 2, 0), ⟨rfl, ?_, rfl⟩, ?_⟩
  · split_ifs <;> constructor <;> linarith
  · rw [coupon_divide]
    exact congrArg (Γ.arc r) (by cases u <;> simp [plate, subBox] <;> constructor <;> ring)

/-- An arc that is not divided is kept. -/
theorem arc_divide_of_ne {o : Option (Fin Γ.arcs)} (hr : o.getD r ≠ r) :
    (Γ.divide r hw u).arc (dividedArcs hw u o) = Γ.arc (o.getD r) := by
  rw [arc_divide, dividedPlace, if_neg hr, Function.comp_id]

/-- The arcs run along those of the old graph. -/
theorem exists_arc_divide (o : Option (Fin Γ.arcs)) : ∃ h : ℝ → ℝ, StrictMonoOn h (Icc 0 1) ∧
    ∀ p ∈ box, h p.2.1 ∈ Icc (0 : ℝ) 1 ∧ ∃ v ∈ Ioc (0 : ℝ) 1,
      (Γ.divide r hw u).arc (dividedArcs hw u o) p =
        Γ.arc (o.getD r) (1 / 2 + v * (p.1 - 1 / 2), h p.2.1, p.2.2) := by
  by_cases hr : o.getD r = r
  · rw [arc_divide]
    refine ⟨partHeight o.isNone, (strictMono_partHeight _).strictMonoOn _, fun p hp =>
      ⟨(mapsTo_part hw o.isNone hp).2.1, _, partWidth_mem hw o.isNone p.2.1, ?_⟩⟩
    exact congrArg (Γ.arc _) (congrFun (dividedPlace_eq hr) p)
  · rw [arc_divide_of_ne hw u hr]
    exact ⟨id, strictMonoOn_id, fun p hp => ⟨hp.2.1, 1, by norm_num, by simp⟩⟩

/-- The arcs on the bases of the old coupons lie on those of the old graph. -/
theorem map_legs_divide (c : Fin Γ.coupons) (top : Bool) :
    ((Γ.divide r hw u).legs (dividedCoupons hw u (some c)) top).map
      (Prod.map (fun a => ((dividedArcs hw u).symm a).getD r) id) = Γ.legs c top := by
  have h : ∀ a : Fin Γ.arcs × Bool, (Γ.divided r a).getD r = a.1 := fun a =>
    (divided_eq_iff.1 rfl).1
  rw [legs_divide]
  simp [dividedLegs, Function.comp_def, h]

/-- The middle line of the new coupon runs along the divided arc. -/
theorem exists_coupon_divide {t z : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    ∃ t' ∈ Icc (0 : ℝ) 1, (Γ.divide r hw u).coupon (dividedCoupons hw u none) (1 / 2, t, z) =
      Γ.arc r (1 / 2, t', z) := by
  obtain ⟨-, h, h'⟩ := plate_mem hw.1 u (p := (1 / 2, t, z)) ⟨by norm_num, ht, hz⟩
  have h' : plate w u (1 / 2, t, z) = (1 / 2, (plate w u (1 / 2, t, z)).2.1, z) := by
    refine Prod.ext ?_ (Prod.ext rfl h')
    cases u <;> simp [plate, subBox] <;> ring
  refine ⟨(plate w u (1 / 2, t, z)).2.1, ⟨by linarith [h.1], by linarith [h.2]⟩, ?_⟩
  rw [coupon_divide]
  exact congrArg (Γ.arc r) h'

/-- The middle lines of the new arcs and of the new coupon make up those of the old arcs. -/
theorem arc_subset_divide (r' : Fin Γ.arcs) : Γ.arc r' '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) ⊆
    (⋃ a, (Γ.divide r hw u).arc a '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) ∪
      (Γ.divide r hw u).coupon (dividedCoupons hw u none) '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) := by
  rintro _ ⟨⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩
  by_cases hr : r' = r
  · subst hr
    exact mem_divide hw u ht
  · exact .inl (mem_iUnion.2 ⟨dividedArcs hw u (some r'), (1 / 2, t, 0), ⟨rfl, ht, rfl⟩,
      congrFun (arc_divide_of_ne hw u (o := some r') hr) _⟩)

end Divide

end RibbonGraph

end FurtherTheory.GraphHQFT
