/-
The inside of one marked code glued to the outside of another.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Marked
import Canon.Lemmas.Diagram.Iso

/-!
# Gluing marked codes

Two marked codes with the same directions at the marked crossings glue: the part of the first
inside its circle and the part of the second outside its circle, along a common circle.  The
glued code is planar, because an integer flow on it is the sum of a flow from the inside of the
first code and one from the outside of the second, each completed along the circle; so both have
potentials, and these vanish on the other side of the circle.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.Matches`: equal directions at the marked crossings.
* `LinkPoly.Mutation.MarkedCode.glue`: the glued code, with the embeddings `glueInner` and
  `glueOuter` of the darts.
-/

namespace LinkPoly

namespace Mutation

open Diagram

namespace MarkedCode

variable {N : ℕ} [NeZero N] (T U : MarkedCode N)

/-- The same directions at the marked crossings. -/
def Matches : Prop :=
  ∀ p, T.dir p = U.dir p

/-- Whether a crossing is an unmarked crossing on the side `b`. -/
def OnSide (b : Bool) (c : T.code.Crossing) : Prop :=
  ¬ T.IsMarked c ∧ T.inner c = b

instance (b : Bool) (c : T.code.Crossing) : Decidable (T.OnSide b c) := by
  unfold OnSide; infer_instance

/-- An unmarked crossing lies on a side. -/
theorem region_of_onSide {b : Bool} {d : T.code.Dart} (h : T.OnSide b d.1) :
    T.region d = some b := by
  rw [T.region_of_not_isMarked h.1, h.2]

/-- The crossings of the glued code. -/
abbrev GlueCrossing : Type :=
  {c : T.code.Crossing // T.OnSide true c} ⊕ ZMod N ⊕ {c : U.code.Crossing // U.OnSide false c}

/-- The darts of the glued code, as darts of the two codes. -/
abbrev GlueDart : Type :=
  {d : T.code.Dart // T.region d ≠ some false} ⊕ {d : U.code.Dart // U.region d = some false}

/-- The dart of the two codes at a dart of the glued code. -/
def glueSplit : GlueCrossing T U × ZMod 4 → GlueDart T U
  | (.inl c, i) => .inl ⟨(c.1, i), by rw [T.region_of_onSide (d := (c.1, i)) c.2]; simp⟩
  | (.inr (.inl p), i) =>
      if h : i = 2 then .inr ⟨(U.mark p, 2), by rw [U.region_mark]; rfl⟩
      else .inl ⟨(T.mark p, i), by rw [T.region_mark, if_neg h]; split_ifs <;> simp⟩
  | (.inr (.inr c), i) => .inr ⟨(c.1, i), U.region_of_onSide (d := (c.1, i)) c.2⟩

/-- The darts of the two codes split the darts of the glued code. -/
theorem glueSplit_bijective : Function.Bijective (glueSplit T U) := by
  constructor
  · rintro ⟨c | p | c, i⟩ ⟨c' | p' | c', i'⟩ h <;> simp only [glueSplit] at h <;>
      (try split_ifs at h) <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        Subtype.mk.injEq, Prod.mk.injEq] at h
    all_goals first
      | exact h.elim
      | (obtain ⟨h1, h2⟩ := h
         first
          | (rw [Subtype.ext h1, h2])
          | exact absurd ⟨_, h1.symm⟩ c.2.1
          | exact absurd ⟨_, h1⟩ c'.2.1
          | (rw [T.mark_injective h1, h2])
          | (rw [U.mark_injective h1]; simp_all))
  · rintro (⟨⟨c, i⟩, hd⟩ | ⟨⟨c, i⟩, hd⟩)
    · by_cases hm : T.IsMarked c
      · obtain ⟨p, rfl⟩ := hm
        have hi : i ≠ 2 := by
          rintro rfl
          rw [T.region_mark] at hd
          exact hd rfl
        exact ⟨(.inr (.inl p), i), by simp [glueSplit, hi]⟩
      · rw [T.region_of_not_isMarked (d := (c, i)) hm] at hd
        exact ⟨(.inl ⟨c, hm, by cases h : T.inner c <;> simp_all⟩, i), rfl⟩
    · by_cases hm : U.IsMarked c
      · obtain ⟨p, rfl⟩ := hm
        have hi : i = 2 := by
          rw [U.region_mark] at hd
          split_ifs at hd with h1 h2
          · simp at hd
          · exact h2
        subst hi
        exact ⟨(.inr (.inl p), 2), by simp [glueSplit]⟩
      · rw [U.region_of_not_isMarked (d := (c, i)) hm] at hd
        exact ⟨(.inr (.inr ⟨c, hm, Option.some.inj hd⟩), i), rfl⟩

/-- The crossings of the glued code, numbered. -/
noncomputable def glueNumber : Fin (Fintype.card (GlueCrossing T U)) ≃ GlueCrossing T U :=
  (Fintype.equivFin _).symm

/-- The darts of the glued code as darts of the two codes. -/
noncomputable def glueEquiv :
    Fin (Fintype.card (GlueCrossing T U)) × ZMod 4 ≃ GlueDart T U :=
  ((glueNumber T U).prodCongr (Equiv.refl _)).trans (Equiv.ofBijective _ (glueSplit_bijective T U))

/-- The arcs of the glued code, on the darts of the two codes. -/
def glueArc : GlueDart T U → GlueDart T U
  | .inl d => .inl ⟨T.code.edge d.1, by rw [T.region_edge]; exact d.2⟩
  | .inr d => .inr ⟨U.code.edge d.1, by rw [U.region_edge]; exact d.2⟩

/-- The arcs of the glued code. -/
noncomputable def glueEdge (d : Fin (Fintype.card (GlueCrossing T U)) × ZMod 4) :
    Fin (Fintype.card (GlueCrossing T U)) × ZMod 4 :=
  (glueEquiv T U).symm (glueArc T U (glueEquiv T U d))

/-- The dart of the glued code from a dart of the first code that is not outside. -/
noncomputable def glueInner (d : T.code.Dart) (h : T.region d ≠ some false) :
    Fin (Fintype.card (GlueCrossing T U)) × ZMod 4 :=
  (glueEquiv T U).symm (.inl ⟨d, h⟩)

/-- The dart of the glued code from a dart of the second code outside. -/
noncomputable def glueOuter (d : U.code.Dart) (h : U.region d = some false) :
    Fin (Fintype.card (GlueCrossing T U)) × ZMod 4 :=
  (glueEquiv T U).symm (.inr ⟨d, h⟩)

/-- Every dart of the glued code comes from one of the two codes. -/
theorem glue_cases (x : Fin (Fintype.card (GlueCrossing T U)) × ZMod 4) :
    (∃ d h, x = glueInner T U d h) ∨ ∃ d h, x = glueOuter T U d h := by
  obtain ⟨(⟨d, h⟩ | ⟨d, h⟩), rfl⟩ := (glueEquiv T U).symm.surjective x
  · exact Or.inl ⟨d, h, rfl⟩
  · exact Or.inr ⟨d, h, rfl⟩

/-- The arcs of the first code are arcs of the glued code. -/
theorem glueEdge_inner (d : T.code.Dart) (h : T.region d ≠ some false) :
    glueEdge T U (glueInner T U d h) =
      glueInner T U (T.code.edge d) (by rw [T.region_edge]; exact h) := by
  simp [glueEdge, glueInner, glueArc]

/-- The arcs of the second code are arcs of the glued code. -/
theorem glueEdge_outer (d : U.code.Dart) (h : U.region d = some false) :
    glueEdge T U (glueOuter T U d h) =
      glueOuter T U (U.code.edge d) (by rw [U.region_edge]; exact h) := by
  simp [glueEdge, glueOuter, glueArc]

/-- The glued arcs pair the darts. -/
theorem glueEdge_glueEdge (x : Fin (Fintype.card (GlueCrossing T U)) × ZMod 4) :
    glueEdge T U (glueEdge T U x) = x := by
  rcases glue_cases T U x with ⟨d, h, rfl⟩ | ⟨d, h, rfl⟩
  · simp [glueEdge_inner, T.code.edge_edge]
  · simp [glueEdge_outer, U.code.edge_edge]

/-- The glued arcs have two ends. -/
theorem glueEdge_ne (x : Fin (Fintype.card (GlueCrossing T U)) × ZMod 4) : glueEdge T U x ≠ x := by
  rcases glue_cases T U x with ⟨d, h, rfl⟩ | ⟨d, h, rfl⟩
  · rw [glueEdge_inner]
    intro e
    have := (glueEquiv T U).symm.injective e
    simp [T.code.edge_ne] at this
  · rw [glueEdge_outer]
    intro e
    have := (glueEquiv T U).symm.injective e
    simp [U.code.edge_ne] at this

variable {T U} in
/-- The crossing and the place of a dart of the glued code, from its split. -/
theorem glueEquiv_symm_eq {s : GlueDart T U} {y : GlueCrossing T U × ZMod 4}
    (h : glueSplit T U y = s) :
    (glueEquiv T U).symm s = ((glueNumber T U).symm y.1, y.2) := by
  rw [Equiv.symm_apply_eq]
  simp [glueEquiv, h]

/-- The darts of a crossing inside. -/
theorem glueInner_of_onSide {d : T.code.Dart} (hd : T.OnSide true d.1) (h) :
    glueInner T U d h = ((glueNumber T U).symm (.inl ⟨d.1, hd⟩), d.2) :=
  glueEquiv_symm_eq (y := (.inl ⟨d.1, hd⟩, d.2)) rfl

/-- The darts of a marked crossing that are not outside. -/
theorem glueInner_mark {p : ZMod N} {i : ZMod 4} (h) :
    glueInner T U (T.mark p, i) h = ((glueNumber T U).symm (.inr (.inl p)), i) :=
  glueEquiv_symm_eq (y := (.inr (.inl p), i)) <| by
    have hi : i ≠ 2 := by
      rintro rfl
      rw [T.region_mark] at h
      exact h rfl
    simp [glueSplit, hi]

/-- The darts of a crossing outside. -/
theorem glueOuter_of_onSide {d : U.code.Dart} (hd : U.OnSide false d.1) (h) :
    glueOuter T U d h = ((glueNumber T U).symm (.inr (.inr ⟨d.1, hd⟩)), d.2) :=
  glueEquiv_symm_eq (y := (.inr (.inr ⟨d.1, hd⟩), d.2)) rfl

/-- The outward dart of a marked crossing. -/
theorem glueOuter_mark {p : ZMod N} (h) :
    glueOuter T U (U.mark p, 2) h = ((glueNumber T U).symm (.inr (.inl p)), 2) :=
  glueEquiv_symm_eq (y := (.inr (.inl p), 2)) <| by simp [glueSplit]

/-- A dart that is not outside is at a crossing inside or at a marked crossing. -/
theorem inner_cases {d : T.code.Dart} (h : T.region d ≠ some false) :
    T.OnSide true d.1 ∨ ∃ p, d.2 ≠ 2 ∧ d = (T.mark p, d.2) := by
  by_cases hm : T.IsMarked d.1
  · obtain ⟨p, hp⟩ := hm
    refine Or.inr ⟨p, fun hi => h ?_, Prod.ext hp.symm rfl⟩
    rw [show d = (T.mark p, 2) from Prod.ext hp.symm hi, T.region_mark]
    rfl
  · refine Or.inl ⟨hm, ?_⟩
    rw [T.region_of_not_isMarked hm] at h
    cases e : T.inner d.1 <;> simp_all

/-- An outside dart is at a crossing outside or is the outward dart of a marked crossing. -/
theorem outer_cases {d : U.code.Dart} (h : U.region d = some false) :
    U.OnSide false d.1 ∨ ∃ p, d = (U.mark p, 2) := by
  by_cases hm : U.IsMarked d.1
  · obtain ⟨p, hp⟩ := hm
    obtain ⟨c, i⟩ := d
    obtain rfl : U.mark p = c := hp
    rw [U.region_mark] at h
    split_ifs at h with h1 h2
    · simp at h
    · exact Or.inr ⟨p, by rw [h2]⟩
  · rw [U.region_of_not_isMarked hm] at h
    exact Or.inl ⟨hm, Option.some.inj h⟩

/-- The circle arc values of a flow through one side, completed along the circle. -/
noncomputable def completed (b : Bool) (f : T.code.Dart → ℤ) (s : ZMod N → ℤ)
    (d : T.code.Dart) : ℤ :=
  if T.region d = some b then f d
  else if h : T.IsMarked d.1 then
    if d.2 = 3 then s h.choose else if d.2 = 1 then -s (h.choose - 1) else 0
  else 0

/-- The completed flow on the side it comes from. -/
theorem completed_of_side {b : Bool} {f : T.code.Dart → ℤ} {s : ZMod N → ℤ} {d : T.code.Dart}
    (h : T.region d = some b) : T.completed b f s d = f d :=
  if_pos h

/-- The completed flow on the other side. -/
theorem completed_of_other {b : Bool} {f : T.code.Dart → ℤ} {s : ZMod N → ℤ} {d : T.code.Dart}
    (h : T.region d = some (!b)) : T.completed b f s d = 0 := by
  rw [completed, if_neg (by rw [h]; cases b <;> simp)]
  split_ifs with hm h3 h1
  all_goals first
    | rfl
    | (obtain ⟨p, hp⟩ := hm
       obtain ⟨c, i⟩ := d
       obtain rfl : T.mark p = c := hp
       rw [T.region_mark] at h
       simp_all +decide)

/-- The completed flow on the circle. -/
theorem completed_circle {b : Bool} {f : T.code.Dart → ℤ} {s : ZMod N → ℤ} (p : ZMod N) :
    T.completed b f s (T.mark p, 3) = s p ∧ T.completed b f s (T.mark p, 1) = -s (p - 1) := by
  have hm : T.IsMarked (T.mark p) := T.isMarked_mark p
  have hp : hm.choose = p := T.mark_injective hm.choose_spec
  constructor
  · rw [completed, if_neg (by rw [T.region_mark]; simp +decide), dif_pos hm, if_pos rfl]
    exact congrArg s hp
  · rw [completed, if_neg (by rw [T.region_mark]; simp +decide), dif_pos hm,
      if_neg (show ¬ ((1 : ZMod 4) = 3) by decide), if_pos rfl]
    exact congrArg (fun q => -s (q - 1)) hp

/-- A completed flow is a flow as soon as its values at the marked crossings fit. -/
theorem completed_flow (b : Bool) (f : T.code.Dart → ℤ) (s : ZMod N → ℤ)
    (hf : ∀ d, T.region d = some b → f (T.code.edge d) = -f d)
    (hc : ∀ c, T.OnSide b c → ∑ i : ZMod 4, f (c, i) = 0)
    (hs : ∀ p, s p - s (p - 1) + f (T.mark p, if b then 0 else 2) = 0) :
    (∀ d, T.completed b f s (T.code.edge d) = -T.completed b f s d) ∧
      ∀ c, ∑ i : ZMod 4, T.completed b f s (c, i) = 0 := by
  constructor
  · intro d
    rcases hr : T.region d with _ | r
    · obtain ⟨p, rfl | rfl⟩ := T.region_eq_none_iff.1 hr
      · rw [T.edge_circle', (T.completed_circle p).2, (T.completed_circle (p - 1)).1, neg_neg]
      · rw [T.edge_circle, (T.completed_circle p).1, (T.completed_circle (p + 1)).2,
          add_sub_cancel_right]
    · by_cases hb : r = b
      · subst hb
        rw [T.completed_of_side (by rw [T.region_edge, hr]), T.completed_of_side hr, hf d hr]
      · obtain rfl : r = !b := by cases r <;> cases b <;> simp_all
        rw [T.completed_of_other (by rw [T.region_edge, hr]), T.completed_of_other hr, neg_zero]
  · intro c
    by_cases hm : T.IsMarked c
    · obtain ⟨p, rfl⟩ := hm
      have h4 : ∀ g : ZMod 4 → ℤ, ∑ i, g i = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
      rw [h4, (T.completed_circle p).1, (T.completed_circle p).2]
      have := hs p
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at this
      · rw [T.completed_of_other (d := (T.mark p, 0)) (by rw [T.region_mark]; rfl),
          T.completed_of_side (d := (T.mark p, 2)) (by rw [T.region_mark]; rfl)]
        linarith
      · rw [T.completed_of_side (d := (T.mark p, 0)) (by rw [T.region_mark]; rfl),
          T.completed_of_other (d := (T.mark p, 2)) (by rw [T.region_mark]; rfl)]
        linarith
    · by_cases hb : T.inner c = b
      · rw [← hc c ⟨hm, hb⟩]
        exact Finset.sum_congr rfl fun i _ => T.completed_of_side (T.region_of_onSide ⟨hm, hb⟩)
      · refine Finset.sum_eq_zero fun i _ => T.completed_of_other ?_
        rw [T.region_of_not_isMarked (d := (c, i)) hm]
        cases e : T.inner c <;> cases b <;> simp_all

/-- A function with values of sum zero is a difference around the circle. -/
theorem exists_circle_values (f : ZMod N → ℤ) (h : ∑ p, f p = 0) :
    ∃ s : ZMod N → ℤ, ∀ p, s p - s (p - 1) + f p = 0 := by
  refine ⟨fun p => -∑ j ∈ Finset.range (p.val + 1), f j, fun p => ?_⟩
  simp only
  by_cases hp : p.val = 0
  · obtain rfl : p = 0 := by rw [← ZMod.natCast_zmod_val p, hp, Nat.cast_zero]
    have hN : (0 - 1 : ZMod N).val + 1 = N := by
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
      rw [zero_sub, ZMod.val_neg_one]
    have hall : ∑ j ∈ Finset.range N, f j = 0 := by
      rw [← h]
      refine Finset.sum_bij' (fun j _ => (j : ZMod N)) (fun q _ => q.val) ?_ ?_ ?_ ?_ ?_
      · exact fun _ _ => Finset.mem_univ _
      · exact fun q _ => Finset.mem_range.2 q.val_lt
      · exact fun j hj => ZMod.val_cast_of_lt (Finset.mem_range.1 hj)
      · exact fun q _ => ZMod.natCast_zmod_val q
      · exact fun _ _ => rfl
    rw [hN, hall, ZMod.val_zero, Finset.sum_range_one, Nat.cast_zero]
    ring
  · have hv : (p - 1).val + 1 = p.val := by
      have h1 : (1 : ZMod N).val ≤ p.val := le_trans (by
        rcases eq_or_ne N 1 with rfl | hN
        · exact (ZMod.val_lt _).le
        · rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by have := NeZero.pos N; omega)])
            (by omega : 1 ≤ p.val)
      rcases eq_or_ne N 1 with rfl | hN
      · exact absurd (Nat.lt_one_iff.1 p.val_lt) hp
      · rw [ZMod.val_sub h1, ZMod.val_one_eq_one_mod,
          Nat.mod_eq_of_lt (by have := NeZero.pos N; omega)]
        omega
    rw [hv, Finset.sum_range_succ, ZMod.natCast_zmod_val]
    ring

/-- The values at the inward darts of the marked crossings of a flow on one side have sum zero. -/
theorem sum_mark_eq_zero (b : Bool) (f : T.code.Dart → ℤ)
    (hf : ∀ d, T.region d = some b → f (T.code.edge d) = -f d)
    (hc : ∀ c, T.OnSide b c → ∑ i : ZMod 4, f (c, i) = 0) :
    ∑ p, f (T.mark p, if b then 0 else 2) = 0 := by
  let G : T.code.Dart → ℤ := fun d => if T.region d = some b then f d else 0
  have hG : ∑ d, G d = 0 := by
    have h1 : ∑ d, G (T.code.edge d) = ∑ d, G d := Equiv.sum_comp T.code.edgePerm G
    have h2 : ∀ d, G (T.code.edge d) = -G d := fun d => by
      simp only [G, T.region_edge]
      split_ifs with h
      · exact hf d h
      · simp
    rw [Finset.sum_congr rfl fun d _ => h2 d, Finset.sum_neg_distrib] at h1
    linarith
  rw [Fintype.sum_prod_type,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ T.IsMarked] at hG
  have hoff : ∑ c ∈ Finset.univ.filter (fun c => ¬ T.IsMarked c), ∑ i : ZMod 4, G (c, i) = 0 := by
    refine Finset.sum_eq_zero fun c hc' => ?_
    rw [Finset.mem_filter] at hc'
    by_cases hb : T.inner c = b
    · rw [← hc c ⟨hc'.2, hb⟩]
      exact Finset.sum_congr rfl fun i _ => if_pos (T.region_of_onSide ⟨hc'.2, hb⟩)
    · refine Finset.sum_eq_zero fun i _ => if_neg ?_
      rw [T.region_of_not_isMarked (d := (c, i)) hc'.2]
      simpa using hb
  rw [hoff, add_zero, show Finset.univ.filter T.IsMarked = Finset.univ.image T.mark by
      ext c; simp [IsMarked],
    Finset.sum_image fun p _ q _ h => T.mark_injective h] at hG
  rw [← hG]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h4 : ∀ g : ZMod 4 → ℤ, ∑ i, g i = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
  rw [h4]
  simp only [G, T.region_mark]
  cases b <;> simp +decide

variable {T U}

/-- The glued code is planar. -/
theorem isPlanarPairing_glueEdge : IsPlanarPairing (glueEdge T U) := by
  refine ⟨glueEdge_glueEdge T U, faceCount_eq_of_flows _ _ (glueEdge_ne T U) fun z hz hc => ?_⟩
  let fT : T.code.Dart → ℤ := fun d =>
    if h : T.region d ≠ some false then z (glueInner T U d h) else 0
  let fU : U.code.Dart → ℤ := fun d =>
    if h : U.region d = some false then z (glueOuter T U d h) else 0
  have hfT : ∀ d, T.region d = some true → fT (T.code.edge d) = -fT d := fun d hd => by
    have h : T.region d ≠ some false := by simp [hd]
    have h' : T.region (T.code.edge d) ≠ some false := by rwa [T.region_edge]
    simp only [fT, dif_pos h, dif_pos h', ← glueEdge_inner T U d h, hz]
  have hcT : ∀ c, T.OnSide true c → ∑ i : ZMod 4, fT (c, i) = 0 := fun c hc' => by
    rw [← hc ((glueNumber T U).symm (.inl ⟨c, hc'⟩))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [fT, dif_pos (show T.region (c, i) ≠ some false by
      rw [T.region_of_onSide (d := (c, i)) hc']; simp), glueInner_of_onSide T U (d := (c, i)) hc']
  obtain ⟨s, hs⟩ := exists_circle_values _ (T.sum_mark_eq_zero true fT hfT hcT)
  have hfU : ∀ d, U.region d = some false → fU (U.code.edge d) = -fU d := fun d hd => by
    have h' : U.region (U.code.edge d) = some false := by rwa [U.region_edge]
    simp only [fU, dif_pos hd, dif_pos h', ← glueEdge_outer T U d hd, hz]
  have hcU : ∀ c, U.OnSide false c → ∑ i : ZMod 4, fU (c, i) = 0 := fun c hc' => by
    rw [← hc ((glueNumber T U).symm (.inr (.inr ⟨c, hc'⟩)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [fU, dif_pos (U.region_of_onSide (d := (c, i)) hc'),
      glueOuter_of_onSide T U (d := (c, i)) hc']
  have r3 : ∀ p, T.region (T.mark p, 3) ≠ some false := fun p => by
    rw [T.region_mark]; decide
  let s' : ZMod N → ℤ := fun p => z (glueInner T U (T.mark p, 3) (r3 p)) - s p
  have hs' : ∀ p, s' p - s' (p - 1) + fU (U.mark p, if false then 0 else 2) = 0 := fun p => by
    have h0 := hs p
    simp only [if_true] at h0
    have r0 : T.region (T.mark p, 0) ≠ some false := by rw [T.region_mark]; decide
    have r1 : T.region (T.mark p, 1) ≠ some false := by rw [T.region_mark]; decide
    have r2 : U.region (U.mark p, 2) = some false := by rw [U.region_mark]; rfl
    have e1 : z (glueInner T U (T.mark p, 1) r1) =
        -z (glueInner T U (T.mark (p - 1), 3) (r3 _)) := by
      rw [← hz, glueEdge_inner]
      congr 2
      rw [T.edge_circle, sub_add_cancel]
    have h4 : ∀ g : ZMod 4 → ℤ, ∑ i, g i = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
    have h5 := hc ((glueNumber T U).symm (.inr (.inl p)))
    rw [h4, ← glueInner_mark T U r0, ← glueInner_mark T U r1, ← glueOuter_mark T U r2,
      ← glueInner_mark T U (r3 p), e1] at h5
    simp only [fT, dif_pos r0] at h0
    simp only [fU, Bool.false_eq_true, if_false, dif_pos r2, s']
    linarith
  obtain ⟨hT1, hT2⟩ := T.completed_flow true fT s hfT hcT hs
  obtain ⟨hU1, hU2⟩ := U.completed_flow false fU s' hfU hcU hs'
  obtain ⟨gT, gT1, gT2, gT3⟩ := T.exists_potential_of_side true _ hT1 hT2
    fun d hd => T.completed_of_other hd
  obtain ⟨gU, gU1, gU2, gU3⟩ := U.exists_potential_of_side false _ hU1 hU2
    fun d hd => U.completed_of_other hd
  simp only [if_true] at gT3
  simp only [Bool.false_eq_true, if_false] at gU3
  have gT3' : ∀ p, gT (T.mark p, 2) = 0 := fun p => by
    have := gT1 (T.mark (p - 1), 3)
    rw [T.edge_circle, sub_add_cancel] at this
    exact this.trans (gT3 _)
  have gU3' : ∀ p, gU (U.mark p, 0) = 0 := fun p => by
    have := gU1 (U.mark (p + 1), 1)
    rw [U.edge_circle', add_sub_cancel_right] at this
    exact this.trans (gU3 _)
  have rT : ∀ d, gT (T.code.rot d) = gT (T.code.edge d) := fun d => by
    have := gT1 (T.code.edge d)
    rwa [T.code.edge_edge] at this
  have rU : ∀ d, gU (U.code.rot d) = gU (U.code.edge d) := fun d => by
    have := gU1 (U.code.edge d)
    rwa [U.code.edge_edge] at this
  -- at a marked crossing the potential is the sum of the two
  let v : GlueCrossing T U → ZMod 4 → ℚ := fun y i =>
    Sum.elim (fun c => gT (c.1, i))
      (Sum.elim (fun p => gT (T.mark p, i) + gU (U.mark p, i)) fun c => gU (c.1, i)) y
  let g : Fin (Fintype.card (GlueCrossing T U)) × ZMod 4 → ℚ := fun x =>
    v (glueNumber T U x.1) x.2
  have vT : ∀ d (hd : T.region d = some true),
      g (glueInner T U d (by rw [hd]; simp)) = gT d := by
    intro d hd
    rcases T.inner_cases (d := d) (by rw [hd]; simp) with hs | ⟨p, -, hp⟩
    · simp [g, v, glueInner_of_onSide T U hs]
    · obtain ⟨c, i⟩ := d
      obtain ⟨rfl, -⟩ := Prod.mk.inj hp
      obtain rfl : i = 0 := by
        rw [T.region_mark] at hd
        split_ifs at hd with h1
        · exact h1
        all_goals simp at hd
      simp [g, v, glueInner_mark, gU3']
  have vU : ∀ d (hd : U.region d = some false), g (glueOuter T U d hd) = gU d := by
    intro d hd
    rcases U.outer_cases hd with hs | ⟨p, rfl⟩
    · simp [g, v, glueOuter_of_onSide T U hs]
    · simp [g, v, glueOuter_mark, gT3']
  have vC : ∀ p i (h : T.region (T.mark p, i) ≠ some false),
      g (glueInner T U (T.mark p, i) h) = gT (T.mark p, i) + gU (U.mark p, i) :=
    fun p i h => by simp [g, v, glueInner_mark]
  have hrot : ∀ (y : GlueCrossing T U) i, g ((glueNumber T U).symm y, i + 1) =
      g (glueEdge T U ((glueNumber T U).symm y, i)) := by
    rintro (c | p | c) i
    · have hr : T.region (c.1, i) = some true := T.region_of_onSide (d := (c.1, i)) c.2
      rw [← glueInner_of_onSide T U (d := (c.1, i)) c.2 (by rw [hr]; simp), glueEdge_inner,
        vT _ (by rw [T.region_edge, hr]), ← rT]
      simp [g, v, PD.rot]
    · have key : ∀ u : ZMod 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
      have hl : ∀ j, g ((glueNumber T U).symm (.inr (.inl p)), j) =
          gT (T.mark p, j) + gU (U.mark p, j) := fun j => by simp [g, v]
      have r0 : T.region (T.mark p, 0) = some true := by rw [T.region_mark]; rfl
      have r2 : U.region (U.mark p, 2) = some false := by rw [U.region_mark]; rfl
      rcases key i with rfl | rfl | rfl | rfl <;> rw [hl]
      · rw [← glueInner_mark T U (by rw [r0]; simp), glueEdge_inner,
          vT _ (by rw [T.region_edge, r0]), ← rT, zero_add, gU3, add_zero]
        rfl
      · have e : (1 : ZMod 4) + 1 = 2 := rfl
        rw [e, ← glueInner_mark T U (by rw [T.region_mark]; decide), glueEdge_inner, gT3', zero_add]
        have e' := rU (U.mark p, 1)
        rw [U.edge_circle'] at e'
        simp only [PD.rot, e] at e'
        simp only [T.edge_circle', vC, gT3, zero_add]
        exact e'
      · have e : (2 : ZMod 4) + 1 = 3 := rfl
        rw [e, ← glueOuter_mark T U r2, glueEdge_outer, vU _ (by rw [U.region_edge, r2]), ← rU,
          gT3, zero_add]
        rfl
      · have e : (3 : ZMod 4) + 1 = 0 := rfl
        rw [e, ← glueInner_mark T U (r3 p), glueEdge_inner, gU3', add_zero]
        have e' := rT (T.mark p, 3)
        rw [T.edge_circle] at e'
        simp only [PD.rot, e] at e'
        simp only [T.edge_circle, vC, gU3, add_zero]
        exact e'
    · have hr : U.region (c.1, i) = some false := U.region_of_onSide (d := (c.1, i)) c.2
      rw [← glueOuter_of_onSide T U (d := (c.1, i)) c.2 hr, glueEdge_outer,
        vU _ (by rw [U.region_edge, hr]), ← rU]
      simp [g, v, PD.rot]
  refine ⟨g, fun x => ?_, fun x => ?_⟩
  · have := hrot (glueNumber T U (glueEdge T U x).1) (glueEdge T U x).2
    rwa [Equiv.symm_apply_apply, Prod.mk.eta, glueEdge_glueEdge] at this
  · rcases glue_cases T U x with ⟨d, h, rfl⟩ | ⟨d, h, rfl⟩
    · simp only [glueEdge_inner]
      by_cases hn : T.region d = none
      · obtain ⟨p, rfl | rfl⟩ := T.region_eq_none_iff.1 hn
        · have e := gT2 (T.mark p, 1)
          have e' := gU2 (U.mark p, 1)
          rw [(T.completed_circle p).2, T.edge_circle'] at e
          rw [(U.completed_circle p).2, U.edge_circle'] at e'
          have ez : z (glueInner T U (T.mark p, 1) h) = -(s (p - 1) + s' (p - 1)) := by
            have := hz (glueInner T U (T.mark (p - 1), 3) (r3 _))
            rw [glueEdge_inner] at this
            simp only [T.edge_circle, sub_add_cancel] at this
            exact this.trans (by simp only [s']; ring)
          simp only [T.edge_circle', vC, ez]
          push_cast at e e' ⊢
          linarith
        · have e := gT2 (T.mark p, 3)
          have e' := gU2 (U.mark p, 3)
          rw [(T.completed_circle p).1, T.edge_circle] at e
          rw [(U.completed_circle p).1, U.edge_circle] at e'
          simp only [T.edge_circle, vC]
          simp only [s'] at e'
          push_cast at e e' ⊢
          linarith
      · have hr : T.region d = some true := by
          rcases e : T.region d with _ | (_ | _) <;> simp_all
        rw [vT d hr, vT _ (by rw [T.region_edge, hr]), ← gT2, T.completed_of_side hr]
        simp only [fT, dif_pos h]
    · simp only [glueEdge_outer]
      rw [vU d h, vU _ (by rw [U.region_edge]; exact h), ← gU2, U.completed_of_side h]
      simp only [fU, dif_pos h]

variable (T U)

/-- Whether a dart of the two codes is over. -/
def glueOver : GlueDart T U → Bool
  | .inl d => T.code.isOver d.1
  | .inr d => U.code.isOver d.1

/-- The direction at a dart of the two codes. -/
def glueOut : GlueDart T U → Bool
  | .inl d => T.ori.out d.1
  | .inr d => U.ori.out d.1

/-- The arcs and labels of the glued code. -/
@[reducible] noncomputable def gluePD : PD where
  numCrossings := Fintype.card (GlueCrossing T U)
  edge := glueEdge T U
  edge_edge := glueEdge_glueEdge T U
  edge_ne := glueEdge_ne T U
  isOver x := glueOver T U (glueEquiv T U x)
  isOver_rot c i := by
    show glueOver T U (glueSplit T U (_, i + 1)) = !glueOver T U (glueSplit T U (_, i))
    obtain ⟨c, rfl⟩ := (glueNumber T U).symm.surjective c
    simp only [Equiv.apply_symm_apply]
    rcases c with c | p | c
    · exact T.code.isOver_rot c.1 i
    · have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      have hT : ∀ i, T.code.isOver (T.mark p, i + 1) = !T.code.isOver (T.mark p, i) :=
        T.code.isOver_rot _
      have hU : ∀ i, U.code.isOver (U.mark p, i) = decide (i = 1 ∨ i = 3) := fun i => by
        rw [U.code.isOver_eq, show U.code.oddOver (U.mark p) = true from U.circle_over p]
        cases decide (i = 1 ∨ i = 3) <;> rfl
      have hT' : ∀ i, T.code.isOver (T.mark p, i) = decide (i = 1 ∨ i = 3) := fun i => by
        rw [T.code.isOver_eq, show T.code.oddOver (T.mark p) = true from T.circle_over p]
        cases decide (i = 1 ∨ i = 3) <;> rfl
      rcases key i with rfl | rfl | rfl | rfl <;>
        simp +decide [glueSplit, glueOver, hT', hU]
    · exact U.code.isOver_rot c.1 i
  loops := T.code.loops + U.code.loops
  planar := ⟨isPlanarPairing_glueEdge⟩

/-- The directions of the glued code. -/
noncomputable def glueOri (h : T.Matches U) : (gluePD T U).Orientation where
  out x := glueOut T U (glueEquiv T U x)
  out_edge x := by
    rcases glue_cases T U x with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · show glueOut T U (glueEquiv T U (glueEdge T U _)) = _
      rw [glueEdge_inner]
      simp [glueInner, glueOut, T.ori.out_edge]
    · show glueOut T U (glueEquiv T U (glueEdge T U _)) = _
      rw [glueEdge_outer]
      simp [glueOuter, glueOut, U.ori.out_edge]
  out_opp x := by
    obtain ⟨⟨c, i⟩, rfl⟩ :=
      ((glueNumber T U).symm.prodCongr (Equiv.refl (ZMod 4))).surjective x
    show glueOut T U (glueSplit T U (glueNumber T U ((glueNumber T U).symm c), i + 2)) =
      !glueOut T U (glueSplit T U (glueNumber T U ((glueNumber T U).symm c), i))
    simp only [Equiv.apply_symm_apply]
    rcases c with c | p | c
    · exact T.ori.out_opp (c.1, i)
    · have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      rcases key i with rfl | rfl | rfl | rfl <;>
        simp +decide [glueSplit, glueOut, T.out_mark, U.out_mark, h p]
    · exact U.ori.out_opp (c.1, i)
  loopDir := Fin.append T.ori.loopDir U.ori.loopDir

/-- The side of a crossing of the glued code. -/
def glueSide : GlueCrossing T U → Bool
  | .inr (.inr _) => false
  | _ => true

/-- **The glued code.** -/
noncomputable def glue (h : T.Matches U) : MarkedCode N where
  code := gluePD T U
  ori := glueOri T U h
  mark p := (glueNumber T U).symm (.inr (.inl p))
  inner c := glueSide T U (glueNumber T U c)
  mark_injective p q e := by simpa using (glueNumber T U).symm.injective e
  edge_circle p := by
    show glueEdge T U _ = _
    rw [← glueInner_mark T U (p := p) (i := 3) (by rw [T.region_mark]; decide), glueEdge_inner]
    simp only [T.edge_circle]
    exact glueInner_mark T U _
  edge_region x := by
    have key : ∀ (d : T.code.Dart) (hd), regionOf (D := gluePD T U)
        (fun p => (glueNumber T U).symm (.inr (.inl p))) (fun c => glueSide T U (glueNumber T U c))
        (glueInner T U d hd) = T.region d := by
      intro d hd
      rcases T.inner_cases hd with hs | ⟨p, hp2, hp⟩
      · rw [glueInner_of_onSide T U hs, T.region_of_onSide hs]
        unfold regionOf
        rw [if_neg (by rintro ⟨q, hq⟩; simpa using (glueNumber T U).symm.injective hq)]
        simp [glueSide]
      · generalize d.2 = i at hp hp2
        subst hp
        rw [glueInner_mark, T.region_mark]
        exact if_pos ⟨p, rfl⟩
    have key' : ∀ (d : U.code.Dart) (hd), regionOf (D := gluePD T U)
        (fun p => (glueNumber T U).symm (.inr (.inl p))) (fun c => glueSide T U (glueNumber T U c))
        (glueOuter T U d hd) = some false := by
      intro d hd
      rcases U.outer_cases hd with hs | ⟨p, rfl⟩
      · rw [glueOuter_of_onSide T U hs]
        unfold regionOf
        rw [if_neg (by rintro ⟨q, hq⟩; simpa using (glueNumber T U).symm.injective hq)]
        simp [glueSide]
      · rw [glueOuter_mark]
        exact (if_pos ⟨p, rfl⟩).trans rfl
    rcases glue_cases T U x with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · show regionOf (D := gluePD T U) _ _ (glueEdge T U _) = _
      rw [glueEdge_inner, key, key, T.region_edge]
    · show regionOf (D := gluePD T U) _ _ (glueEdge T U _) = _
      rw [glueEdge_outer, key', key']
  circle_over p := by
    show glueOver T U (glueSplit T U (glueNumber T U ((glueNumber T U).symm _), 1)) = true
    simpa +decide [glueSplit, glueOver] using T.circle_over p
  circle_out p := by
    show glueOut T U (glueSplit T U (glueNumber T U ((glueNumber T U).symm _), 3)) = true
    simpa +decide [glueSplit, glueOut] using T.circle_out p

end MarkedCode

end Mutation

end LinkPoly
