import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Plane maps written as words around the vertices

A combinatorial map on a type `D` of darts, with the flip `τ` of the darts of every edge, can be
written down by listing the darts at every vertex in their order around the vertex. Between two
successive darts of a vertex lies a corner. The map is plane when every flow `z` on the darts
(antisymmetric under the flip, with sum zero at every vertex) is the difference of a function on
the faces: there are values of the corners that change by `z d` across the dart `d` and that agree
along the two sides of every edge. This file calls this property `FurtherNotions.IsPlaneWords` and
shows that it survives the usual changes of a plane graph:

* `FurtherNotions.HasPlaneWords.comap`: edges are deleted and the darts are renamed;
* `FurtherNotions.HasPlaneWords.contract`: an edge between two vertices is contracted;
* `FurtherNotions.HasPlaneWords.of_ker`: the vertices are renamed.
-/

namespace FurtherNotions

open Function

variable {D D' K K' : Type*}

/-- The walk through the corners of a vertex: starting from the value `s`, the corner in front of
every dart `d` of the list has the value `b d`, and the value changes by `z d` across `d`. -/
def CornerWalk (b z : D → ℚ) : ℚ → List D → Prop
  | _, [] => True
  | s, d :: l => b d = s ∧ CornerWalk b z (s + z d) l

/-- Around a vertex without darts there is nothing to ask of the corners. -/
@[simp]
theorem cornerWalk_nil (b z : D → ℚ) (s : ℚ) : CornerWalk b z s [] := trivial

/-- The walk through a list of darts begins at the corner in front of the first dart and goes on
with the value changed by the flow across it. -/
@[simp]
theorem cornerWalk_cons (b z : D → ℚ) (s : ℚ) (d : D) (l : List D) :
    CornerWalk b z s (d :: l) ↔ b d = s ∧ CornerWalk b z (s + z d) l := Iff.rfl

/-- The walk through a concatenation of two lists of darts. -/
theorem cornerWalk_append (b z : D → ℚ) (s : ℚ) (l l' : List D) :
    CornerWalk b z s (l ++ l') ↔
      CornerWalk b z s l ∧ CornerWalk b z (s + (l.map z).sum) l' := by
  induction l generalizing s with
  | nil => simp
  | cons d l ih => simp [ih, and_assoc, add_assoc]

/-- The walk depends only on the flow through the darts of the list. -/
theorem cornerWalk_congr {b z z' : D → ℚ} {l : List D} (h : ∀ d ∈ l, z d = z' d) (s : ℚ) :
    CornerWalk b z s l ↔ CornerWalk b z' s l := by
  induction l generalizing s with
  | nil => simp
  | cons d l ih =>
    simp only [List.forall_mem_cons] at h
    simp [ih h.2, h.1]

/-- Leaving out darts through which nothing flows, and renaming the others, does not change the
walk. -/
theorem CornerWalk.filterMap {b z : D → ℚ} {z' : D' → ℚ} {J : D' → D} {f : D → Option D'}
    (h0 : ∀ d, f d = none → z d = 0) (h1 : ∀ d d', f d = some d' → J d' = d ∧ z d = z' d')
    {s : ℚ} {l : List D} (h : CornerWalk b z s l) :
    CornerWalk (fun d' => b (J d')) z' s (l.filterMap f) := by
  induction l generalizing s with
  | nil => simp
  | cons d l ih =>
    obtain ⟨h2, h3⟩ := h
    rcases hd : f d with _ | d'
    · rw [List.filterMap_cons_none hd]
      rw [h0 d hd, add_zero] at h3
      exact ih h3
    · rw [List.filterMap_cons_some hd]
      obtain ⟨h4, h5⟩ := h1 d d' hd
      refine ⟨(congrArg b h4).trans h2, ?_⟩
      rw [← h5]
      exact ih h3

/-- Leaving out darts through which nothing flows, and renaming the others, does not change the
sum of the flow. -/
theorem sum_map_filterMap {z : D → ℚ} {z' : D' → ℚ} {f : D → Option D'}
    (h0 : ∀ d, f d = none → z d = 0) (h1 : ∀ d d', f d = some d' → z d = z' d') (l : List D) :
    ((l.filterMap f).map z').sum = (l.map z).sum := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rcases hd : f d with _ | d'
    · rw [List.filterMap_cons_none hd, ih, List.map_cons, List.sum_cons, h0 d hd, zero_add]
    · rw [List.filterMap_cons_some hd, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        ih, h1 d d' hd]

/-- The lists `L` are the words around the vertices of a plane map: the map has the darts `d` with
`p d`, the dart `d` lies at the vertex `base d`, and its edge consists of `d` and `τ d`. Every flow
`z` on the darts is the difference of a function of the faces, which `b` reads off at the corner in
front of every dart: across the dart the value changes by `z d`, and the corner behind `d` lies in
one face with the corner in front of `τ d`. -/
structure IsPlaneWords (τ : D → D) (p : D → Prop) (base : D → K) (L : K → List D) : Prop where
  /-- No dart is listed twice. -/
  nodup : ∀ v, (L v).Nodup
  /-- The darts listed at a vertex are the darts of the map that lie at the vertex. -/
  mem_iff : ∀ v d, d ∈ L v ↔ p d ∧ base d = v
  /-- Every flow is the difference of a function of the faces. -/
  exists_corner : ∀ z : D → ℚ, (∀ d, z (τ d) = -z d) → (∀ v, ((L v).map z).sum = 0) →
    ∃ b : D → ℚ, (∀ d, p d → b (τ d) = b d + z d) ∧ ∀ v, ∃ s, CornerWalk b z s (L v)

/-- The darts `d` with `p d`, with vertices `base` and flip `τ`, form a plane map for suitable
orders of the darts around the vertices. -/
def HasPlaneWords (τ : D → D) (p : D → Prop) (base : D → K) : Prop :=
  ∃ L, IsPlaneWords τ p base L

/-- **Deleting edges** of a plane map and renaming the other darts. -/
theorem HasPlaneWords.comap {τ : D → D} {p : D → Prop} {base : D → K} (h : HasPlaneWords τ p base)
    (hτ : Involutive τ) {τ' : D' → D'} {p' : D' → Prop}
    (hpτ : ∀ d, p' d → p' (τ' d)) {J : D' → D} (hp : ∀ d, p' d → p (J d))
    (hJ : ∀ d d', p' d → p' d' → J d = J d' → d = d') (hJτ : ∀ d, p' d → J (τ' d) = τ (J d)) :
    HasPlaneWords τ' p' fun d => base (J d) := by
  classical
  obtain ⟨L, hL⟩ := h
  let f : D → Option D' := fun d => if h : ∃ d', J d' = d ∧ p' d' then some h.choose else none
  have hf : ∀ d d', f d = some d' ↔ J d' = d ∧ p' d' := by
    intro d d'
    by_cases hd : ∃ d', J d' = d ∧ p' d'
    · simp only [f, dif_pos hd, Option.some.injEq]
      constructor
      · rintro rfl
        exact hd.choose_spec
      · rintro ⟨h1, h2⟩
        exact hJ _ _ hd.choose_spec.2 h2 (hd.choose_spec.1.trans h1.symm)
    · simp only [f, dif_neg hd, reduceCtorEq, false_iff]
      exact fun h1 => hd ⟨d', h1⟩
  have hf0 : ∀ d, f d = none ↔ ∀ d', J d' = d → ¬ p' d' := by
    intro d
    rw [Option.eq_none_iff_forall_ne_some]
    simp [hf]
  refine ⟨fun v => (L v).filterMap f, fun v => ?_, fun v d => ?_, fun z hz hzv => ?_⟩
  · refine (hL.nodup v).filterMap fun a b c ha hb => ?_
    rw [← ((hf a c).1 ha).1, ← ((hf b c).1 hb).1]
  · simp only [List.mem_filterMap, hf, hL.mem_iff]
    constructor
    · rintro ⟨d', ⟨-, h1⟩, h2, h3⟩
      exact ⟨h3, by rw [h2, h1]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨J d, ⟨hp d h1, h2⟩, rfl, h1⟩
  · -- extend the flow by zero
    let z₀ : D → ℚ := fun d => (f d).elim 0 z
    have h0 : ∀ d, f d = none → z₀ d = 0 := fun d hd => by simp [z₀, hd]
    have h1 : ∀ d d', f d = some d' → z₀ d = z d' := fun d d' hd => by simp [z₀, hd]
    have hz₀ : ∀ d, z₀ (τ d) = -z₀ d := by
      intro d
      rcases hd : f d with _ | d'
      · rw [h0 d hd, h0 (τ d) ?_, neg_zero]
        rw [hf0] at hd ⊢
        intro d' hd' hp'
        exact hd (τ' d') (by rw [hJτ _ hp', hd', hτ]) (hpτ d' hp')
      · obtain ⟨h2, h3⟩ := (hf d d').1 hd
        rw [h1 d d' hd, h1 (τ d) (τ' d') ((hf _ _).2 ⟨by rw [hJτ _ h3, h2], hpτ d' h3⟩), hz]
    obtain ⟨b, hb, hw⟩ := hL.exists_corner z₀ hz₀ fun v => by
      rw [← sum_map_filterMap h0 h1]
      exact hzv v
    refine ⟨fun d => b (J d), fun d hd => ?_, fun v => ?_⟩
    · show b (J (τ' d)) = b (J d) + z d
      rw [hJτ _ hd, hb _ (hp d hd), h1 (J d) d ((hf _ _).2 ⟨rfl, hd⟩)]
    · obtain ⟨s, hs⟩ := hw v
      exact ⟨s, hs.filterMap h0 fun d d' hd => ⟨((hf d d').1 hd).1, h1 d d' hd⟩⟩

/-- **Deleting edges** of a plane map. -/
theorem HasPlaneWords.mono {τ : D → D} {p p' : D → Prop} {base : D → K}
    (h : HasPlaneWords τ p base) (hτ : Involutive τ) (hp : ∀ d, p' d → p d)
    (hpτ : ∀ d, p' d → p' (τ d)) : HasPlaneWords τ p' base :=
  h.comap (J := id) hτ hpτ hp (fun _ _ _ _ h => h) fun _ _ => rfl

/-- **Renaming the vertices** of a plane map: only the relation of lying at one vertex counts. -/
theorem HasPlaneWords.of_ker {τ : D → D} {p : D → Prop} {base : D → K} {base' : D → K'}
    (h : HasPlaneWords τ p base)
    (hb : ∀ d d', p d → p d' → (base' d = base' d' ↔ base d = base d')) :
    HasPlaneWords τ p base' := by
  classical
  obtain ⟨L, hL⟩ := h
  let L' : K' → List D := fun w => if h : ∃ d, p d ∧ base' d = w then L (base h.choose) else []
  have h1 : ∀ d, p d → L' (base' d) = L (base d) := by
    intro d hd
    have hd' : ∃ d', p d' ∧ base' d' = base' d := ⟨d, hd, rfl⟩
    simp only [L', dif_pos hd']
    rw [(hb _ _ hd'.choose_spec.1 hd).1 hd'.choose_spec.2]
  have h2 : ∀ w, (¬ ∃ d, p d ∧ base' d = w) → L' w = [] := fun w hw => dif_neg hw
  have h3 : ∀ v, (¬ ∃ d, p d ∧ base d = v) → L v = [] := fun v hv =>
    List.eq_nil_iff_forall_not_mem.2 fun d hd => hv ⟨d, (hL.mem_iff v d).1 hd⟩
  refine ⟨L', fun w => ?_, fun w d => ?_, fun z hz hzv => ?_⟩
  · by_cases hw : ∃ d, p d ∧ base' d = w
    · obtain ⟨d, hd, rfl⟩ := hw
      rw [h1 d hd]
      exact hL.nodup _
    · rw [h2 w hw]
      exact List.nodup_nil
  · by_cases hw : ∃ d, p d ∧ base' d = w
    · obtain ⟨d', hd', rfl⟩ := hw
      rw [h1 d' hd', hL.mem_iff]
      exact and_congr_right fun hd => (hb d d' hd hd').symm
    · rw [h2 w hw]
      simp only [List.not_mem_nil, false_iff]
      exact fun h => hw ⟨d, h⟩
  · obtain ⟨b, hb', hw⟩ := hL.exists_corner z hz fun v => by
      by_cases hv : ∃ d, p d ∧ base d = v
      · obtain ⟨d, hd, rfl⟩ := hv
        rw [← h1 d hd]
        exact hzv _
      · rw [h3 v hv]
        rfl
    refine ⟨b, hb', fun w => ?_⟩
    by_cases hw' : ∃ d, p d ∧ base' d = w
    · obtain ⟨d, hd, rfl⟩ := hw'
      rw [h1 d hd]
      exact hw _
    · rw [h2 w hw']
      exact ⟨0, trivial⟩

/-- **Contracting an edge** of a plane map. The edge of the dart `d` joins the vertex `u` to the
other vertex `v`; it disappears, and the other darts at `v` come to lie at `u`. -/
theorem HasPlaneWords.contract [DecidableEq K] {τ : D → D} {p : D → Prop} {base : D → K}
    (h : HasPlaneWords τ p base) (hτ : Involutive τ) {d : D} (hd : p d) (hd' : p (τ d))
    (hne : base d ≠ base (τ d)) :
    HasPlaneWords τ (fun x => p x ∧ x ≠ d ∧ x ≠ τ d)
      fun x => if base x = base (τ d) then base d else base x := by
  classical
  obtain ⟨L, hL⟩ := h
  have hdd : d ≠ τ d := fun h => hne (congrArg base h)
  obtain ⟨A, B, hAB⟩ := List.append_of_mem ((hL.mem_iff (base d) d).2 ⟨hd, rfl⟩)
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem ((hL.mem_iff (base (τ d)) (τ d)).2 ⟨hd', rfl⟩)
  have n1 := hL.nodup (base d)
  have n2 := hL.nodup (base (τ d))
  rw [hAB] at n1
  rw [hPQ] at n2
  have m1 : ∀ x, x ∈ A ∨ x ∈ B ↔ (p x ∧ base x = base d) ∧ x ≠ d := by
    intro x
    rw [← hL.mem_iff, hAB]
    have hA : d ∉ A ++ B := (List.nodup_cons.1 ((List.perm_middle.nodup_iff).1 n1)).1
    simp only [List.mem_append, not_or, List.mem_cons] at hA ⊢
    constructor
    · rintro (h1 | h1)
      · exact ⟨Or.inl h1, fun h2 => hA.1 (h2 ▸ h1)⟩
      · exact ⟨Or.inr (Or.inr h1), fun h2 => hA.2 (h2 ▸ h1)⟩
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact Or.inl h1
      · exact absurd h1 h2
      · exact Or.inr h1
  have m2 : ∀ x, x ∈ P ∨ x ∈ Q ↔ (p x ∧ base x = base (τ d)) ∧ x ≠ τ d := by
    intro x
    rw [← hL.mem_iff, hPQ]
    have hA : τ d ∉ P ++ Q := (List.nodup_cons.1 ((List.perm_middle.nodup_iff).1 n2)).1
    simp only [List.mem_append, not_or, List.mem_cons] at hA ⊢
    constructor
    · rintro (h1 | h1)
      · exact ⟨Or.inl h1, fun h2 => hA.1 (h2 ▸ h1)⟩
      · exact ⟨Or.inr (Or.inr h1), fun h2 => hA.2 (h2 ▸ h1)⟩
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact Or.inl h1
      · exact absurd h1 h2
      · exact Or.inr h1
  have mAB : ∀ x, x ∈ A ∨ x ∈ B → x ≠ d ∧ x ≠ τ d := fun x hx => by
    have h1 := (m1 x).1 hx
    exact ⟨h1.2, fun h2 => hne (by rw [← h1.1.2, h2])⟩
  have mPQ : ∀ x, x ∈ P ∨ x ∈ Q → x ≠ d ∧ x ≠ τ d := fun x hx => by
    have h1 := (m2 x).1 hx
    exact ⟨fun h2 => hne (by rw [← h1.1.2, h2]), h1.2⟩
  let L' : K → List D := fun w =>
    if w = base d then A ++ (Q ++ (P ++ B)) else if w = base (τ d) then [] else L w
  have e1 : L' (base d) = A ++ (Q ++ (P ++ B)) := if_pos rfl
  have e2 : L' (base (τ d)) = [] := (if_neg hne.symm).trans (if_pos rfl)
  have e3 : ∀ w, w ≠ base d → w ≠ base (τ d) → L' w = L w := fun w h1 h2 =>
    (if_neg h1).trans (if_neg h2)
  refine ⟨L', fun w => ?_, fun w x => ?_, fun z hz hzv => ?_⟩
  · by_cases h1 : w = base d
    · subst h1
      rw [e1]
      have hperm : (A ++ (Q ++ (P ++ B))).Perm ((A ++ B) ++ (P ++ Q)) := by
        rw [List.append_assoc]
        refine List.Perm.append_left A ?_
        rw [← List.append_assoc]
        exact (List.perm_append_comm).trans
          (List.Perm.append_left B (List.perm_append_comm))
      rw [hperm.nodup_iff]
      refine List.nodup_append.2 ⟨(List.nodup_cons.1 ((List.perm_middle.nodup_iff).1 n1)).2,
        (List.nodup_cons.1 ((List.perm_middle.nodup_iff).1 n2)).2, fun a ha b hb hab => ?_⟩
      have h3 := ((m1 a).1 (List.mem_append.1 ha)).1.2
      have h4 := ((m2 b).1 (List.mem_append.1 hb)).1.2
      rw [hab] at h3
      exact hne (h3.symm.trans h4)
    · by_cases h2 : w = base (τ d)
      · subst h2
        rw [e2]
        exact List.nodup_nil
      · rw [e3 w h1 h2]
        exact hL.nodup w
  · by_cases h1 : w = base d
    · subst h1
      rw [e1]
      have h3 : x ∈ A ++ (Q ++ (P ++ B)) ↔ (x ∈ A ∨ x ∈ B) ∨ (x ∈ P ∨ x ∈ Q) := by
        simp only [List.mem_append]
        tauto
      rw [h3, m1, m2]
      constructor
      · rintro (⟨⟨h4, h5⟩, h6⟩ | ⟨⟨h4, h5⟩, h6⟩)
        · exact ⟨⟨h4, h6, fun h7 => hne (by rw [← h5, h7])⟩,
            by rw [if_neg (by rw [h5]; exact hne), h5]⟩
        · exact ⟨⟨h4, fun h7 => hne (by rw [← h5, h7]), h6⟩, by rw [if_pos h5]⟩
      · rintro ⟨⟨h4, h5, h6⟩, h7⟩
        by_cases h8 : base x = base (τ d)
        · exact Or.inr ⟨⟨h4, h8⟩, h6⟩
        · rw [if_neg h8] at h7
          exact Or.inl ⟨⟨h4, h7⟩, h5⟩
    · by_cases h2 : w = base (τ d)
      · subst h2
        rw [e2]
        simp only [List.not_mem_nil, false_iff, not_and]
        intro _ h4
        by_cases h8 : base x = base (τ d)
        · rw [if_pos h8] at h4
          exact hne h4
        · rw [if_neg h8] at h4
          exact h8 h4
      · rw [e3 w h1 h2, hL.mem_iff]
        constructor
        · rintro ⟨h4, h5⟩
          refine ⟨⟨h4, fun h6 => h1 (by rw [← h5, h6]), fun h6 => h2 (by rw [← h5, h6])⟩, ?_⟩
          rw [if_neg (by rw [h5]; exact h2), h5]
        · rintro ⟨⟨h4, h5, h6⟩, h7⟩
          by_cases h8 : base x = base (τ d)
          · rw [if_pos h8] at h7
            exact absurd h7.symm h1
          · rw [if_neg h8] at h7
            exact ⟨h4, h7⟩
  · -- the flow through the contracted edge is determined by the other darts
    let t : ℚ := (P.map z).sum + (Q.map z).sum
    let z₀ : D → ℚ := fun x => if x = d then t else if x = τ d then -t else z x
    have f1 : z₀ d = t := if_pos rfl
    have f2 : z₀ (τ d) = -t := (if_neg hdd.symm).trans (if_pos rfl)
    have f3 : ∀ x, x ≠ d → x ≠ τ d → z₀ x = z x := fun x h1 h2 => (if_neg h1).trans (if_neg h2)
    have hz₀ : ∀ x, z₀ (τ x) = -z₀ x := by
      intro x
      by_cases h1 : x = d
      · rw [h1, f1, f2]
      · by_cases h2 : x = τ d
        · rw [h2, hτ, f1, f2, neg_neg]
        · rw [f3 x h1 h2,
            f3 (τ x) (fun h3 => h2 (by rw [← h3, hτ])) (fun h3 => h1 (hτ.injective h3)), hz]
    have sA : (A.map z₀).sum = (A.map z).sum := by
      rw [List.map_congr_left fun x hx => f3 x (mAB x (Or.inl hx)).1 (mAB x (Or.inl hx)).2]
    have sB : (B.map z₀).sum = (B.map z).sum := by
      rw [List.map_congr_left fun x hx => f3 x (mAB x (Or.inr hx)).1 (mAB x (Or.inr hx)).2]
    have sP : (P.map z₀).sum = (P.map z).sum := by
      rw [List.map_congr_left fun x hx => f3 x (mPQ x (Or.inl hx)).1 (mPQ x (Or.inl hx)).2]
    have sQ : (Q.map z₀).sum = (Q.map z).sum := by
      rw [List.map_congr_left fun x hx => f3 x (mPQ x (Or.inr hx)).1 (mPQ x (Or.inr hx)).2]
    have hu := hzv (base d)
    rw [e1] at hu
    simp only [List.map_append, List.sum_append] at hu
    obtain ⟨b, hb, hw⟩ := hL.exists_corner z₀ hz₀ fun w => by
      by_cases h1 : w = base d
      · subst h1
        rw [hAB]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, sA, sB, f1, t]
        linarith
      · by_cases h2 : w = base (τ d)
        · subst h2
          rw [hPQ]
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, sP, sQ, f2, t]
          linarith
        · have h3 := hzv w
          rw [e3 w h1 h2] at h3
          rw [← h3]
          congr 1
          refine List.map_congr_left fun x hx => f3 x ?_ ?_
          · rintro rfl
            exact h1 ((hL.mem_iff w _).1 hx).2.symm
          · rintro rfl
            exact h2 ((hL.mem_iff w _).1 hx).2.symm
    refine ⟨b, fun x hx => ?_, fun w => ?_⟩
    · rw [hb x hx.1, f3 x hx.2.1 hx.2.2]
    · by_cases h1 : w = base d
      · subst h1
        rw [e1]
        obtain ⟨s, hs⟩ := hw (base d)
        obtain ⟨s', hs'⟩ := hw (base (τ d))
        rw [hAB, cornerWalk_append, cornerWalk_cons, sA, f1] at hs
        rw [hPQ, cornerWalk_append, cornerWalk_cons, sP, f2] at hs'
        obtain ⟨hA, hbd, hB⟩ := hs
        obtain ⟨hP, hbd', hQ⟩ := hs'
        have hdb := hb d hd
        rw [f1, hbd, hbd'] at hdb
        refine ⟨s, ?_⟩
        rw [cornerWalk_append, cornerWalk_append, cornerWalk_append]
        refine ⟨(cornerWalk_congr
          (fun x hx => f3 x (mAB x (Or.inl hx)).1 (mAB x (Or.inl hx)).2) _).1 hA, ?_, ?_, ?_⟩
        · refine (cornerWalk_congr
            (fun x hx => f3 x (mPQ x (Or.inr hx)).1 (mPQ x (Or.inr hx)).2) _).1 ?_
          convert hQ using 1
          linarith
        · refine (cornerWalk_congr
            (fun x hx => f3 x (mPQ x (Or.inl hx)).1 (mPQ x (Or.inl hx)).2) _).1 ?_
          convert hP using 1
          simp only [t] at hdb
          linarith
        · refine (cornerWalk_congr
            (fun x hx => f3 x (mAB x (Or.inr hx)).1 (mAB x (Or.inr hx)).2) _).1 ?_
          convert hB using 1
          simp only [t]
          linarith
      · by_cases h2 : w = base (τ d)
        · subst h2
          rw [e2]
          exact ⟨0, trivial⟩
        · rw [e3 w h1 h2]
          obtain ⟨s, hs⟩ := hw w
          refine ⟨s, (cornerWalk_congr (fun x hx => f3 x ?_ ?_) _).1 hs⟩
          · rintro rfl
            exact h1 ((hL.mem_iff w _).1 hx).2.symm
          · rintro rfl
            exact h2 ((hL.mem_iff w _).1 hx).2.symm

end FurtherNotions
