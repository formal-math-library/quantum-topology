/-
The ends of the edges of a ciliated graph at a vertex, and the sorting of the ends of two edges.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.FirstOrder
import Canon.Lemmas.FurtherTheory.FockRosly.MergedProduct

/-!
# The ends of edges at a vertex

The ends of two edges at a vertex of a ciliated graph come in one order. Crossing the ends of the
second edge over those of the first that come after them puts the first edge before the second.

## Main definitions

* `FurtherTheory.FockRosly.endOrder Γ e`: the two ends of an edge in their order.
* `FurtherTheory.FockRosly.endsAt Γ u e`: those at the vertex `u`.
-/

open Combinatorics DefectTQFT.FockRosly

noncomputable section

namespace FurtherTheory.FockRosly

variable {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H)

open Classical in
/-- The ends of the edge `e`, where `false` is the source and `true` the target: the source first
when it comes before the target at a common vertex, and the target first otherwise. -/
def endOrder (e : H) : List Bool :=
  if Γ.Before (Γ.edgeEnd e false) (Γ.edgeEnd e true) then [false, true] else [true, false]

open Classical in
/-- The ends of the edge `e` at the vertex `u`, in their order. -/
def endsAt (u : V) (e : H) : List Bool :=
  (endOrder Γ e).filter fun a => Γ.vert (Γ.edgeEnd e a) = u

/-- The end `b` of the edge `f` is to cross the end `a` of the edge `e`: it comes first at a common
vertex, or both are the same target. -/
def IsCrossed (e f : H) (b a : Bool) : Prop :=
  Γ.Before (Γ.edgeEnd f b) (Γ.edgeEnd e a) ∨ (b = true ∧ Γ.edgeEnd f b = Γ.edgeEnd e a)

variable {Γ}

/-- The order of the half-edges at a vertex is transitive. -/
theorem before_trans {a b c : H} (h : Γ.Before a b) (h' : Γ.Before b c) : Γ.Before a c := by
  obtain ⟨hab, h₁⟩ := h
  obtain ⟨hbc, h₂⟩ := h'
  rw [order_lt_congr Γ hbc] at h₁
  let _ := Γ.order (Γ.vert c)
  exact ⟨hab.trans hbc, lt_trans h₁ h₂⟩

/-- Of two different half-edges at one vertex, one comes before the other. -/
theorem before_of_not_before {a b : H} (hne : a ≠ b) (hv : Γ.vert a = Γ.vert b)
    (h : ¬Γ.Before a b) : Γ.Before b a := by
  let _ := Γ.order (Γ.vert b)
  rcases lt_or_gt_of_ne (show (⟨a, hv⟩ : {x : H // Γ.vert x = Γ.vert b}) ≠ ⟨b, rfl⟩ from
    fun e => hne (congrArg Subtype.val e)) with h' | h'
  · exact absurd ⟨hv, h'⟩ h
  · exact ⟨hv.symm, (order_lt_congr Γ hv _ _ _ _).2 h'⟩

theorem IsCrossed.vert_eq {e f : H} {b a : Bool} (h : IsCrossed Γ e f b a) :
    Γ.vert (Γ.edgeEnd f b) = Γ.vert (Γ.edgeEnd e a) :=
  h.elim (fun h => h.1) fun h => congrArg Γ.vert h.2

theorem IsCrossed.before {e f : H} {b a a' : Bool} (h : IsCrossed Γ e f b a)
    (ha : Γ.Before (Γ.edgeEnd e a) (Γ.edgeEnd e a')) : IsCrossed Γ e f b a' :=
  .inl (h.elim (fun h => before_trans h ha) fun h => h.2 ▸ ha)

theorem IsCrossed.before' {e f : H} {b b' a : Bool} (h : IsCrossed Γ e f b' a)
    (hb : Γ.Before (Γ.edgeEnd f b) (Γ.edgeEnd f b')) : IsCrossed Γ e f b a :=
  .inl (h.elim (fun h => before_trans hb h) fun h => h.2 ▸ hb)

theorem nodup_endOrder (e : H) : (endOrder Γ e).Nodup := by
  unfold endOrder
  split_ifs <;> decide

theorem nodup_endsAt (u : V) (e : H) : (endsAt Γ u e).Nodup :=
  (nodup_endOrder e).filter _

/-- The ends of an edge that meet one vertex are listed in their order there. -/
theorem pairwise_endOrder (e : H) : (endOrder Γ e).Pairwise fun a a' =>
    Γ.vert (Γ.edgeEnd e a) = Γ.vert (Γ.edgeEnd e a') →
      Γ.Before (Γ.edgeEnd e a) (Γ.edgeEnd e a') := by
  unfold endOrder
  split_ifs with h
  · simp [h]
  · have := fun hv => before_of_not_before (a := Γ.edgeEnd e false) (b := Γ.edgeEnd e true)
      (Γ.flip_ne e).symm hv h
    simpa using fun hv => this hv.symm

theorem vert_of_mem_endsAt {u : V} {e : H} {a : Bool} (h : a ∈ endsAt Γ u e) :
    Γ.vert (Γ.edgeEnd e a) = u := by
  classical
  simpa using (List.mem_filter.1 h).2

open Classical in
/-- An increasing condition cuts a list into the elements that fail it and those that meet it. -/
theorem filter_not_append_filter {α : Type*} {P : α → Prop} {A : List α}
    (h : A.Pairwise fun a a' => P a → P a') : A.filter (¬P ·) ++ A.filter (P ·) = A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    obtain ⟨ha, hA⟩ := List.pairwise_cons.1 h
    by_cases hP : P a
    · have : ∀ x ∈ a :: A, P x := List.forall_mem_cons.2 ⟨hP, fun x hx => ha x hx hP⟩
      rw [List.filter_eq_nil_iff.2 (by simpa using this), List.nil_append,
        List.filter_eq_self.2 (by simpa using this)]
    · rw [List.filter_cons_of_pos (by simpa using hP), List.filter_cons_of_neg (by simpa using hP),
        List.cons_append, ih hA]

variable {R : Type*} [Monoid R] {M N : Bool → R} {c : Bool → Bool → R}

open Classical in
variable (Γ) in
/-- The crossings of the ends of `f` over the ends of `e` that come after them. -/
def sorting (c : Bool → Bool → R) (e f : H) : R :=
  ((endOrder Γ f).map fun b => pass c b ((endOrder Γ e).filter (IsCrossed Γ e f b ·))).prod

/-- The product of a list of crossings, taken by the second end from the last to the first. -/
theorem prod_reverse_flatMap (L : List Bool) (A : Bool → List Bool) :
    ((L.reverse.flatMap fun b => (A b).map fun a => (a, b)).map fun q => c q.1 q.2).reverse.prod =
      (L.map fun b => pass c b (A b)).prod := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.map_append, List.reverse_append,
      List.prod_append, ih, List.map_cons, List.prod_cons]
    simp [pass, Function.comp_def]

/-- The crossings turn the product of the ends of two edges at a vertex, in the order of the
vertex, into the product of the ends of the first edge and of those of the second. -/
theorem sorting_mul (h : ∀ a b, c a b * (N b * M a) = M a * N b * c a b)
    (hM : ∀ a b a', a' ≠ a → Commute (c a b) (M a'))
    (hN : ∀ a b b', b' ≠ b → Commute (c a b) (N b')) (u : V) (e f : H) :
    sorting Γ c e f * merge (IsCrossed Γ e f) M N (endsAt Γ u e) (endsAt Γ u f) =
      ((endsAt Γ u e).map M).prod * ((endsAt Γ u f).map N).prod * sorting Γ c e f := by
  classical
  have hu {a} (ha : a ∈ endsAt Γ u e) := vert_of_mem_endsAt ha
  refine prod_mul_merge h hM hN (nodup_endOrder f) (nodup_endsAt u e) (fun b _ => ?_) ?_
    (fun b _ hb => ?_) fun b _ hb => ⟨fun a ha => ?_, fun b' hb' => ?_⟩
  · exact filter_not_append_filter (((pairwise_endOrder e).filter _).imp_of_mem
      fun ha ha' h h' => h'.before (h ((hu ha).trans (hu ha').symm)))
  · exact (pairwise_endOrder f).imp fun h hb a ha h' =>
      h'.before' (h (hb.trans ((hu ha).symm.trans h'.vert_eq.symm)))
  · rw [endsAt, List.filter_filter]
    refine congrArg _ (List.filter_congr fun a _ => ?_)
    by_cases hp : IsCrossed Γ e f b a
    · simp [hp, ← hp.vert_eq, hb]
    · simp [hp]
  · refine commute_pass fun a' ha' => hM a' b a fun e => hb ?_
    have := (List.mem_filter.1 ha').2
    rw [decide_eq_true_eq] at this
    rw [this.vert_eq, ← e, hu ha]
  · exact commute_pass fun a _ => hN a b b' fun e => hb (e ▸ hb')

/-- For two different edges the order at a vertex does not depend on which is named first. -/
theorem merge_isCrossed_comm {S : Set H} (hS : Γ.IsOrientation S) {e f : S} (hne : e ≠ f) (u : V) :
    merge (IsCrossed Γ e.1 f.1) M N (endsAt Γ u e.1) (endsAt Γ u f.1) =
      merge (IsCrossed Γ f.1 e.1) N M (endsAt Γ u f.1) (endsAt Γ u e.1) := by
  refine merge_comm fun a ha b hb => ?_
  have hu := (vert_of_mem_endsAt ha).trans (vert_of_mem_endsAt hb).symm
  have hab : Γ.edgeEnd e.1 a ≠ Γ.edgeEnd f.1 b := fun h => hne (edgeEnd_injective Γ hS h).1
  simp only [IsCrossed, hab, hab.symm, and_false, or_false]
  exact ⟨before_asymm Γ, before_of_not_before hab.symm hu.symm⟩

/-- At a vertex two copies of one edge have their sources in the order of the copies and their
targets in the opposite order. -/
theorem merge_isCrossed_self (u : V) (e : H) :
    merge (IsCrossed Γ e e) M N (endsAt Γ u e) (endsAt Γ u e) =
      ((endsAt Γ u e).map fun a => if a then N a * M a else M a * N a).prod := by
  classical
  have h₁ : IsCrossed Γ e e true true := .inr ⟨rfl, rfl⟩
  have h₂ : ¬IsCrossed Γ e e false false := fun h =>
    h.elim (fun h => before_ne Γ h rfl) fun h => Bool.false_ne_true h.1
  have h₃ : IsCrossed Γ e e false true ↔ Γ.Before (Γ.edgeEnd e false) (Γ.edgeEnd e true) := by
    simp [IsCrossed]
  unfold endsAt endOrder
  split_ifs with h <;> by_cases ht : Γ.vert (Γ.edgeEnd e true) = u <;>
    by_cases hs : Γ.vert (Γ.edgeEnd e false) = u <;>
    simp [ht, hs, merge, h₁, h₂, h₃, h, mul_assoc]

end FurtherTheory.FockRosly
