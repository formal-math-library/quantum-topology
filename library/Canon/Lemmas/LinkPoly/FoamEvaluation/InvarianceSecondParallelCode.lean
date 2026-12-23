/-
The second move with two strands running the same way, read on drawn diagrams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdLocalCode

/-!
# The parallel second move on drawn diagrams

Two strands that run the same way bound a bigon between two crossings of opposite signs: the arcs
after the first crossing lead to the second one, each to the other side.  Removing the bigon
passes over the four passages at the two crossings; a passage that is then joined to itself
closes up into a component without crossings.

* `GlFoam.passOverList`, `GlFoam.closedCount`: passing over points of a permutation.
* `GlFoam.DrawnDiagram.IsParallelBigon`: two crossings that bound such a bigon.
* `GlFoam.DrawnDiagram.SecondParallelMatch`: two diagrams that differ by the move.
* `GlFoam.DrawnDiagram.exists_secondParallelMatch_of_move`: it is read from codes.
-/

namespace GlFoam

open Diagram

section PassOver

variable {α δ : Type*} [DecidableEq α]

/-- The permutation that passes over the point `u`: what led to `u` leads to where `u` led, and
`u` stays. -/
def passOver (π : Equiv.Perm α) (u : α) : Equiv.Perm α := Equiv.swap u (π u) * π

/-- The value of a permutation that passes over a point. -/
theorem passOver_apply (π : Equiv.Perm α) (u x : α) :
    passOver π u x = if x = u then u else if π x = u then π u else π x := by
  simp only [passOver, Equiv.Perm.mul_apply, Equiv.swap_apply_def, EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> simp_all

/-- Two points can be passed over in either order. -/
theorem passOver_comm (π : Equiv.Perm α) (u v : α) :
    passOver (passOver π u) v = passOver (passOver π v) u := by
  by_cases huv : u = v
  · rw [huv]
  have hab : π u ≠ π v := π.injective.ne huv
  simp only [passOver, Equiv.Perm.mul_apply, ← mul_assoc]
  congr 1
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  grind

/-- The number of the points, passed over one after the other, that close up. -/
def closedCount : Equiv.Perm α → List α → ℕ
  | _, [] => 0
  | π, u :: l => (if π u = u then 1 else 0) + closedCount (passOver π u) l

/-- The permutation that passes over all the points of a list. -/
def passOverList (π : Equiv.Perm α) (l : List α) : Equiv.Perm α := l.foldl passOver π

/-- The order of the points does not matter. -/
theorem passOverList_perm {l l' : List α} (h : l.Perm l') :
    ∀ π : Equiv.Perm α, passOverList π l = passOverList π l' ∧
      closedCount π l = closedCount π l' := by
  induction h with
  | nil => exact fun _ => ⟨rfl, rfl⟩
  | cons u _ ih =>
    exact fun π => ⟨(ih (passOver π u)).1, by rw [closedCount, closedCount, (ih (passOver π u)).2]⟩
  | swap u v l =>
    intro π
    refine ⟨by simp only [passOverList, List.foldl_cons, passOver_comm], ?_⟩
    rw [closedCount, closedCount, closedCount, closedCount, passOver_comm π v u, ← add_assoc,
      ← add_assoc]
    congr 1
    by_cases huv : u = v
    · rw [huv]
    have hab : π u ≠ π v := π.injective.ne huv
    simp only [passOver, Equiv.Perm.mul_apply]
    simp only [Equiv.swap_apply_def]
    grind
  | trans _ _ ih₁ ih₂ => exact fun π => ⟨(ih₁ π).1.trans (ih₂ π).1, (ih₁ π).2.trans (ih₂ π).2⟩

/-- The pairing `e` joins the way out of a point to the way into its image. -/
def PairsAlong (e : δ → δ) (o i : α → δ) (π : Equiv.Perm α) : Prop :=
  ∀ p, e (o p) = i (π p) ∧ e (i (π p)) = o p

/-- Cutting out the way in and the way out of a point passes over it. -/
theorem PairsAlong.detach [DecidableEq δ] {e : δ → δ} {o i : α → δ} {π : Equiv.Perm α}
    (h : PairsAlong e o i π) (ho : Function.Injective o) (hi : Function.Injective i)
    (hoi : ∀ p q, o p ≠ i q) {a b : δ} (u : α)
    (hab : (a = o u ∧ b = i u) ∨ (a = i u ∧ b = o u)) :
    PairsAlong (Diagram.detach e a b) o i (passOver π u) ∧ (e a = b ↔ π u = u) := by
  have hback : ∀ q, e (i q) = o (π.symm q) := fun q => by simpa using (h (π.symm q)).2
  have so : ∀ x y p, Equiv.swap (o x) (o y) (i p) = i p := fun x y p =>
    Equiv.swap_apply_of_ne_of_ne (hoi _ _).symm (hoi _ _).symm
  have si : ∀ x y p, Equiv.swap (i x) (i y) (o p) = o p := fun x y p =>
    Equiv.swap_apply_of_ne_of_ne (hoi _ _) (hoi _ _)
  have hinv : ∀ q, π.symm (passOver π u q) = Equiv.swap u (π.symm u) q := fun q => by
    rw [passOver_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all [Equiv.eq_symm_apply, Equiv.symm_apply_eq]
  have hmul : ∀ q, π (Equiv.swap u (π.symm u) q) = passOver π u q := fun q => by
    rw [← hinv, Equiv.apply_symm_apply]
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨fun p => ⟨?_, ?_⟩, by rw [(h u).1, hi.eq_iff]⟩
    · simp only [Diagram.detach, hback, ho.swap_apply, (h _).1, so, hmul]
    · simp only [Diagram.detach, hback, so, ho.swap_apply, hinv, Equiv.swap_apply_self]
  · refine ⟨fun p => ⟨?_, ?_⟩, by rw [hback, ho.eq_iff, Equiv.symm_apply_eq, eq_comm]⟩
    · simp only [Diagram.detach, (h _).1, si, hi.swap_apply, passOver, Equiv.Perm.mul_apply]
    · simp only [Diagram.detach, (h _).1, hi.swap_apply, passOver, Equiv.Perm.mul_apply,
        Equiv.swap_apply_self, (h _).2, si]

end PassOver

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- The crossings `first` and `last` bound a bigon of two strands running the same way: the arc
after either strand of the first crossing leads to the other side of the last one, and the two
crossings have opposite signs. -/
structure IsParallelBigon (first last : Fin D.numCrossings) : Prop where
  /-- The crossings are different. -/
  ne : first ≠ last
  /-- The two arcs between them. -/
  arc : ∀ l, D.arcEnd (first, l) = (last, !l)
  /-- One strand is on top at both crossings. -/
  positive_iff : D.IsPositive last ↔ ¬ D.IsPositive first

/-- The four passages at two crossings. -/
def bigonPassages (first last : Fin D.numCrossings) : List (Fin D.numCrossings × Bool) :=
  [(first, true), (first, false), (last, true), (last, false)]

/-- Two drawn diagrams that differ by a parallel second move: `D'` is `D` with the bigon removed,
its arcs passing over the four passages there and those of them that close up being new components
without crossings. -/
structure SecondParallelMatch (D D' : DrawnDiagram) where
  /-- The crossing met first. -/
  first : Fin D.numCrossings
  /-- The crossing met last. -/
  last : Fin D.numCrossings
  /-- They bound a bigon. -/
  bigon : D.IsParallelBigon first last
  /-- The crossing of `D` that a crossing of `D'` is. -/
  crossing : Fin D'.numCrossings → Fin D.numCrossings
  /-- Different crossings are different. -/
  crossing_injective : Function.Injective crossing
  /-- They are the crossings outside the bigon. -/
  exists_crossing_iff : ∀ c, (∃ x, crossing x = c) ↔ c ≠ first ∧ c ≠ last
  /-- Their signs are kept. -/
  positive_iff : ∀ x, D.IsPositive (crossing x) ↔ D'.IsPositive x
  /-- The arcs of `D'` are those of `D` passing over the bigon. -/
  arcEnd_map : ∀ x, passOverList D.arcPerm (D.bigonPassages first last) (Prod.map crossing id x) =
    Prod.map crossing id (D'.arcEnd x)
  /-- The components without crossings. -/
  card_loop : Nat.card D'.PlainLoop =
    Nat.card D.PlainLoop + closedCount D.arcPerm (D.bigonPassages first last)

/-- The darts by which a code comes in differ, as those by which it goes out do. -/
theorem dart_injective {P : PD} {o : P.Orientation} {k : P.Crossing → ZMod 4}
    (hin : ∀ x, o.out (x, k x) = false ∧ o.out (x, k x + 1) = false) :
    Function.Injective (inDart P k) ∧ Function.Injective (outDart P k) ∧
      ∀ p q, outDart P k p ≠ inDart P k q := by
  refine ⟨?_, ?_, fun p q h => ?_⟩
  · rintro ⟨x, u⟩ ⟨y, v⟩ h
    simp only [inDart, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    revert h
    simp only [add_right_inj, Prod.mk.injEq, true_and]
    cases u <;> cases v <;> decide
  · rintro ⟨x, u⟩ ⟨y, v⟩ h
    simp only [outDart, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    revert h
    simp only [add_right_inj, Prod.mk.injEq, true_and]
    cases u <;> cases v <;> decide
  · have h' := congrArg o.out h
    simp [(out_inDart hin p).2, (out_inDart hin q).1] at h'

/-- Pulling the two strands at a crossing straight passes over the two passages there. -/
theorem joins_straightened_cons {P : PD} {o : P.Orientation} {k : P.Crossing → ZMod 4}
    (hin : ∀ x, o.out (x, k x) = false ∧ o.out (x, k x + 1) = false)
    {π : Equiv.Perm (P.Crossing × Bool)} {cs : List P.Crossing}
    (h : PairsAlong (P.straightened cs) (outDart P k) (inDart P k) π) (c : P.Crossing) :
    PairsAlong (P.straightened (c :: cs)) (outDart P k) (inDart P k)
        (passOverList π [(c, true), (c, false)]) ∧
      P.closedStrands (c :: cs) =
        P.closedStrands cs + closedCount π [(c, true), (c, false)] := by
  obtain ⟨hi, ho, hoi⟩ := dart_injective hin
  obtain ⟨l₀, e₀, e₁⟩ : ∃ l : Bool,
      (((c, 0) : P.Dart) = outDart P k (c, l) ∧ (c, 2) = inDart P k (c, l) ∨
        ((c, 0) : P.Dart) = inDart P k (c, l) ∧ (c, 2) = outDart P k (c, l)) ∧
      (((c, 1) : P.Dart) = outDart P k (c, !l) ∧ (c, 3) = inDart P k (c, !l) ∨
        ((c, 1) : P.Dart) = inDart P k (c, !l) ∧ (c, 3) = outDart P k (c, !l)) := by
    simp only [inDart, outDart, Prod.mk.injEq, true_and]
    generalize k c = j
    revert j
    decide
  obtain ⟨h₁, c₁⟩ := h.detach ho hi hoi (c, l₀) e₀
  obtain ⟨h₂, c₂⟩ := h₁.detach ho hi hoi (c, !l₀) e₁
  have hperm : [(c, true), (c, false)].Perm [(c, l₀), (c, !l₀)] := by
    cases l₀
    · exact List.Perm.swap _ _ _
    · exact List.Perm.refl _
  rw [(passOverList_perm hperm π).1, (passOverList_perm hperm π).2]
  refine ⟨h₂, ?_⟩
  simp only [PD.closedStrands, closedCount, c₁, c₂]
  omega

/-- **The move read on drawings.**  A code with a parallel bigon erased gives two diagrams that
differ by the parallel second move. -/
theorem IsCodedBy.exists_secondParallelMatch {D D' : DrawnDiagram} {P P' : PD}
    {o : P.Orientation} {o' : P'.Orientation} (h : D.IsCodedBy P o) (h' : D'.IsCodedBy P' o')
    {a b : P.Dart} (hne : a.1 ≠ b.1) (hab : P.edge (P.rot a) = b) (hba : P.edge (P.rot b) = a)
    (hover : P.isOver a ≠ P.isOver b) (hout : o.out a ≠ o.out b)
    (herase : P.ErasesCarrying [a.1, b.1] P' o.out o'.out) :
    Nonempty (SecondParallelMatch D D') := by
  obtain ⟨σ, k, hin, hpos, harc, hloops⟩ := h
  obtain ⟨σ', k', hin', hpos', harc', hloops'⟩ := h'
  obtain ⟨f, r, ⟨hl, hf, hrange, hedge, hover'⟩, hdir⟩ := herase
  obtain ⟨hi, ho, hoi⟩ := dart_injective hin
  let π : Equiv.Perm (P.Crossing × Bool) :=
    ((σ.prodCongr (Equiv.refl Bool)).trans D.arcPerm).trans (σ.prodCongr (Equiv.refl Bool)).symm
  have hjoins : PairsAlong (P.straightened []) (outDart P k) (inDart P k) π := fun p => by
    have e : P.edge (outDart P k p) = inDart P k (π p) := edge_arcEnd harc p.1 p.2
    refine ⟨e, ?_⟩
    show P.edge _ = _
    rw [← e, P.edge_edge]
  -- the bigon
  obtain ⟨A, B, hperm, hAB, hA, hsign⟩ : ∃ A B : P.Crossing, [a.1, b.1].Perm [A, B] ∧ A ≠ B ∧
      (∀ l, π (A, l) = (B, !l)) ∧ P.isOver (A, k A) = !P.isOver (B, k B) := by
    suffices key : ∀ a b : P.Dart, a.1 ≠ b.1 → P.edge (P.rot a) = b → P.edge (P.rot b) = a →
        P.isOver a ≠ P.isOver b → o.out a = true → o.out b = false →
        ∃ A B : P.Crossing, [a.1, b.1].Perm [A, B] ∧ A ≠ B ∧ (∀ l, π (A, l) = (B, !l)) ∧
          P.isOver (A, k A) = !P.isOver (B, k B) by
      cases ha : o.out a <;> cases hb : o.out b
      case false.false => simp [ha, hb] at hout
      case true.true => simp [ha, hb] at hout
      case true.false => exact key a b hne hab hba hover ha hb
      case false.true =>
        obtain ⟨A, B, hp, hrest⟩ := key b a hne.symm hba hab hover.symm hb ha
        exact ⟨A, B, (List.Perm.swap _ _ _).trans hp, hrest⟩
    intro a b hne hab hba hover ha hb
    have hra : o.out (P.rot a) = true := by
      have := o.out_edge (P.rot a)
      rw [hab, hb] at this
      simpa using this.symm
    have hrb : o.out (P.rot b) = false := by
      have := o.out_edge (P.rot b)
      rw [hba, ha] at this
      simpa using this.symm
    have ea : a = outDart P k (a.1, true) := by
      have e := eq_inDart_or_outDart hin a
      simp only [ha, reduceCtorEq, false_and, true_and, false_or] at e
      refine e.resolve_right fun e => ?_
      rw [e, (rot_inDart P k a.1).2.2.2, (out_inDart hin _).1] at hra
      simp at hra
    have eb : b = inDart P k (b.1, true) := by
      have e := eq_inDart_or_outDart hin b
      simp only [hb, reduceCtorEq, false_and, true_and, or_false] at e
      refine e.resolve_right fun e => ?_
      rw [e, (rot_inDart P k b.1).2.1, (out_inDart hin _).2] at hrb
      simp at hrb
    refine ⟨a.1, b.1, List.Perm.refl _, hne, fun l => hi ?_, ?_⟩
    · rw [← (hjoins _).1]
      show P.edge _ = _
      cases l
      · rw [Bool.not_false, ← (rot_inDart P k a.1).2.2.1, ← ea, hab]
        exact eb
      · rw [Bool.not_true, ← (rot_inDart P k b.1).1, ← ea, ← eb]
        conv_lhs => rw [← hba]
        exact P.edge_edge _
    · have hb' : P.isOver (b.1, k b.1) = P.isOver b := by
        conv_rhs => rw [eb]
        simp [inDart]
      have ha' : P.isOver (a.1, k a.1) = P.isOver a := by
        have e₁ := P.isOver_rot a.1 (k a.1)
        have e₂ := P.isOver_rot a.1 (k a.1 + 1)
        conv_rhs => rw [ea]
        simp only [outDart, cond_true]
        rw [show (k a.1 + 2 : ZMod 4) = k a.1 + 1 + 1 by ring, e₂, e₁, Bool.not_not]
      rw [ha', hb']
      revert hover
      cases P.isOver a <;> cases P.isOver b <;> simp
  -- the erasure
  obtain ⟨hj₁, hc₁⟩ := joins_straightened_cons hin hjoins b.1
  obtain ⟨hj, hc⟩ := joins_straightened_cons hin hj₁ a.1
  obtain ⟨hlist, hcount⟩ := passOverList_perm
    (l := [(b.1, true), (b.1, false), (a.1, true), (a.1, false)])
    (l' := [(A, true), (A, false), (B, true), (B, false)])
    (((List.Perm.swap _ _ _).trans hperm).flatMap_right fun c => [(c, true), (c, false)]) π
  have hclosed : P.closedStrands [a.1, b.1] =
      closedCount π [(A, true), (A, false), (B, true), (B, false)] := by
    rw [hc, hc₁, ← hcount, show P.closedStrands [] = 0 from rfl]
    simp only [closedCount, passOverList, List.foldl_cons, List.foldl_nil]
    simp only [zero_add, add_zero, add_assoc]
    rfl
  have hconj : ∀ l : List (P.Crossing × Bool), ∀ π : Equiv.Perm (P.Crossing × Bool),
      ∀ π' : Equiv.Perm (Fin D.numCrossings × Bool),
      (∀ x, π' (Prod.map σ id x) = Prod.map σ id (π x)) →
        (∀ x, passOverList π' (l.map (Prod.map σ id)) (Prod.map σ id x) =
          Prod.map σ id (passOverList π l x)) ∧
          closedCount π' (l.map (Prod.map σ id)) = closedCount π l := by
    have inj : Function.Injective (Prod.map σ (id : Bool → Bool)) :=
      σ.injective.prodMap Function.injective_id
    intro l
    induction l with
    | nil => exact fun π π' h => ⟨h, rfl⟩
    | cons u l ih =>
      intro π π' h
      have hu : ∀ x, passOver π' (Prod.map σ id u) (Prod.map σ id x) =
          Prod.map σ id (passOver π u x) := fun x => by
        simp only [passOver_apply, h, inj.eq_iff]
        split_ifs <;> rfl
      refine ⟨(ih _ _ hu).1, ?_⟩
      simp only [List.map_cons, closedCount, h, inj.eq_iff, (ih _ _ hu).2]
  obtain ⟨hmap, hmapCount⟩ := hconj [(A, true), (A, false), (B, true), (B, false)] π D.arcPerm
    fun x => by
      show _ = (σ.prodCongr (Equiv.refl Bool)) ((σ.prodCongr (Equiv.refl Bool)).symm _)
      rw [Equiv.apply_symm_apply]
      rfl
  have hk : ∀ x, k (f x) = k' x + r x := fun x => by
    refine eq_of_out_false o (f x) (hin _).1 (hin _).2 ?_ ?_
    · rw [hdir, (hin' x).1]
    · rw [add_right_comm, hdir, (hin' x).2]
  refine ⟨⟨σ A, σ B, ⟨σ.injective.ne hAB, fun l => ?_, ?_⟩, fun x => σ (f (σ'.symm x)),
    σ.injective.comp (hf.comp σ'.symm.injective), fun c => ?_, fun x => ?_, fun x => ?_, ?_⟩⟩
  · have := congrArg (σ.prodCongr (Equiv.refl Bool)) (hA l)
    simp only [π, Equiv.trans_apply, Equiv.apply_symm_apply] at this
    exact this
  · rw [← hpos, ← hpos, hsign]
    simp
  · obtain ⟨c, rfl⟩ := σ.surjective c
    simp only [EmbeddingLike.apply_eq_iff_eq, ne_eq]
    have := hrange c
    rw [hperm.mem_iff] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false, ne_eq] at this
    constructor
    · rintro ⟨x, rfl⟩
      exact not_or.1 fun h => this.1 h _ rfl
    · intro hc
      by_contra hx
      exact (not_or.2 hc) (this.2 fun x hfx => hx ⟨σ' x, by simpa using hfx⟩)
  · obtain ⟨x, rfl⟩ := σ'.surjective x
    rw [Equiv.symm_apply_apply, ← hpos, ← hpos', hk, hover']
  · obtain ⟨x, l⟩ := x
    obtain ⟨x, rfl⟩ := σ'.surjective x
    simp only [bigonPassages, Prod.map_apply, Equiv.symm_apply_apply, id_eq]
    refine (hmap (f x, l)).trans ?_
    rw [← hlist]
    have e₁ := (hj (f x, l)).1
    have e₂ := hedge x (k' x + bif l then 2 else 3)
    rw [edge_arcEnd harc' x l, add_right_comm, ← hk] at e₂
    have e₃ := e₁.symm.trans e₂
    simp only at e₃
    rw [add_right_comm, ← hk] at e₃
    exact congrArg (Prod.map σ id) (hi (a₂ := (_, _)) e₃)
  · rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← hloops, ← hloops', hl, hclosed]
    exact congrArg (P.loops + ·) hmapCount.symm

/-- A parallel second move gives diagrams that differ by the move read on drawings. -/
theorem exists_secondParallelMatch_of_move {D D' : DrawnDiagram} {P P' : PD} {o : P.Orientation}
    {o' : P'.Orientation} {firstPositive : Bool} (h : D.IsCodedBy P o) (h' : D'.IsCodedBy P' o')
    (hmove : PD.IsOrientedReidemeisterMove (.inr (.inl (true, firstPositive))) ⟨P, o⟩ ⟨P', o'⟩) :
    Nonempty (SecondParallelMatch D D') ∨ Nonempty (SecondParallelMatch D' D) := by
  rcases hmove with ⟨⟨⟨a, b, hne, hab, hba, ha, hb, hpar, -, he⟩, -⟩, -⟩ |
    ⟨⟨⟨a, b, hne, hab, hba, ha, hb, hpar, -, he⟩, -⟩, -⟩
  · exact .inr (h'.exists_secondParallelMatch h hne hab hba 
      (fun e => Bool.false_ne_true (hb.symm.trans (e.symm.trans ha))) (hpar.1 rfl) he)
  · exact .inl (h.exists_secondParallelMatch h' hne hab hba 
      (fun e => Bool.false_ne_true (hb.symm.trans (e.symm.trans ha))) (hpar.1 rfl) he)

end DrawnDiagram

end GlFoam
