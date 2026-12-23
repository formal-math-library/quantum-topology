import Canon.Lemmas.Jacobi.Unfuse
import Canon.Lemmas.Jacobi.EquivalentClass
import Canon.Lemmas.Jacobi.LinkRelation
import Canon.Jacobi.SkeletonSpace
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.Abel

/-!
# AS and IHX follow from STU

For Jacobi diagrams on a skeleton of intervals and circles, all of whose components meet the
skeleton, the antisymmetry and IHX relations are consequences of the STU relations. So the space
of diagrams modulo STU alone, with equivalent diagrams identified, is `Jacobi.TangleSpace`.
-/

noncomputable section

namespace FurtherNotions.Stu

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram

variable {S : Type} {κ : S → SiteKind} {M : Type*} [AddCommGroup M]

/-- The function `f` on diagrams takes the same value on equivalent diagrams and satisfies the STU
relations. -/
structure IsStuInvariant (κ : S → SiteKind) (f : TangleDiagram S → M) : Prop where
  /-- Equivalent diagrams have the same value. -/
  equivalent : ∀ {D E : TangleDiagram S}, EquivalentAt κ D E → f E = f D
  /-- STU for two legs that follow each other. -/
  stu : ∀ (D : TangleDiagram S) {s : S} {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q),
    D.legs s = l₁ ++ p :: q :: l₂ →
      f (D.fuse p q hpq) = f D - f (D.permLegs (Equiv.swap p q))

/-- Identified presentations are equivalent. -/
theorem equivalentAt_of_iso {D E : TangleDiagram S} (h : Iso κ D E) : EquivalentAt κ D E := by
  obtain ⟨f, g, hg, hl⟩ := h
  refine ⟨f, g, fun _ => 0, fun x => ?_, hl⟩
  have key : E.graph.pair (turnMap f g (fun _ => 0) x) =
      turnMap f g (fun _ => 0) (D.graph.pair x) := by
    rw [turnMap_zero, turnMap_zero, Iso.pair_eq hg]
  exact key

section turn

variable {V W L N : Type*}

/-- The bijection of half-edges given by bijections of the trivalent vertices and of the legs and
a turn of the three slots at each trivalent vertex. -/
def turnEquiv (e : V ≃ W) (g : L ≃ N) (r : V → Fin 3) : HalfEdge V L ≃ HalfEdge W N where
  toFun := turnMap e g r
  invFun := turnMap e.symm g.symm fun w => -r (e.symm w)
  left_inv := turnMap_symm_turnMap e g r
  right_inv := turnMap_turnMap_symm e g r

/-- An exchange of two legs as an exchange of half-edges. -/
theorem turnEquiv_swap [DecidableEq V] [DecidableEq L] (a b : L) :
    turnEquiv (Equiv.refl V) (Equiv.swap a b) (fun _ => 0) =
      Equiv.swap (Sum.inr a) (Sum.inr b) := by
  refine Equiv.ext fun x => (turnMap_zero (Equiv.refl V) (Equiv.swap a b) x).trans ?_
  rcases x with ⟨v, i⟩ | l
  · exact (Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr).symm
  · exact (Sum.inr_injective.swap_apply a b l).symm

/-- A renaming with turns keeps a leg in every component. -/
theorem legLinked_map {G : Diagram V L} (h : LegLinked G) (e : V ≃ W) (g : L ≃ N)
    (r : V → Fin 3) : LegLinked (G.map (turnEquiv e g r)) := by
  intro w
  obtain ⟨v, rfl⟩ := e.surjective w
  obtain ⟨l, hl⟩ := h v
  refine ⟨g l, ?_⟩
  refine Linked.map (turnEquiv e g r) (fun x => map_pair_apply _ _ _) (fun x y hxy => ?_) hl
    (Sum.inl (v, 0)) (Sum.inr l) rfl rfl
  refine Linked.of_eq ?_
  rcases x with ⟨v, i⟩ | l <;> rcases y with ⟨w, j⟩ | m <;>
    simp only [vertexOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hxy
  · subst hxy; rfl
  · subst hxy; rfl

/-- A graph has a leg in every component exactly when a renamed and turned copy does. -/
theorem legLinked_map_iff {G : Diagram V L} (e : V ≃ W) (g : L ≃ N) (r : V → Fin 3) :
    LegLinked (G.map (turnEquiv e g r)) ↔ LegLinked G := by
  refine ⟨fun h => ?_, fun h => legLinked_map h e g r⟩
  have h' := legLinked_map h e.symm g.symm fun w => -r (e.symm w)
  rw [map_map] at h'
  convert h'
  refine Eq.symm ((congrArg (fun φ => G.map φ) (Equiv.ext fun x => ?_)).trans (map_refl G))
  exact turnMap_symm_turnMap e g r x

end turn

/-- The diagram `D` with another graph on its vertices and legs. -/
def withGraph (D : TangleDiagram S) (G : Diagram D.V D.L) (h : LegLinked G) : TangleDiagram S :=
  { D with
    graph := G
    linked_leg := h }

open Classical in
/-- The value of `f` on the diagram `D` with the graph `G` in place of its own, and `0` if some
component of `G` has no leg. -/
def val (f : TangleDiagram S → M) (D : TangleDiagram S) (G : Diagram D.V D.L) : M :=
  if h : LegLinked G then f (withGraph D G h) else 0

/-- The value with a graph that has a leg in every component. -/
theorem val_of_legLinked (f : TangleDiagram S → M) (D : TangleDiagram S) {G : Diagram D.V D.L}
    (h : LegLinked G) : val f D G = f (withGraph D G h) :=
  dif_pos h

/-- The value with the graph of the diagram itself. -/
theorem val_graph (f : TangleDiagram S → M) (D : TangleDiagram S) : val f D D.graph = f D :=
  dif_pos D.linked_leg

/-- Two exchanges of half-edges are undone in the opposite order. -/
theorem conj_conj_swap {V L : Type*} [DecidableEq V] [DecidableEq L] (G : Diagram V L)
    (a b c d : HalfEdge V L) :
    (G.conj (Equiv.swap a b * Equiv.swap c d)).conj (Equiv.swap c d * Equiv.swap a b) = G := by
  rw [← conj_mul, mul_assoc, Equiv.swap_mul_self_mul, Equiv.swap_mul_self, conj_one]

/-- The value on the diagram without the trivalent vertex `v`, as a function of its graph. -/
def valUnfuse (f : TangleDiagram S → M) (D : TangleDiagram S) {p : D.L} {v : D.V}
    (h : D.graph.pair (Sum.inr p) = Sum.inl (v, 0))
    (G : Diagram {u : D.V // u ≠ v} (Option D.L)) : M :=
  val f (D.unfuse p v h) G

/-- The value on the diagram without the trivalent vertices `v` and `w`, as a function of its
graph. -/
def valTwo (f : TangleDiagram S → M) (D : TangleDiagram S) {p : D.L} {v : D.V}
    (h : D.graph.pair (Sum.inr p) = Sum.inl (v, 0)) {w : {u : D.V // u ≠ v}}
    (hw : (D.graph.unfuse h).pair (Sum.inr (some p)) = Sum.inl (w, 0))
    (G : Diagram {u : {u : D.V // u ≠ v} // u ≠ w} (Option (Option D.L))) : M :=
  val f ((D.unfuse p v h).unfuse (some p) w hw) G

/-- The value on a diagram in which two half-edges at one vertex have exchanged their partners. -/
theorem val_swapSlots (f : TangleDiagram S → M) (D : TangleDiagram S) (v : D.V) (i j : Fin 3) :
    f (D.swapSlots v i j) =
      val f D (D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) :=
  (val_graph f (D.swapSlots v i j)).symm

/-- If the antisymmetry relation holds on the vertices and legs of `D`, it holds for every graph
on them. -/
theorem val_conj_slots (f : TangleDiagram S → M) (D : TangleDiagram S) (v : D.V) {i j : Fin 3}
    (h : ∀ (G : Diagram D.V D.L) (hG : LegLinked G),
      f ((withGraph D G hG).swapSlots v i j) = -f (withGraph D G hG)) (G : Diagram D.V D.L) :
    val f D (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) = -val f D G := by
  have key : ∀ G : Diagram D.V D.L, LegLinked G →
      LegLinked (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) := fun G hG u =>
    (hG u).imp fun _ => Linked.conj_swap_slots v i j
  by_cases hG : LegLinked G
  · rw [val_of_legLinked f D hG, ← h G hG, val_of_legLinked f D (key G hG)]
    rfl
  · rw [val, val, dif_neg hG, dif_neg fun h' => hG ?_, neg_zero]
    have := key _ h'
    rwa [← conj_mul, Equiv.swap_mul_self, conj_one] at this

/-- Removing a trivalent vertex commutes with an exchange of half-edges of the smaller graph. -/
theorem unfuse_conj_swap {V L : Type*} [DecidableEq V] [DecidableEq L] (G : Diagram V L) {p : L}
    {v : V} (h : G.pair (Sum.inr p) = Sum.inl (v, 0)) (a b : HalfEdge {u : V // u ≠ v} (Option L))
    (h' : (G.conj (Equiv.swap (unfuseEmb v p a) (unfuseEmb v p b))).pair (Sum.inr p) =
      Sum.inl (v, 0)) :
    (G.conj (Equiv.swap (unfuseEmb v p a) (unfuseEmb v p b))).unfuse h' =
      (G.unfuse h).conj (Equiv.swap a b) := by
  have hinj : Function.Injective (unfuseEmb v p) :=
    Function.LeftInverse.injective (unfuseInv_unfuseEmb v p)
  ext x
  apply hinj
  rw [unfuseEmb_unfuse_pair, map_pair, map_pair, Equiv.symm_swap, Equiv.symm_swap,
    hinj.swap_apply a b x, ← unfuseEmb_unfuse_pair G h, hinj.swap_apply]

/-- Exchanging half-edges other than the leg `p` and slot `0` of `v` keeps these joined. -/
theorem conj_swap_pair {V L : Type*} [DecidableEq V] [DecidableEq L] (G : Diagram V L) {p : L}
    {v : V} (h : G.pair (Sum.inr p) = Sum.inl (v, 0))
    (a b : HalfEdge {u : V // u ≠ v} (Option L)) :
    (G.conj (Equiv.swap (unfuseEmb v p a) (unfuseEmb v p b))).pair (Sum.inr p) =
      Sum.inl (v, 0) := by
  rw [map_pair, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (unfuseEmb_ne_leg v p a).symm
    (unfuseEmb_ne_leg v p b).symm, h, Equiv.swap_apply_of_ne_of_ne
    (unfuseEmb_ne_slot_zero v p a).symm (unfuseEmb_ne_slot_zero v p b).symm]

namespace IsStuInvariant

variable {f : TangleDiagram S → M} (hf : IsStuInvariant κ f)
include hf

/-- Renaming the vertices and the legs and turning the slots does not change the value. -/
theorem val_map {D E : TangleDiagram S} (e : D.V ≃ E.V) (g : D.L ≃ E.L) (r : D.V → Fin 3)
    (hlegs : ∀ s, E.legs s = (D.legs s).map g) (G : Diagram D.V D.L) :
    val f E (G.map (turnEquiv e g r)) = val f D G := by
  by_cases h : LegLinked G
  · rw [val_of_legLinked f D h, val_of_legLinked f E (legLinked_map h e g r)]
    exact hf.equivalent ⟨e, g, r, map_pair_apply (turnEquiv e g r) G,
      fun s => SiteKind.SameLegs.of_eq _ (hlegs s)⟩
  · rw [val, val, dif_neg h, dif_neg ((legLinked_map_iff e g r).not.mpr h)]

/-- Renaming the vertices and turning the slots does not change the value. -/
theorem val_turn (D : TangleDiagram S) (G : Diagram D.V D.L) (e : Equiv.Perm D.V)
    (r : D.V → Fin 3) : val f D (G.map (turnEquiv e (Equiv.refl _) r)) = val f D G :=
  hf.val_map e (Equiv.refl _) r (fun _ => (List.map_id _).symm) G

/-- Exchanging two legs in the lists is exchanging their partners. -/
theorem permLegs_swap (D : TangleDiagram S) (a b : D.L) :
    f (D.permLegs (Equiv.swap a b)) =
      val f D (D.graph.conj (Equiv.swap (Sum.inr a) (Sum.inr b))) := by
  have key := hf.val_map (D := D) (E := D.permLegs (Equiv.swap a b)) (Equiv.refl _)
    (Equiv.swap a b) (fun _ => 0) (fun _ => rfl)
    (D.graph.conj (Equiv.swap (Sum.inr a) (Sum.inr b)))
  rw [← key, ← val_graph f (D.permLegs (Equiv.swap a b))]
  refine congrArg (val f (D.permLegs (Equiv.swap a b))) ?_
  refine Eq.symm ((congrArg (fun φ => (D.graph.conj (Equiv.swap (Sum.inr a) (Sum.inr b))).map φ)
    (turnEquiv_swap a b)).trans ?_)
  rw [← conj, ← conj_mul, Equiv.swap_mul_self, conj_one]
  rfl

/-- STU read backwards, at a leg `p` whose edge ends in slot `0` of the trivalent vertex `v`, for
the diagram `D` with another graph. -/
theorem val_eq_sub (D : TangleDiagram S) {p : D.L} {v : D.V}
    (h₀ : D.graph.pair (Sum.inr p) = Sum.inl (v, 0)) {G : Diagram D.V D.L} (hG : LegLinked G)
    (h : G.pair (Sum.inr p) = Sum.inl (v, 0)) :
    val f D G = valUnfuse f D h₀ (G.unfuse h) - valUnfuse f D h₀
      ((G.unfuse h).conj (Equiv.swap (Sum.inr (some p)) (Sum.inr none))) := by
  obtain ⟨s, hs⟩ := D.legs_cover p
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hs
  set E : TangleDiagram S := (withGraph D G hG).unfuse p v h with hE
  have hlegs : E.legs s
      = l₁.flatMap (D.unfuseLegs p) ++ some p :: none :: l₂.flatMap (D.unfuseLegs p) := by
    change (D.legs s).flatMap (D.unfuseLegs p) = _
    rw [hl, List.flatMap_append, List.flatMap_cons]
    simp [unfuseLegs]
  rw [val_of_legLinked f D hG]
  refine (hf.equivalent (equivalentAt_of_iso (unfuse_fuse_iso (D := withGraph D G hG) h))).trans ?_
  exact (hf.stu E (Option.some_ne_none p) hlegs).trans
    (congrArg₂ (· - ·) (val_graph f E).symm (hf.permLegs_swap E (some p) none))

/-- Antisymmetry at a vertex joined to a leg. -/
theorem swapSlots_of_leg (D : TangleDiagram S) {p : D.L} {v : D.V}
    (h : D.graph.pair (Sum.inr p) = Sum.inl (v, 0)) : f (D.swapSlots v 1 2) = -f D := by
  have h₁ : (Sum.inl (v, 1) : HalfEdge D.V D.L) = unfuseEmb v p (Sum.inr none) := rfl
  have h₂ : (Sum.inl (v, 2) : HalfEdge D.V D.L) = unfuseEmb v p (Sum.inr (some p)) :=
    (if_pos rfl).symm
  have hG : LegLinked (D.graph.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)))) :=
    (D.swapSlots v 1 2).linked_leg
  have h' := conj_swap_pair D.graph h (Sum.inr none) (Sum.inr (some p))
  rw [← h₁, ← h₂] at h'
  have e := unfuse_conj_swap D.graph h (Sum.inr none) (Sum.inr (some p))
    (conj_swap_pair D.graph h _ _)
  simp only [← h₁, ← h₂] at e
  rw [val_swapSlots f, hf.val_eq_sub D h hG h', e, ← conj_mul, Equiv.swap_comm (Sum.inr none),
    Equiv.swap_mul_self, conj_one, ← val_graph f D, hf.val_eq_sub D h D.linked_leg h, neg_sub]

omit hf in
/-- Two exchanges of slots at a vertex differ by a turn. -/
theorem exists_turn_swap {V L : Type*} [DecidableEq V] [DecidableEq L] (v : V) {i j : Fin 3}
    (hij : i ≠ j) : ∃ r : V → Fin 3,
      (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) : Equiv.Perm (HalfEdge V L)) =
        turnEquiv (Equiv.refl V) (Equiv.refl L) r *
          Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ c, Equiv.swap i j c = Equiv.swap 1 2 c + b := by
    revert i j
    decide
  have h : ∀ (i j : Fin 3) (w : V) (c : Fin 3),
      (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) : Equiv.Perm (HalfEdge V L)) (Sum.inl (w, c)) =
        Sum.inl (w, if w = v then Equiv.swap i j c else c) := by
    intro i j w c
    by_cases hw : w = v
    · subst hw
      rw [if_pos rfl]
      exact Function.Injective.swap_apply (f := fun c => (Sum.inl (w, c) : HalfEdge V L))
        (fun a b hab => (Prod.ext_iff.mp (Sum.inl_injective hab)).2) i j c
    · rw [if_neg hw]
      exact Equiv.swap_apply_of_ne_of_ne (by simp [hw]) (by simp [hw])
  refine ⟨fun w => if w = v then b else 0, Equiv.ext fun x => ?_⟩
  rcases x with ⟨w, c⟩ | l
  · rw [Equiv.Perm.mul_apply, h, h]
    refine congrArg (fun c => (Sum.inl (w, c) : HalfEdge V L)) ?_
    by_cases hw : w = v
    · simp only [if_pos hw, hb]
    · simp only [if_neg hw, add_zero]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp),
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl

/-- **Antisymmetry follows from STU.** -/
theorem swapSlots (D : TangleDiagram S) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    f (D.swapSlots v i j) = -f D := by
  have main : ∀ (n : ℕ) (D : TangleDiagram S), Fintype.card D.V = n → ∀ (v : D.V) (i j : Fin 3),
      i ≠ j → f (D.swapSlots v i j) = -f D := by
    intro n
    induction n with
    | zero => exact fun D hD v => ((Fintype.card_eq_zero_iff.mp hD).false v).elim
    | succ n ih =>
      have step : ∀ (D : TangleDiagram S), Fintype.card D.V = n + 1 → ∀ (p : D.L) (u : D.V),
          D.graph.pair (Sum.inr p) = Sum.inl (u, 0) → ∀ (v : D.V) (i j : Fin 3),
          i ≠ j → f (D.swapSlots v i j) = -f D := by
        intro D hD p u h v i j hij
        by_cases huv : v = u
        · subst huv
          obtain ⟨r, hr⟩ := exists_turn_swap (L := D.L) v hij
          rw [val_swapSlots f, hr, conj_mul, conj, hf.val_turn, ← val_swapSlots f,
            hf.swapSlots_of_leg D h]
        · have hcard : Fintype.card {w : D.V // w ≠ u} = n := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hD]
            rfl
          have hU : ∀ G, valUnfuse f D h (G.conj (Equiv.swap (Sum.inl (⟨v, huv⟩, i))
              (Sum.inl (⟨v, huv⟩, j)))) = -valUnfuse f D h G :=
            val_conj_slots f (D.unfuse p u h) ⟨v, huv⟩ (i := i) (j := j)
              fun G hG => ih (withGraph (D.unfuse p u h) G hG) hcard ⟨v, huv⟩ i j hij
          have h' := conj_swap_pair D.graph h (Sum.inl (⟨v, huv⟩, i)) (Sum.inl (⟨v, huv⟩, j))
          have e := unfuse_conj_swap D.graph h (Sum.inl (⟨v, huv⟩, i)) (Sum.inl (⟨v, huv⟩, j)) h'
          have hG : LegLinked (D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) :=
            (D.swapSlots v i j).linked_leg
          have hc : ∀ G : Diagram {w : D.V // w ≠ u} (Option D.L),
              (G.conj (Equiv.swap (Sum.inl (⟨v, huv⟩, i)) (Sum.inl (⟨v, huv⟩, j)))).conj
                  (Equiv.swap (Sum.inr (some p)) (Sum.inr none)) =
                (G.conj (Equiv.swap (Sum.inr (some p)) (Sum.inr none))).conj
                  (Equiv.swap (Sum.inl (⟨v, huv⟩, i)) (Sum.inl (⟨v, huv⟩, j))) := fun G => by
            rw [← conj_mul, ← conj_mul]
            exact congrArg (fun π => G.conj π) (Equiv.Perm.Disjoint.commute
              (Equiv.Perm.disjoint_swap_swap (by simp [hij]))).eq
          have e' : (D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).unfuse h' =
            (D.graph.unfuse h).conj
              (Equiv.swap (Sum.inl (⟨v, huv⟩, i)) (Sum.inl (⟨v, huv⟩, j))) := e
          rw [val_swapSlots f, hf.val_eq_sub D h hG h', e', hc, hU, hU, ← val_graph f D,
            hf.val_eq_sub D h D.linked_leg h, neg_sub, neg_sub_neg]
      intro D hD v i j hij
      obtain ⟨p, u, a, hp⟩ := D.exists_leg_pair_inl v
      set T : Equiv.Perm (HalfEdge D.V D.L) :=
        turnEquiv (Equiv.refl _) (Equiv.refl _) fun w => if w = u then -a else 0 with hT
      have hT' : ∀ c, T (Sum.inl (v, c)) = Sum.inl (v, c + if v = u then -a else 0) := fun c => rfl
      have hG : LegLinked (D.graph.conj T) := legLinked_map D.linked_leg _ _ _
      have hpu : (withGraph D (D.graph.conj T) hG).graph.pair (Sum.inr p) = Sum.inl (u, 0) := by
        refine (map_pair_apply T D.graph (Sum.inr p)).trans ?_
        rw [hp]
        change (Sum.inl (u, a + if u = u then -a else 0) : HalfEdge D.V D.L) = Sum.inl (u, 0)
        rw [if_pos rfl, add_neg_cancel]
      have key := step (withGraph D (D.graph.conj T) hG) hD p u hpu v
        (i + if v = u then -a else 0) (j + if v = u then -a else 0)
        fun h => hij (add_right_cancel h)
      rw [val_swapSlots f, ← hf.val_turn D _ (Equiv.refl _) fun w => if w = u then -a else 0,
        map_conj_swap, ← hT, hT', hT']
      have e₀ : f (withGraph D (D.graph.conj T) hG) = f D := by
        rw [← val_of_legLinked f D hG, ← val_graph f D]
        exact hf.val_turn D _ _ _
      rw [← e₀, ← key]
      exact (val_swapSlots f (withGraph D (D.graph.conj T) hG) v _ _).symm
  exact main _ D rfl v i j hij

/-- Antisymmetry for a diagram with another graph. -/
theorem val_swap_slots (D : TangleDiagram S) (G : Diagram D.V D.L) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) :
    val f D (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) = -val f D G :=
  val_conj_slots f D v (fun G hG => hf.swapSlots (withGraph D G hG) v hij) G

/-- Two legs `some p` and `none` in the place of `p`, exchanged: when the vertex `w`, joined to
`some p`, is removed as well, three legs take the place of `p`. -/
theorem valUnfuse_conj (D : TangleDiagram S) {p : D.L} {v : D.V}
    (h : D.graph.pair (Sum.inr p) = Sum.inl (v, 0)) {w : {u : D.V // u ≠ v}}
    (hw : (D.graph.unfuse h).pair (Sum.inr (some p)) = Sum.inl (w, 0))
    {G : Diagram {u : D.V // u ≠ v} (Option D.L)} (hG : LegLinked G)
    (hq : G.pair (Sum.inr (some p)) = Sum.inl (w, 0)) :
    valUnfuse f D h (G.conj (Equiv.swap (Sum.inr (some p)) (Sum.inr none))) =
      valTwo f D h hw ((G.unfuse hq).conj
        (Equiv.swap (Sum.inr (some (some p))) (Sum.inr none) *
          Equiv.swap (Sum.inr (some none)) (Sum.inr none))) -
      valTwo f D h hw (((G.unfuse hq).conj
        (Equiv.swap (Sum.inr (some (some p))) (Sum.inr none))).conj
          (Equiv.swap (Sum.inr (some (some p))) (Sum.inr none) *
          Equiv.swap (Sum.inr (some none)) (Sum.inr none))) := by
  set P : TangleDiagram S :=
    (withGraph (D.unfuse p v h) G hG).permLegs (Equiv.swap (some p) none) with hP
  have e₁ : valUnfuse f D h (G.conj (Equiv.swap (Sum.inr (some p)) (Sum.inr none))) = f P :=
    (hf.permLegs_swap (withGraph (D.unfuse p v h) G hG) (some p) none).symm
  have e₂ : f P = valUnfuse f P hq (G.unfuse hq) - valUnfuse f P hq ((G.unfuse hq).conj
      (Equiv.swap (Sum.inr (some (some p))) (Sum.inr none))) :=
    (val_graph f P).symm.trans (hf.val_eq_sub P hq P.linked_leg hq)
  have e₃ : ∀ H : Diagram {u : {u : D.V // u ≠ v} // u ≠ w} (Option (Option D.L)),
      valUnfuse f P hq H = valTwo f D h hw (H.conj
        (Equiv.swap (Sum.inr (some (some p))) (Sum.inr none) *
          Equiv.swap (Sum.inr (some none)) (Sum.inr none))) := by
    intro H
    set c : Equiv.Perm (Option (Option D.L)) :=
      Equiv.swap (some none) none * Equiv.swap (some (some p)) none with hc
    have hlegs : ∀ s, (P.unfuse (some p) w hq).legs s =
        (((D.unfuse p v h).unfuse (some p) w hw).legs s).map c := by
      intro s
      change ((((D.legs s).flatMap (D.unfuseLegs p)).map (Equiv.swap (some p) none)).flatMap
        fun l => if l = some p then [some (some p), none] else [some l]) =
          (((D.legs s).flatMap (D.unfuseLegs p)).flatMap
            fun l => if l = some p then [some (some p), none] else [some l]).map c
      rw [List.map_flatMap, List.flatMap_assoc, List.flatMap_assoc, List.map_flatMap]
      refine List.flatMap_congr fun l _ => ?_
      by_cases hl : l = p
      · subst hl
        simp [unfuseLegs, hc, Equiv.swap_apply_def]
      · simp [unfuseLegs, hc, Equiv.swap_apply_def, hl]
    have key := hf.val_map (D := (D.unfuse p v h).unfuse (some p) w hw)
      (E := P.unfuse (some p) w hq) (Equiv.refl _) c (fun _ => 0) hlegs (H.conj
        (Equiv.swap (Sum.inr (some (some p))) (Sum.inr none) *
          Equiv.swap (Sum.inr (some none)) (Sum.inr none)))
    refine Eq.trans (congrArg (val f (P.unfuse (some p) w hq)) ?_) key
    have ec : (turnEquiv (Equiv.refl _) c (fun _ => 0) :
        Equiv.Perm (HalfEdge {u : {u : D.V // u ≠ v} // u ≠ w} (Option (Option D.L)))) =
        Equiv.swap (Sum.inr (some none)) (Sum.inr none) *
          Equiv.swap (Sum.inr (some (some p))) (Sum.inr none) := by
      rw [← turnEquiv_swap, ← turnEquiv_swap]
      refine Equiv.ext fun x => ?_
      rcases x with x | x
      · exact congrArg (fun i => (Sum.inl (x.1, i) : HalfEdge _ _)) (add_zero (x.2 + 0)).symm
      · rfl
    exact ((congrArg (fun φ => Diagram.map φ (H.conj _)) ec).trans
      (conj_conj_swap H _ _ _ _)).symm
  exact e₁.trans (e₂.trans (congrArg₂ (· - ·) (e₃ _) (e₃ _)))

/-- A double commutator: if slot `0` of `v` is joined to the leg `p` and slot `2` of `v` to slot
`0` of `w`, then three legs take the place of `p` when both vertices are removed. -/
theorem valUnfuse_sub_conj (D : TangleDiagram S) {p : D.L} {v : D.V}
    (h : D.graph.pair (Sum.inr p) = Sum.inl (v, 0)) {w : {u : D.V // u ≠ v}}
    (hw : (D.graph.unfuse h).pair (Sum.inr (some p)) = Sum.inl (w, 0))
    {G : Diagram {u : D.V // u ≠ v} (Option D.L)} (hG : LegLinked G)
    (hq : G.pair (Sum.inr (some p)) = Sum.inl (w, 0)) :
    valUnfuse f D h G - valUnfuse f D h (G.conj (Equiv.swap (Sum.inr (some p)) (Sum.inr none))) =
      valTwo f D h hw (G.unfuse hq) -
      valTwo f D h hw ((G.unfuse hq).conj
        (Equiv.swap (Sum.inr (some (some p))) (Sum.inr none))) -
      (valTwo f D h hw ((G.unfuse hq).conj
        (Equiv.swap (Sum.inr (some (some p))) (Sum.inr none) *
          Equiv.swap (Sum.inr (some none)) (Sum.inr none))) -
      valTwo f D h hw (((G.unfuse hq).conj
        (Equiv.swap (Sum.inr (some (some p))) (Sum.inr none))).conj
          (Equiv.swap (Sum.inr (some (some p))) (Sum.inr none) *
          Equiv.swap (Sum.inr (some none)) (Sum.inr none)))) :=
  congrArg₂ (· - ·) (hf.val_eq_sub (D.unfuse p v h) hw hG hq) (hf.valUnfuse_conj D h hw hG hq)

/-- The Jacobi identity at a vertex `v` whose slot `0` is joined to a leg and whose slot `2` is
joined to slot `0` of `w`. -/
theorem jacobi (D : TangleDiagram S) {p : D.L} {v w : D.V}
    (h : D.graph.pair (Sum.inr p) = Sum.inl (v, 0))
    (hvw : D.graph.pair (Sum.inl (v, 2)) = Sum.inl (w, 0)) (hne : w ≠ v) :
    f D = val f D (D.graph.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (w, 1)))) +
      val f D (D.graph.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (w, 2)))) := by
  have hq : (D.graph.unfuse h).pair (Sum.inr (some p)) = Sum.inl (⟨w, hne⟩, 0) := by
    rw [unfuse_pair]
    change unfuseInv v p (D.graph.pair (if p = p then Sum.inl (v, 2) else Sum.inr p)) = _
    rw [if_pos rfl, hvw]
    exact dif_neg hne
  set Φ := valTwo f D h hq
  set H := (D.graph.unfuse h).unfuse hq
  set τ : Equiv.Perm (HalfEdge {u : {u : D.V // u ≠ v} // u ≠ ⟨w, hne⟩} (Option (Option D.L))) :=
    Equiv.swap (Sum.inr (some (some p))) (Sum.inr none) with hτ
  set t : Equiv.Perm (HalfEdge {u : {u : D.V // u ≠ v} // u ≠ ⟨w, hne⟩} (Option (Option D.L))) :=
    Equiv.swap (Sum.inr (some none)) (Sum.inr none) with ht
  -- the exchange of slot `1` of `v` with slot `j` of `w`, in terms of the graph without them
  have step : ∀ (j : Fin 3) (b : HalfEdge {u : {u : D.V // u ≠ v} // u ≠ ⟨w, hne⟩}
      (Option (Option D.L))), j ≠ 0 →
      unfuseEmb (⟨w, hne⟩ : {u : D.V // u ≠ v}) (some p) b = Sum.inl (⟨w, hne⟩, j) →
      val f D (D.graph.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (w, j)))) =
        Φ (H.conj (Equiv.swap (Sum.inr (some none)) b)) -
        Φ ((H.conj (Equiv.swap (Sum.inr (some none)) b)).conj τ) -
        (Φ ((H.conj (Equiv.swap (Sum.inr (some none)) b)).conj (τ * t)) -
        Φ (((H.conj (Equiv.swap (Sum.inr (some none)) b)).conj τ).conj (τ * t))) := by
    intro j b hj hb
    have hG : LegLinked (D.graph.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (w, j)))) := by
      intro u
      refine (D.linked_leg u).imp fun l =>
        Linked.conj_swap (a := Sum.inl (v, 1)) (b := Sum.inl (w, j)) ?_
      have e := map_pair_apply (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (w, j))) D.graph
        (Sum.inl (v, 2))
      rw [hvw, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hne.symm]),
        Equiv.swap_apply_of_ne_of_ne (by simp [hne]) (by simp [hj.symm])] at e
      have := (D.graph.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (w, j)))).linked_pair
        (Sum.inl (v, 2))
      rw [e] at this
      exact this
    have h' := conj_swap_pair D.graph h (Sum.inr none) (Sum.inl (⟨w, hne⟩, j))
    have e : (D.graph.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (w, j)))).unfuse h' =
        (D.graph.unfuse h).conj (Equiv.swap (Sum.inr none) (Sum.inl (⟨w, hne⟩, j))) :=
      unfuse_conj_swap D.graph h (Sum.inr none) (Sum.inl (⟨w, hne⟩, j)) h'
    have hn : unfuseEmb (⟨w, hne⟩ : {u : D.V // u ≠ v}) (some p) (Sum.inr (some none)) =
        Sum.inr none := by simp [unfuseEmb]
    have hq' := conj_swap_pair (D.graph.unfuse h) hq (Sum.inr (some none)) b
    have e' := unfuse_conj_swap (D.graph.unfuse h) hq (Sum.inr (some none)) b hq'
    simp only [hn, hb] at hq' e'
    have hG' : LegLinked ((D.graph.unfuse h).conj
        (Equiv.swap (Sum.inr none) (Sum.inl (⟨w, hne⟩, j)))) :=
      e ▸ ((withGraph D _ hG).unfuse p v h').linked_leg
    rw [hf.val_eq_sub D h hG h', e, hf.valUnfuse_sub_conj D h hq hG' hq', e']
  have h₁ := step 1 (Sum.inr none) (by decide) rfl
  have h₂ := step 2 (Sum.inr (some (some p))) (by decide) (if_pos rfl)
  have h₀ : f D = Φ H - Φ (H.conj τ) - (Φ (H.conj (τ * t)) - Φ ((H.conj τ).conj (τ * t))) := by
    have hG : LegLinked (D.graph.unfuse h) := (D.unfuse p v h).linked_leg
    rw [← val_graph f D, hf.val_eq_sub D h D.linked_leg h, hf.valUnfuse_sub_conj D h hq hG hq]
  have hτ2 : τ * τ = 1 := Equiv.swap_mul_self _ _
  have ht2 : t * t = 1 := Equiv.swap_mul_self _ _
  have hs : Equiv.swap (Sum.inr (some none)) (Sum.inr (some (some p))) = τ * t * τ := by
    rw [hτ, ht, Equiv.swap_comm (Sum.inr (some (some p))) (Sum.inr none),
      Equiv.swap_mul_swap_mul_swap (by simp) (by simp), Equiv.swap_comm]
  have hb : τ * t * τ = t * τ * t := by
    rw [← hs, hτ, ht, Equiv.swap_comm (Sum.inr (some none)) (Sum.inr none),
      Equiv.swap_mul_swap_mul_swap (by simp) (by simp)]
  have c₁ : τ * t * (τ * t) = t * τ := by rw [← mul_assoc, hb, mul_assoc, ht2, mul_one]
  have c₂ : τ * (τ * t * τ) = t * τ := by rw [← mul_assoc, ← mul_assoc, hτ2, one_mul]
  have c₃ : τ * t * t = τ := by rw [mul_assoc, ht2, mul_one]
  have c₄ : τ * t * (τ * t * τ) = t := by rw [hb, ← mul_assoc, ← mul_assoc, c₃, hτ2, one_mul]
  have c₅ : τ * t * (t * τ) = 1 := by rw [← mul_assoc, c₃, hτ2]
  rw [h₀, h₁, h₂, ← ht, hs]
  simp only [← Diagram.conj_mul, c₁, c₂, c₃, c₄, c₅, conj_one]
  abel

omit hf in
/-- Exchanging the two halves of an edge does nothing. -/
theorem conj_swap_of_pair {V L : Type*} [DecidableEq V] [DecidableEq L] (G : Diagram V L)
    {a b : HalfEdge V L} (h : G.pair a = b) : G.conj (Equiv.swap a b) = G := by
  have h' : G.pair b = a := G.pair_eq_iff.mpr h.symm
  ext x
  rw [map_pair, Equiv.symm_swap]
  by_cases ha : x = a
  · rw [ha, Equiv.swap_apply_left, h', Equiv.swap_apply_left, h]
  by_cases hb : x = b
  · rw [hb, Equiv.swap_apply_right, h, Equiv.swap_apply_right, h']
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne
    (fun e => hb (by rw [← h, ← e, G.pair_pair])) fun e => ha (by rw [← h', ← e, G.pair_pair])]

omit hf in
/-- The exchange of two trivalent vertices, on half-edges. -/
theorem turnEquiv_swap_apply {V L : Type*} [DecidableEq V] (v w : V) (x : HalfEdge V L) :
    turnEquiv (Equiv.swap v w) (Equiv.refl L) (fun _ => 0) x =
      Sum.map (fun p : V × Fin 3 => (Equiv.swap v w p.1, p.2)) id x := by
  rcases x with ⟨u, i⟩ | l
  · exact congrArg (fun i => (Sum.inl (Equiv.swap v w u, i) : HalfEdge V L)) (add_zero i)
  · rfl

omit hf in
/-- The exchange of two trivalent vertices as three exchanges of half-edges. -/
theorem turnEquiv_mul_swap_two {V L : Type*} [DecidableEq V] [DecidableEq L] {v w : V}
    (hne : v ≠ w) : (turnEquiv (Equiv.swap v w) (Equiv.refl L) fun _ => 0) *
      Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) =
      Equiv.swap (Sum.inl (v, 1)) (Sum.inl (w, 1)) *
        Equiv.swap (Sum.inl (v, 0)) (Sum.inl (w, 0)) := by
  refine Equiv.ext fun x => ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, turnEquiv_swap_apply]
  rcases x with ⟨u, i⟩ | l
  · by_cases hv : u = v
    · subst hv
      fin_cases i <;> simp [Equiv.swap_apply_def, hne, hne.symm]
    · by_cases hw : u = w
      · subst hw
        fin_cases i <;> simp [Equiv.swap_apply_def, hne, hne.symm]
      · simp [Equiv.swap_apply_def, hv, hw]
  · simp [Equiv.swap_apply_def]

omit hf in
/-- An exchange of two trivalent vertices and an exchange of slots at each of them, composed with
the exchange of a slot of the first with one of the second. -/
theorem turnEquiv_mul_swap_one {V L : Type*} [DecidableEq V] [DecidableEq L] {v w : V}
    (hne : v ≠ w) : Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) *
      Equiv.swap (Sum.inl (w, 1)) (Sum.inl (w, 2)) *
        (turnEquiv (Equiv.swap v w) (Equiv.refl L) fun _ => 0) *
          Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)) =
      Equiv.swap (Sum.inl (v, 1)) (Sum.inl (w, 2)) *
        Equiv.swap (Sum.inl (v, 0)) (Sum.inl (w, 0)) := by
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply, turnEquiv_swap_apply]
  rcases x with ⟨u, i⟩ | l
  · by_cases hv : u = v
    · subst hv
      fin_cases i <;> simp [Equiv.swap_apply_def, hne, hne.symm]
    · by_cases hw : u = w
      · subst hw
        fin_cases i <;> simp [Equiv.swap_apply_def, hne, hne.symm]
      · simp [Equiv.swap_apply_def, hv, hw]
  · simp [Equiv.swap_apply_def]

/-- Two exchanges along an edge between slots `0` have the same value: they differ by an exchange
of the two vertices. -/
theorem val_conj_one_one (D : TangleDiagram S) (G : Diagram D.V D.L) {v w : D.V} (hne : v ≠ w)
    (hvw : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    val f D (G.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (w, 1)))) =
      val f D (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  rw [← hf.val_turn D (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) (Equiv.swap v w)
    fun _ => 0, ← conj, ← Diagram.conj_mul, turnEquiv_mul_swap_two hne, Diagram.conj_mul,
    conj_swap_of_pair G hvw]

/-- Two exchanges along an edge between slots `0` have the same value: they differ by an exchange
of the two vertices and by two exchanges of slots. -/
theorem val_conj_one_two (D : TangleDiagram S) (G : Diagram D.V D.L) {v w : D.V} (hne : v ≠ w)
    (hvw : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    val f D (G.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (w, 2)))) =
      val f D (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have key := hf.val_turn D (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1))))
    (Equiv.swap v w) fun _ => 0
  rw [← neg_neg (val f D (Diagram.map _ _)), ← hf.val_swap_slots D _ w h12,
    ← hf.val_swap_slots D _ v h12, ← conj, ← Diagram.conj_mul, ← Diagram.conj_mul,
    ← Diagram.conj_mul, turnEquiv_mul_swap_one hne, Diagram.conj_mul,
    conj_swap_of_pair G hvw] at key
  exact key

/-- The IHX relation at the edge between slots `0` of `v` and `w`, for the diagram `D` with the
graph `G`. -/
def Ihx (f : TangleDiagram S → M) (D : TangleDiagram S) (G : Diagram D.V D.L) (v w : D.V) : Prop :=
  val f D G = val f D (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) +
    val f D (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))))

/-- The IHX relation, when slot `1` of `v` is joined to a leg. -/
theorem ihx_one (D : TangleDiagram S) {v w : D.V} (hne : v ≠ w)
    (hvw : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {p : D.L}
    (hp : D.graph.pair (Sum.inr p) = Sum.inl (v, 1)) : Ihx f D D.graph v w := by
  set r : D.V → Fin 3 := fun u => if u = v then 2 else 0
  set T : Equiv.Perm (HalfEdge D.V D.L) := turnEquiv (Equiv.refl _) (Equiv.refl _) r with hT
  have hv : ∀ i j : Fin 3, i + 2 = j → T (Sum.inl (v, i)) = Sum.inl (v, j) := by
    rintro i j rfl
    exact congrArg (fun j => (Sum.inl (v, i + j) : HalfEdge D.V D.L)) (if_pos rfl)
  have hw : ∀ i : Fin 3, T (Sum.inl (w, i)) = Sum.inl (w, i) := fun i =>
    congrArg (fun j => (Sum.inl (w, j) : HalfEdge D.V D.L))
      ((congrArg (i + ·) (if_neg hne.symm)).trans (add_zero i))
  have hG : LegLinked (D.graph.conj T) := legLinked_map D.linked_leg _ _ _
  have key := hf.jacobi (withGraph D (D.graph.conj T) hG) (p := p) (v := v) (w := w)
    ((map_pair_apply T D.graph (Sum.inr p)).trans ((congrArg T hp).trans (hv 1 0 rfl)))
    (by
      have e := map_pair_apply T D.graph (Sum.inl (v, 0))
      rw [hvw, hv 0 2 rfl, hw] at e
      exact e) hne.symm
  have e : ∀ i : Fin 3, (D.graph.conj T).conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (w, i))) =
      (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, i)))).map T := fun i => by
    rw [map_conj_swap, hv 2 1 rfl, hw]
  have e' : ∀ i : Fin 3, val f (withGraph D (D.graph.conj T) hG)
      ((D.graph.conj T).conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (w, i)))) =
      val f D (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, i)))) := fun i =>
    (congrArg (val f D) (e i)).trans (hf.val_turn D _ _ r)
  refine ((hf.val_turn D D.graph (Equiv.refl _) r).symm.trans ?_).trans
    (key.trans (congrArg₂ (· + ·) (e' 1) (e' 2)))
  exact val_of_legLinked f D hG

/-- The IHX relation does not change when two slots of `v` are exchanged. -/
theorem ihx_swap_slots (D : TangleDiagram S) (G : Diagram D.V D.L) {v w : D.V} (hne : v ≠ w)
    (hvw : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (h : Ihx f D (G.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)))) v w) : Ihx f D G v w := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have e : ∀ i : Fin 3, (G.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)))).conj
      (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, i))) =
      (G.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (w, i)))).conj
        (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))) := fun i => by
    have h := Equiv.mul_swap_eq_swap_mul (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)))
      (Sum.inl (v, 1)) (Sum.inl (w, i) : HalfEdge D.V D.L)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by simp [hne.symm])
      (by simp [hne.symm])] at h
    rw [← Diagram.conj_mul, ← Diagram.conj_mul, h]
  rw [Ihx, e, e, hf.val_swap_slots D _ v h12, hf.val_swap_slots D _ v h12,
    hf.val_swap_slots D _ v h12, hf.val_conj_one_one D G hne hvw,
    hf.val_conj_one_two D G hne hvw] at h
  rw [Ihx, ← neg_inj, h]
  abel

/-- The IHX relation is symmetric in the two vertices. -/
theorem ihx_symm (D : TangleDiagram S) (G : Diagram D.V D.L) {v w : D.V} (hne : v ≠ w)
    (hvw : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (h : Ihx f D G w v) : Ihx f D G v w := by
  rw [Ihx, Equiv.swap_comm, Equiv.swap_comm (Sum.inl (w, 2)), hf.val_conj_one_two D G hne hvw] at h
  exact h

/-- The IHX relation, when one of the other slots of `v` is joined to a leg. -/
theorem ihx_of_leg (D : TangleDiagram S) {v w : D.V} (hne : v ≠ w)
    (hvw : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {p : D.L} {a : Fin 3}
    (hp : D.graph.pair (Sum.inr p) = Sum.inl (v, a)) : Ihx f D D.graph v w := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [D.graph.pair_eq_iff] at hp
    exact Sum.inr_ne_inl (hp.trans hvw)
  obtain rfl | rfl : a = 1 ∨ a = 2 := by omega
  · exact hf.ihx_one D hne hvw hp
  have e₁ := map_pair_apply (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))) D.graph (Sum.inl (v, 0))
  rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), hvw,
    Equiv.swap_apply_of_ne_of_ne (by simp [hne.symm]) (by simp [hne.symm])] at e₁
  have e₂ := map_pair_apply (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))) D.graph (Sum.inr p)
  rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), hp, Equiv.swap_apply_right] at e₂
  exact hf.ihx_swap_slots D D.graph hne hvw (hf.ihx_one (D.swapSlots v 1 2) hne e₁ e₂)

/-- The IHX relation, when it holds without the vertex `u`, which is joined to a leg. -/
theorem ihx_of_unfuse (D : TangleDiagram S) {p : D.L} {u : D.V}
    (h : D.graph.pair (Sum.inr p) = Sum.inl (u, 0)) {v w : D.V} (hne : v ≠ w) (hv : v ≠ u)
    (hw : w ≠ u) (hvw : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (ih : ∀ G : Diagram {x : D.V // x ≠ u} (Option D.L), LegLinked G →
      G.pair (Sum.inl (⟨v, hv⟩, 0)) = Sum.inl (⟨w, hw⟩, 0) →
      valUnfuse f D h G = valUnfuse f D h
          (G.conj (Equiv.swap (Sum.inl (⟨v, hv⟩, 2)) (Sum.inl (⟨w, hw⟩, 1)))) +
        valUnfuse f D h (G.conj (Equiv.swap (Sum.inl (⟨v, hv⟩, 2)) (Sum.inl (⟨w, hw⟩, 2))))) :
    Ihx f D D.graph v w := by
  have step : ∀ i : Fin 3, i ≠ 0 →
      val f D (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, i)))) =
        valUnfuse f D h ((D.graph.unfuse h).conj
          (Equiv.swap (Sum.inl (⟨v, hv⟩, 2)) (Sum.inl (⟨w, hw⟩, i)))) -
        valUnfuse f D h (((D.graph.unfuse h).conj
          (Equiv.swap (Sum.inr (some p)) (Sum.inr none))).conj
            (Equiv.swap (Sum.inl (⟨v, hv⟩, 2)) (Sum.inl (⟨w, hw⟩, i)))) := by
    intro i hi
    have hG : LegLinked (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, i)))) := fun x =>
      (D.linked_leg x).imp fun _ => Linked.conj_swap_ihx hvw (by decide) hi
    have h' := conj_swap_pair D.graph h (Sum.inl (⟨v, hv⟩, 2)) (Sum.inl (⟨w, hw⟩, i))
    have e : (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, i)))).unfuse h' =
        (D.graph.unfuse h).conj (Equiv.swap (Sum.inl (⟨v, hv⟩, 2)) (Sum.inl (⟨w, hw⟩, i))) :=
      unfuse_conj_swap D.graph h _ _ h'
    have hc := (Equiv.Perm.Disjoint.commute (Equiv.Perm.disjoint_swap_swap
      (x := (Sum.inr (some p) : HalfEdge {x : D.V // x ≠ u} (Option D.L))) (y := Sum.inr none)
      (z := Sum.inl (⟨v, hv⟩, 2)) (t := Sum.inl (⟨w, hw⟩, i)) (by simp [hne]))).eq
    rw [hf.val_eq_sub D h hG h', e, ← Diagram.conj_mul, ← Diagram.conj_mul, hc]
  have h₁ : (D.graph.unfuse h).pair (Sum.inl (⟨v, hv⟩, 0)) = Sum.inl (⟨w, hw⟩, 0) := by
    rw [unfuse_pair]
    change unfuseInv u p (D.graph.pair (Sum.inl (v, 0))) = _
    rw [hvw]
    exact dif_neg hw
  have h₂ : ((D.graph.unfuse h).conj (Equiv.swap (Sum.inr (some p)) (Sum.inr none))).pair
      (Sum.inl (⟨v, hv⟩, 0)) = Sum.inl (⟨w, hw⟩, 0) := by
    rw [map_pair, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr, h₁,
      Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
  have hl : LegLinked (D.graph.unfuse h) := (D.unfuse p u h).linked_leg
  have hl' : LegLinked ((D.graph.unfuse h).conj
      (Equiv.swap (Sum.inr (some p)) (Sum.inr none))) := by
    rw [← turnEquiv_swap]
    exact legLinked_map hl _ _ _
  rw [Ihx, step 1 (by decide), step 2 (by decide), hf.val_eq_sub D h D.linked_leg h, ih _ hl h₁,
    ih _ hl' h₂]
  abel

/-- **The IHX relation follows from STU.** -/
theorem ihx (D : TangleDiagram S) {v w : D.V} (hne : v ≠ w)
    (hvw : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) : Ihx f D D.graph v w := by
  have main : ∀ (n : ℕ) (D : TangleDiagram S), Fintype.card D.V = n → ∀ (v w : D.V), v ≠ w →
      D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) → Ihx f D D.graph v w := by
    intro n
    induction n with
    | zero => exact fun D hD v => ((Fintype.card_eq_zero_iff.mp hD).false v).elim
    | succ n ih =>
      intro D hD v w hne hvw
      obtain ⟨p, u, a, hp⟩ := D.exists_leg_pair_inl v
      by_cases huv : v = u
      · subst huv
        exact hf.ihx_of_leg D hne hvw hp
      by_cases huw : w = u
      · subst huw
        exact hf.ihx_symm D D.graph hne hvw
          (hf.ihx_of_leg D hne.symm (D.graph.pair_eq_iff.mpr hvw.symm) hp)
      set r : D.V → Fin 3 := fun x => if x = u then -a else 0
      set T : Equiv.Perm (HalfEdge D.V D.L) := turnEquiv (Equiv.refl _) (Equiv.refl _) r
      have hT : ∀ x : D.V, x ≠ u → ∀ i, T (Sum.inl (x, i)) = Sum.inl (x, i) := fun x hx i =>
        congrArg (fun j => (Sum.inl (x, j) : HalfEdge D.V D.L))
          ((congrArg (i + ·) (if_neg hx)).trans (add_zero i))
      have hTu : T (Sum.inl (u, a)) = Sum.inl (u, 0) :=
        congrArg (fun j => (Sum.inl (u, j) : HalfEdge D.V D.L))
          ((congrArg (a + ·) (if_pos rfl)).trans (add_neg_cancel a))
      have hG : LegLinked (D.graph.conj T) := legLinked_map D.linked_leg _ _ _
      have hpu : (withGraph D (D.graph.conj T) hG).graph.pair (Sum.inr p) = Sum.inl (u, 0) :=
        (map_pair_apply T D.graph (Sum.inr p)).trans ((congrArg T hp).trans hTu)
      have hvw' : (withGraph D (D.graph.conj T) hG).graph.pair (Sum.inl (v, 0)) =
          Sum.inl (w, 0) := by
        have e := map_pair_apply T D.graph (Sum.inl (v, 0))
        rw [hvw, hT v huv, hT w huw] at e
        exact e
      have hcard : Fintype.card {x : D.V // x ≠ u} = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hD]
        rfl
      have key := hf.ihx_of_unfuse (withGraph D (D.graph.conj T) hG) hpu hne huv huw hvw'
        fun G hG' hvw'' => ih (withGraph ((withGraph D (D.graph.conj T) hG).unfuse p u hpu) G hG')
          hcard ⟨v, huv⟩ ⟨w, huw⟩ (fun e => hne (congrArg Subtype.val e)) hvw''
      have e : ∀ i : Fin 3, val f D ((D.graph.conj T).conj
          (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, i)))) =
          val f D (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, i)))) := fun i => by
        rw [← hf.val_turn D (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, i))))
          (Equiv.refl _) r, map_conj_swap, hT v huv, hT w huw]
      exact (hf.val_turn D D.graph (Equiv.refl _) r).symm.trans
        (key.trans (congrArg₂ (· + ·) (e 1) (e 2)))
  exact main _ D rfl v w hne hvw

end IsStuInvariant

section space

open Finsupp

variable (k : Type*) [CommRing k] (circle : S → Bool)

/-- The relations of the space of closed diagrams on a skeleton whose component `s` is a circle
when `circle s` is true and an interval otherwise: equivalent diagrams are equal, and STU. -/
def stuRelators : Set (TangleDiagram S →₀ k) :=
  {x | ∃ D E : TangleDiagram S, D.Equivalent circle E ∧ x = single E 1 - single D 1} ∪
  {x | ∃ (D : TangleDiagram S) (s : S) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q),
      D.legs s = l₁ ++ p :: q :: l₂ ∧
      x = single (D.fuse p q hpq) 1 - single D 1 + single (D.permLegs (Equiv.swap p q)) 1}

/-- The kinds of the components of a skeleton, by cases. -/
theorem skeletonKinds_eq : skeletonKinds circle =
    fun s => if circle s then SiteKind.circle else SiteKind.interval :=
  funext fun s => by cases h : circle s <;> simp [skeletonKinds, h]

/-- The class of a diagram modulo equivalence and STU is invariant under them. -/
theorem isStuInvariant_mkQ : IsStuInvariant (skeletonKinds circle) fun D : TangleDiagram S =>
    (Submodule.span k (stuRelators k circle)).mkQ (single D 1) where
  equivalent {D E} h := by
    rw [skeletonKinds_eq] at h
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Or.inl ⟨D, E, h, rfl⟩))
  stu D s l₁ l₂ p q hpq hl := by
    rw [← sub_eq_zero, ← sub_add, ← map_sub, ← map_add]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span (Or.inr ⟨D, s, l₁, l₂, p, q, hpq, hl, rfl⟩))

/-- **AS and IHX follow from STU**: on a skeleton of intervals and circles the relations of the
space of diagrams are spanned by STU and the equivalence of diagrams. -/
theorem span_stuRelators : Submodule.span k (stuRelators k circle) =
    Submodule.span k (TangleSpace.relators k (skeletonKinds circle)) := by
  have hf := isStuInvariant_mkQ k circle
  have hκ : ∀ s, skeletonKinds circle s = SiteKind.interval ∨
      skeletonKinds circle s = SiteKind.circle := fun s => by
    cases h : circle s <;> simp [skeletonKinds, h]
  apply le_antisymm <;> refine Submodule.span_le.mpr ?_
  · rintro _ (⟨D, E, h, rfl⟩ | ⟨D, s, l₁, l₂, p, q, hpq, hl, rfl⟩)
    · rw [Equivalent, ← skeletonKinds_eq] at h
      obtain ⟨f, g, r, hpair, hlegs⟩ := h
      have e := TangleSpace.of_eq_of_turnMap (k := k) f g r hpair hlegs
      rw [← sub_eq_zero] at e
      exact (Submodule.Quotient.mk_eq_zero _).mp e
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨D, s, l₁, l₂, p, q, hpq, hκ s, hl, rfl⟩))
  · intro x hx
    refine (Submodule.Quotient.mk_eq_zero _).mp ?_
    change (Submodule.span k (stuRelators k circle)).mkQ x = 0
    rcases hx with (((⟨D, E, h, rfl⟩ | ⟨D, v, i, j, hij, rfl⟩) | ⟨D, v, w, hD, hvw, rfl⟩) |
      ⟨D, s, l₁, l₂, p, q, hpq, -, hl, rfl⟩) | ⟨D, s, t, ℓ, hs, -⟩
    · rw [map_sub, sub_eq_zero]
      exact hf.equivalent (equivalentAt_of_iso h)
    · rw [map_add, ← eq_neg_iff_add_eq_zero]
      exact hf.swapSlots D v hij
    · rw [map_sub, map_sub, sub_sub, sub_eq_zero]
      set f := fun D : TangleDiagram S =>
        (Submodule.span k (stuRelators k circle)).mkQ (single D (1 : k)) with hf'
      have h₁ := val_graph f (D.ihxSwap v w 1 hD (by decide))
      have h₂ := val_graph f (D.ihxSwap v w 2 hD (by decide))
      exact (val_graph f D).symm.trans ((hf.ihx D hvw hD).trans (congrArg₂ (· + ·) h₁ h₂))
    · rw [map_add, map_sub, sub_add, sub_eq_zero]
      exact hf.stu D hpq hl
    · rcases hκ s with h | h <;> simp [h] at hs

end space

end FurtherNotions.Stu
