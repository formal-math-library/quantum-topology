import Canon.Lemmas.Khovanov.ArcAlgebra.StackCircles
import Canon.Lemmas.Tangle.MatchingPlanar
import Canon.Lemmas.TemperleyLieb.StackMatrix
import Canon.TemperleyLieb.Compose

/-!
# The matching that a closed resolution induces on its bottom end points

A resolution of a code, closed by a matching at its top line, is a family of arcs between the
bottom end points and of closed curves.  The arcs form a crossingless matching.

## Main definitions and results

* `KhovanovArc.middleMatching`: that matching.
* `KhovanovArc.circleSetoid_bottom_iff`: two bottom end points lie on one curve exactly when they
  are equal or partners in it.
-/

open TangleB TemperleyLiebB

namespace KhovanovArc

variable {k m : ℕ} (D : PD (2 * m) (2 * k)) (s : D.State) (e : Matching k)

/-- The matching of the bottom end points by the arcs of the resolution closed at the top. -/
def middleMatching : Matching m :=
  ((D.pairing s (D.partner_isDiagram s)).comp (TemperleyLiebB.Diagram.flip e)).flip

/-- A step along a curve of the resolution or along an arc of the matching at the top. -/
def TopStep (p q : Fin (2 * m) ⊕ Fin (2 * k)) : Prop :=
  D.partner s p = q ∨ ∃ j, p = Sum.inr j ∧ q = Sum.inr (e.partner j)

/-- A pair of the resolution joins two ends by an arc of the resolution. -/
theorem eq_smooth_of_mem_joins {x y : D.Dart} (h : (x, y) ∈ D.joins s) :
    ∃ z, x = Sum.inl z ∧ y = Sum.inl (D.smooth s z) := by
  obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl, rfl⟩

/-- The points joined by a resolution are the ends at the crossings. -/
theorem pairPoints_joins_eq :
    pairPoints (D.joins s) = Set.range (Sum.inl : D.Crossing × ZMod 4 → D.Dart) :=
  D.toRaw.pairPoints_joins s

/-- Every arc of the resolution is a pair of it, one way or the other. -/
theorem mem_joins_or (z : D.Crossing × ZMod 4) :
    ((Sum.inl z : D.Dart), (Sum.inl (D.smooth s z) : D.Dart)) ∈ D.joins s ∨
      ((Sum.inl (D.smooth s z) : D.Dart), (Sum.inl z : D.Dart)) ∈ D.joins s := by
  have hz : (Sum.inl z : D.Dart) ∈ pairPoints (D.joins s) := by
    rw [pairPoints_joins_eq]
    exact ⟨z, rfl⟩
  obtain ⟨⟨x, y⟩, hy, h⟩ := hz
  obtain ⟨w, rfl, rfl⟩ := eq_smooth_of_mem_joins D s hy
  rcases h with h | h
  · cases Sum.inl_injective h
    exact .inl hy
  · cases Sum.inl_injective h
    right
    rwa [show D.smooth s (D.smooth s w) = w from D.toRaw.smooth_involutive s w]

/-- Two darts lie on one curve when they are joined along the arcs, the matching and the pairs of
the resolution. -/
theorem circleSetoid_inl_iff (x y : D.Dart) :
    circleSetoid D (endClosing D s id e.partner) (Sum.inl x) (Sum.inl y) ↔
      JoinRel D.edge
        (fun a b => ∃ j, a = Sum.inr (Sum.inr j) ∧ b = Sum.inr (Sum.inr (e.partner j)))
        (D.joins s) x y := by
  constructor
  · intro h
    let S := JoinStepRel D.edge
      (fun a b => ∃ j, a = Sum.inr (Sum.inr j) ∧ b = Sum.inr (Sum.inr (e.partner j))) (D.joins s)
    let ρ : Point D → Option (Quot S) := Sum.elim (fun x => some (Quot.mk S x)) fun _ => none
    have key : ∀ p q, circleSetoid D (endClosing D s id e.partner) p q → ρ p = ρ q :=
      fun p q h => by
        induction h with
        | rel p q h =>
          rcases p with x | l <;> rcases q with y | l' <;> try exact h.elim
          refine congrArg some ?_
          rcases h with rfl | rfl
          · exact Quot.sound (.inl rfl)
          · rcases x with z | i | j
            · rcases mem_joins_or D s z with h | h
              · exact Quot.sound (.inr (.inr h))
              · exact (Quot.sound (r := S) (.inr (.inr h))).symm
            · rfl
            · exact Quot.sound (.inr (.inl ⟨j, rfl, rfl⟩))
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact Quot.eqvGen_exact (Option.some_injective _ (key _ _ h))
  · intro h
    induction h with
    | rel a b h =>
      rcases h with rfl | ⟨j, rfl, rfl⟩ | h
      · exact .rel _ _ (.inl rfl)
      · exact .rel _ _ (.inr rfl)
      · obtain ⟨z, rfl, rfl⟩ := eq_smooth_of_mem_joins D s h
        exact .rel _ _ (.inr rfl)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Two end points lie on one curve when they are joined by curves of the resolution and arcs of
the matching. -/
theorem circleSetoid_inr_iff (p q : Fin (2 * m) ⊕ Fin (2 * k)) :
    circleSetoid D (endClosing D s id e.partner) (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inr q)) ↔
      Relation.EqvGen (TopStep D s e) p q := by
  have hnot : ∀ w : Fin (2 * m) ⊕ Fin (2 * k),
      (Sum.inr w : D.Dart) ∉ pairPoints (D.joins s) := fun w h => by
    rw [pairPoints_joins_eq] at h
    obtain ⟨z, hz⟩ := h
    cases hz
  rw [circleSetoid_inl_iff, joinRel_iff (D.joins s) D.edge D.loops ∅
    ⟨D.edge_edge, fun w => ⟨fun h => (D.edge_ne w h).elim, fun h => h.elim⟩⟩
    (D.toRaw.joinable_joins s) (by rintro a b ⟨j, rfl, rfl⟩; exact ⟨hnot _, hnot _⟩)
    (hnot p) (hnot q)]
  change JoinRel (D.resolve s).1 _ [] _ _ ↔ _
  have hres : ∀ w, (D.resolve s).1 (Sum.inr w) = Sum.inr (D.partner s w) :=
    D.toRaw.resolve_inr s
  constructor
  · intro h
    let ρ : D.Dart → Option (Quot (TopStep D s e)) :=
      Sum.elim (fun _ => none) fun w => some (Quot.mk _ w)
    have key : ∀ a b, JoinRel (D.resolve s).1
        (fun a b => ∃ j, a = Sum.inr (Sum.inr j) ∧ b = Sum.inr (Sum.inr (e.partner j))) [] a b →
        ρ a = ρ b := fun a b h => by
      induction h with
      | rel a b h =>
        rcases h with rfl | ⟨j, rfl, rfl⟩ | h
        · rcases a with z | w
          · exact congrArg ρ (D.toRaw.resolve_inl s z).symm
          · exact (congrArg some (Quot.sound (.inl rfl))).trans (congrArg ρ (hres w)).symm
        · exact congrArg some (Quot.sound (.inr ⟨j, rfl, rfl⟩))
        · exact absurd h List.not_mem_nil
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact Quot.eqvGen_exact (Option.some_injective _ (key _ _ h))
  · intro h
    induction h with
    | rel a b h =>
      rcases h with rfl | ⟨j, rfl, rfl⟩
      · exact .rel _ _ (.inl (hres a))
      · exact .rel _ _ (.inr (.inl ⟨j, rfl, rfl⟩))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The stack of the curves of the resolution and the mirror image of the matching pairs the
bottom end points as the induced matching. -/
theorem stack_middleMatching (i : Fin (2 * m)) :
    (stack (D.partner s) (flipPartner e.1)).1 (Sum.inl i) =
      Sum.inl ((middleMatching D s e).partner i) :=
  (Sum.swap_swap _).symm.trans (congrArg Sum.swap ((middleMatching D s e).apply_inr i))

/-- **The bottom end points on one curve of the closed resolution are the arcs of a matching.** -/
theorem circleSetoid_bottom_iff (i i' : Fin (2 * m)) :
    circleSetoid D (endClosing D s id e.partner) (Sum.inl (Sum.inr (Sum.inl i)))
        (Sum.inl (Sum.inr (Sum.inl i'))) ↔
      i' = i ∨ i' = (middleMatching D s e).partner i := by
  rw [circleSetoid_inr_iff]
  have hP : ∀ {a b : ℕ} (d : TemperleyLiebB.Diagram a b), IsPairing d.1 ∅ := fun d =>
    ⟨d.2.1, fun w => ⟨fun h => (d.2.2.1 w h).elim, fun h => h.elim⟩⟩
  let ε := TemperleyLiebB.Diagram.flip e
  let π := D.pairing s (D.partner_isDiagram s)
  have hε : ∀ j, ε.1 (Sum.inl j) = Sum.inl (e.partner j) := fun j =>
    congrArg Sum.swap (e.apply_inr j)
  let L := (List.finRange (2 * k)).map (midPair (2 * m) (2 * k) 0)
  let R : (Fin (2 * m) ⊕ Fin (2 * k)) ⊕ (Fin (2 * k) ⊕ Fin 0) →
      (Fin (2 * m) ⊕ Fin (2 * k)) ⊕ (Fin (2 * k) ⊕ Fin 0) → Prop := fun _ _ => False
  have hglue : Relation.EqvGen (TopStep D s e) (Sum.inl i) (Sum.inl i') ↔
      JoinRel (Sum.map π.1 ε.1) R L (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl i')) := by
    have hmid : ∀ j, JoinRel (Sum.map π.1 ε.1) R L (Sum.inl (Sum.inr j)) (Sum.inr (Sum.inl j)) :=
      fun j => .rel _ _ (.inr (.inr (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)))
    constructor
    · intro h
      have key : ∀ a b, Relation.EqvGen (TopStep D s e) a b →
          JoinRel (Sum.map π.1 ε.1) R L (Sum.inl a) (Sum.inl b) := fun a b h => by
        induction h with
        | rel a b h =>
          rcases h with rfl | ⟨j, rfl, rfl⟩
          · exact .rel _ _ (.inl rfl)
          · exact ((hmid j).trans _ _ _ (.rel _ _ (.inl (congrArg Sum.inr (hε j))))).trans _ _ _
              ((hmid _).symm)
        | refl => exact .refl _
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
      exact key _ _ h
    · intro h
      let ρ : (Fin (2 * m) ⊕ Fin (2 * k)) ⊕ (Fin (2 * k) ⊕ Fin 0) → Fin (2 * m) ⊕ Fin (2 * k) :=
        Sum.elim id (Sum.elim Sum.inr fun z => z.elim0)
      have key : ∀ a b, JoinRel (Sum.map π.1 ε.1) R L a b →
          Relation.EqvGen (TopStep D s e) (ρ a) (ρ b) := fun a b h => by
        induction h with
        | rel a b h =>
          rcases h with rfl | h | h
          · rcases a with w | j | z
            · exact .rel _ _ (.inl rfl)
            · simp only [Sum.map_inr, hε]
              exact .rel _ _ (.inr ⟨j, rfl, rfl⟩)
            · exact z.elim0
          · exact h.elim
          · obtain ⟨j, -, hj⟩ := List.mem_map.1 h
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hj
            exact .refl _
        | refl => exact .refl _
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
      exact key _ _ h
  have hout : ∀ w : Fin (2 * m),
      (Sum.inl (Sum.inl w) : (Fin (2 * m) ⊕ Fin (2 * k)) ⊕ (Fin (2 * k) ⊕ Fin 0)) ∉ pairPoints L :=
    fun w h => by
      obtain ⟨j, h | h⟩ := (mem_pairPoints_map_finRange _ _ _).1 h <;> simp [midPair] at h
  rw [hglue, joinRel_iff L _ 0 ∅ (isPairing_sumMap (hP π) (hP ε))
    (joinable_map_finRange _ _ _ (fun j => by simp) (fun i j => by simp [midPair])
      (fun i j e => by simpa [midPair] using e) fun i j e => by simpa [midPair] using e)
    (fun _ _ h => h.elim) (hout i) (hout i')]
  change JoinRel (stackAll π.1 ε.1).1 R [] _ _ ↔ _
  have hinv := (isPairing_stackAll (hP π) (hP ε)).1
  have hstep : (stackAll π.1 ε.1).1 (Sum.inl (Sum.inl i)) =
      Sum.inl (Sum.inl ((middleMatching D s e).partner i)) :=
    (stackAll_outer (hP π) (hP ε) (Sum.inl i)).trans
      (congrArg (Sum.map Sum.inl Sum.inr) (stack_middleMatching D s e i))
  constructor
  · intro h
    have key : ∀ a b, JoinRel (stackAll π.1 ε.1).1 R [] a b →
        b = a ∨ b = (stackAll π.1 ε.1).1 a := fun a b h => by
      induction h with
      | rel a b h =>
        rcases h with rfl | h | h
        · exact .inr rfl
        · exact h.elim
        · exact absurd h List.not_mem_nil
      | refl => exact .inl rfl
      | symm a b _ ih =>
        rcases ih with rfl | rfl
        · exact .inl rfl
        · exact .inr (hinv a).symm
      | trans a b c _ _ ih ih' =>
        rcases ih with rfl | rfl
        · exact ih'
        · exact ih'.elim .inr fun h => .inl (h.trans (hinv a))
    refine (key _ _ h).imp (fun h => ?_) fun h => ?_
    · exact Sum.inl_injective (Sum.inl_injective h)
    · exact Sum.inl_injective (Sum.inl_injective (h.trans hstep))
  · rintro (rfl | rfl)
    · exact .refl _
    · exact .rel _ _ (.inl hstep)

/-- An arc of the induced matching stays on one curve of the closed resolution. -/
theorem circleSetoid_bottom_partner (i : Fin (2 * m)) :
    circleSetoid D (endClosing D s id e.partner) (Sum.inl (Sum.inr (Sum.inl i)))
      (Sum.inl (Sum.inr (Sum.inl ((middleMatching D s e).partner i)))) :=
  (circleSetoid_bottom_iff D s e i _).2 (.inr rfl)

end KhovanovArc
