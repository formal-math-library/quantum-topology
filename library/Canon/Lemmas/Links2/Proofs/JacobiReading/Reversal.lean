import Canon.Jacobi.SupportReversal
import Canon.Lemmas.SharedLemmasB.JacobiReading.Equivalence
import Canon.Lemmas.Jacobi.SupportReversal
import Canon.Topology.Knot.FiniteType.ChordDiagram.Adams
import Canon.Topology.Knot.FiniteType.JacobiDiagram.TransportKit

/-!
# The reversal of the circle of a Jacobi diagram

The proofs reverse the circle of a Jacobi diagram by renumbering the points on it backwards, with
the sign `(-1) ^ m` for `m` points. This is the official orientation-reversal map for the circle.

## Main result

* `Published2.Links.JacobiReading.mk_reverseLoop`: the two reversals agree.
-/

noncomputable section

open Jacobi SharedLemmasB.JacobiReading
open JacobiDiagram (HalfEdge IsDiagramMap transportDiagram)

namespace Published2.Links.JacobiReading

/-- The skeleton that consists of one circle. -/
abbrev circle : TangleSkeleton := TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1

/-- The one component of the skeleton. -/
abbrev loop : Fin circle.circles ⊕ Fin circle.arcs := .inl ⟨0, Nat.one_pos⟩

/-- The numbering of the points on the circle backwards. -/
def flip (n : ℕ) : HalfEdge circle Empty → HalfEdge circle Empty
  | .foot j t => .foot j (n - 1 - t)
  | e => e

/-- Every site of the legs is the circle. -/
theorem site_eq (s : Site circle Empty) : s = .inl loop := by
  obtain (⟨i, hi⟩ | i) | y := s
  · obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    rfl
  · exact i.elim0
  · exact y.elim

variable {D : JacobiDiagram circle Empty}

/-- The points on the circle have numbers below the bound. -/
theorem lt_indexBound {j t} (h : HalfEdge.foot j t ∈ D.ends) : t < D.indexBound := by
  unfold JacobiDiagram.indexBound
  refine lt_of_lt_of_le ?_ (Finset.le_sup h)
  exact Nat.lt_succ_self t

/-- The numbering backwards is one of the diagram. -/
theorem isDiagramMap_flip (D : JacobiDiagram circle Empty) :
    IsDiagramMap (flip D.indexBound) D where
  injOn := by
    rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) h (⟨v', k'⟩ | ⟨y', n'⟩ | ⟨j', t'⟩) h' e
    any_goals exact e
    any_goals cases e
    have := lt_indexBound h
    have := lt_indexBound h'
    obtain ⟨rfl, e⟩ := HalfEdge.foot.inj e
    rw [show t = t' by omega]
  inner v := ⟨v, 0, fun k => by rw [add_zero]; rfl⟩
  not_inner := by
    rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) h e
    exacts [e, e, e]

variable {E : ListedDiagram (Fin circle.circles ⊕ Fin circle.arcs)}
  {f : Jacobi.HalfEdge E.V E.L → HalfEdge circle Empty}

/-- Numbers that increase along a list, counted backwards, increase along the reversed list. -/
theorem pairwise_reverse {α : Type*} {l : List α} {t : α → ℕ} {n : ℕ}
    (h : (l.map t).Pairwise (· < ·)) (hn : ∀ a ∈ l, t a < n) :
    (l.reverse.map fun a => n - 1 - t a).Pairwise (· < ·) := by
  rw [List.map_reverse, List.pairwise_reverse]
  refine List.pairwise_map.2 <| (List.pairwise_map.1 h).imp_of_mem fun {a b} ha hb hab => ?_
  have := hn b hb
  omega

/-- The diagram with the numbering backwards is a reading of the reversed one. -/
theorem reads_reverseAt (hf : IsStraight (E.based Empty) f) (h : IsReading D (E.based Empty) f) :
    Reads (transportDiagram (flip D.indexBound) D (isDiagramMap_flip D))
      ((E.reverseAt loop).based Empty) := by
  have hE (a) : f a ∈ D.ends := (h.mem_ends _).2 ⟨a, rfl⟩
  refine ⟨fun a => flip D.indexBound (f a), IsStraight.isPlacement ⟨fun a b hab => hf.injective <|
    (isDiagramMap_flip D).injOn (hE a) (hE b) hab, fun v => (hf.vertex v).imp fun n hn i =>
    congrArg _ (hn i), fun s => ?_⟩, fun e => ?_, fun a => ?_⟩
  · obtain rfl := site_eq s
    obtain ⟨t, ht, hp⟩ := hf.leg (.inl loop)
    refine ⟨fun a => D.indexBound - 1 - t a, fun a ha => ?_, ?_⟩
    · exact congrArg _ (ht a (List.mem_reverse.1 ha))
    · exact pairwise_reverse hp fun a ha => lt_indexBound (ht a ha ▸ hE (.inr a))
  · rw [JacobiDiagram.transportDiagram_ends, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ((h.mem_ends x).1 hx).imp fun a ha => congrArg _ ha
    · rintro ⟨a, rfl⟩
      exact ⟨f a, hE a, rfl⟩
  · exact (JacobiDiagram.transportDiagram_pair _ (hE a)).trans (congrArg _ (h.pair a))

/-- The number of the points on the circle is the length of the list of legs. -/
theorem card_isInner (hf : IsStraight (E.based Empty) f) (h : IsReading D (E.based Empty) f) :
    (D.ends.filter fun e => e.isInner = false).card = (E.legs loop).length := by
  classical
  have hl : (D.ends.filter fun e => e.isInner = false) =
      ((E.legs loop).map fun a => f (.inr a)).toFinset := by
    ext e
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_map, h.mem_ends]
    constructor
    · rintro ⟨⟨⟨v, i⟩ | a, rfl⟩, he⟩
      · obtain ⟨n, hn⟩ := hf.vertex v
        rw [hn] at he
        cases he
      · obtain ⟨s, hs⟩ := (E.based Empty).legs_cover a
        obtain rfl := site_eq s
        exact ⟨a, hs, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨t, ht, -⟩ := hf.leg (.inl loop)
      exact ⟨⟨_, rfl⟩, ht a ha ▸ isInner_point _ _⟩
  rw [hl, List.toFinset_card_of_nodup, List.length_map]
  exact (E.legs_nodup loop).map fun a b hab => Sum.inr_injective (hf.injective hab)

variable (R : Type*) [CommRing R]

/-- The official space of the diagrams on a circle is that of the proofs. -/
def circleEquiv : SupportSpace R (Sum.isLeft : Fin circle.circles ⊕ Fin circle.arcs → Bool) ≃ₗ[R]
    JacobiSpace R circle Empty :=
  (BasedSpace.equivSupport R Sum.isLeft Empty).trans (basedEquiv circle Empty R)

/-- The class of a diagram goes to the class of its readings. -/
theorem circleEquiv_of (h : Reads D (E.based Empty)) :
    circleEquiv R (SupportSpace.of R _ E) = Submodule.Quotient.mk (.single D 1) :=
  (congrArg (basedEquiv circle Empty R) (BasedSpace.ofSupport_of E)).trans (basedEquiv_of h)

/-- The **reversal of the circle** of the proofs is the official one. -/
theorem mk_reverseLoop {x} (h : circleEquiv R x = Submodule.Quotient.mk (.single D 1)) :
    circleEquiv R (SupportSpace.reversal R Sum.isLeft loop x) =
      Submodule.Quotient.mk (D.reverseLoop R) := by
  obtain ⟨E, f, hf, hD⟩ := exists_isReading D
  obtain ⟨E, rfl⟩ : ∃ E' : ListedDiagram (Fin circle.circles ⊕ Fin circle.arcs),
    E'.based Empty = E := ⟨_, E.based_unbased fun y => y.elim⟩
  obtain rfl : SupportSpace.of R _ E = x :=
    (circleEquiv R).injective ((circleEquiv_of R ⟨f, hf.isPlacement, hD⟩).trans h.symm)
  rw [SupportSpace.reversal_of, map_smul, circleEquiv_of R (reads_reverseAt hf hD),
    ← card_isInner hf hD]
  exact congrArg (fun y => Submodule.Quotient.mk ((-1 : R) ^ _ • y))
    (JacobiDiagram.transport_eq_single R _ D (isDiagramMap_flip D)).symm

end Published2.Links.JacobiReading
