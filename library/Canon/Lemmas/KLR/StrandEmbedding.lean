import Canon.KLR.TensorProductAlgebra
import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# Homomorphisms of Webster's algebras that add black strands

A diagram of `T̃^λ` with black strands `ν` can be drawn among further black strands that stay
vertical and far from it. `KLR.StrandEmbedding lam ν ν'` records where the strands go: the triple
of `ν'` with the further strands for each triple of `ν`, and the new position of each black
strand. It gives non-unital homomorphisms `StendhalAlgebra.strandMap` and
`TensorProductAlgebra.strandMap` that send each generator to the generator with the same
picture; the unit goes to the sum of the idempotents of the new triples.
-/

universe u v

open Finset

namespace KLR

open KLRAlgebra (Seq lo hi evalTwo divDiff)

variable {I : Type u}

/-- A way to draw the triples with black strands `ν` among those with black strands `ν'`, with
further black strands that are not met by the diagrams: a map of the triples and a map of the
positions of the black strands, both injective, such that neighbours stay neighbours, the
labels of the old strands are kept, no red strand comes between neighbours, the exchange of two
neighbours is kept, a step across a red strand stays a step of the same strand across the same
red strand, and violated triples stay violated. -/
def StrandEmbedding {l : ℕ} (lam : Fin l → I → ℕ) (ν ν' : Multiset I) : Type u :=
  { p : (StendhalTriple lam ν → StendhalTriple lam ν') ×
      (Fin (Multiset.card ν) → Fin (Multiset.card ν')) //
    Function.Injective p.1 ∧ Function.Injective p.2 ∧
      (∀ a : Fin (Multiset.card ν - 1), (p.2 (hi a) : ℕ) = p.2 (lo a) + 1) ∧
      (∀ s a, (p.1 s).seq (p.2 a) = s.seq a) ∧
      (∀ (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)), s.Adjacent a →
        ∀ m, ((p.1 s).kappa m : ℕ) ≠ p.2 (hi a)) ∧
      (∀ (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1))
        (b : Fin (Multiset.card ν' - 1)), (b : ℕ) = p.2 (lo a) →
        (p.1 (s.swap a)).seq = (p.1 s).seq.swap b) ∧
      (∀ (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)),
        (p.1 (s.swap a)).kappa = (p.1 s).kappa) ∧
      (∀ (s t : StendhalTriple lam ν) (m : Fin l), s.Step m t → (p.1 s).Step m (p.1 t)) ∧
      (∀ (s t : StendhalTriple lam ν) (m : Fin l) (h : s.Step m t),
        ((p.1 s).kappa m : ℕ) = p.2 h.strand) ∧
      ∀ s : StendhalTriple lam ν, s.IsViolated → (p.1 s).IsViolated }

namespace StrandEmbedding

variable {l : ℕ} {lam : Fin l → I → ℕ} {ν ν' : Multiset I} (ι : StrandEmbedding lam ν ν')

/-- The triple with the further strands. -/
def triple : StendhalTriple lam ν → StendhalTriple lam ν' :=
  ι.1.1

/-- The new position of a black strand. -/
def pos : Fin (Multiset.card ν) → Fin (Multiset.card ν') :=
  ι.1.2

/-- Different triples stay different when the further strands are drawn. -/
theorem triple_injective : Function.Injective ι.triple :=
  ι.2.1

/-- Different black strands get different new positions. -/
theorem pos_injective : Function.Injective ι.pos :=
  ι.2.2.1

/-- Neighbouring black strands stay neighbours: the new position of the right one is next to that of
the left one. -/
theorem pos_hi (a : Fin (Multiset.card ν - 1)) : (ι.pos (hi a) : ℕ) = ι.pos (lo a) + 1 :=
  ι.2.2.2.1 a

/-- The old black strands keep their labels. -/
theorem seq_pos (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν)) :
    (ι.triple s).seq (ι.pos a) = s.seq a :=
  ι.2.2.2.2.1 s a

/-- No red strand of the new triple stands between two old black strands that were neighbours. -/
theorem kappa_ne (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)) (h : s.Adjacent a)
    (m : Fin l) : ((ι.triple s).kappa m : ℕ) ≠ ι.pos (hi a) :=
  ι.2.2.2.2.2.1 s a h m

/-- Exchanging two neighbouring old black strands does not move the red strands of the new
triple. -/
theorem kappa_swap (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)) :
    (ι.triple (s.swap a)).kappa = (ι.triple s).kappa :=
  ι.2.2.2.2.2.2.2.1 s a

/-- A step across a red strand stays a step across the same red strand. -/
theorem step {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) :
    (ι.triple s).Step m (ι.triple t) :=
  ι.2.2.2.2.2.2.2.2.1 s t m h

/-- In a step the strand that crosses the red strand is the same black strand, at its new
position. -/
theorem kappa_strand {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) :
    ((ι.triple s).kappa m : ℕ) = ι.pos h.strand :=
  ι.2.2.2.2.2.2.2.2.2.1 s t m h

/-- Violated triples stay violated. -/
theorem isViolated (s : StendhalTriple lam ν) (h : s.IsViolated) : (ι.triple s).IsViolated :=
  ι.2.2.2.2.2.2.2.2.2.2 s h

/-- The new position of a pair of neighbouring black strands. -/
def pair (a : Fin (Multiset.card ν - 1)) : Fin (Multiset.card ν' - 1) :=
  ⟨ι.pos (lo a), by have := ι.pos_hi a; omega⟩

/-- Exchanging two neighbouring old black strands exchanges their labels in the new triple. -/
theorem seq_swap (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)) :
    (ι.triple (s.swap a)).seq = (ι.triple s).seq.swap (ι.pair a) :=
  ι.2.2.2.2.2.2.1 s a (ι.pair a) rfl

/-- The right strand of the new pair of neighbours is the right strand of the old pair, at its new
position. -/
theorem hi_pair (a : Fin (Multiset.card ν - 1)) : hi (ι.pair a) = ι.pos (hi a) :=
  Fin.ext (ι.pos_hi a).symm

/-- Different pairs of neighbouring black strands give different new pairs. -/
theorem pair_injective : Function.Injective ι.pair := fun a b h => by
  have h1 : ι.pos (lo a) = ι.pos (lo b) := congrArg lo h
  have h2 := congrArg Fin.val (ι.pos_injective h1)
  exact Fin.ext h2

/-- Exchanging two neighbouring black strands and then drawing the further strands is the same as
drawing them first. -/
theorem triple_swap (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)) :
    ι.triple (s.swap a) = (ι.triple s).swap (ι.pair a) :=
  StendhalTriple.ext (ι.seq_swap s a) (ι.kappa_swap s a)

/-- Neighbours with no red strand between them stay neighbours with no red strand between them. -/
theorem adjacent {s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)} (h : s.Adjacent a) :
    (ι.triple s).Adjacent (ι.pair a) := fun m => by
  rw [ι.hi_pair]
  exact ι.kappa_ne s a h m

/-- The strand that crosses in the new step is the old crossing strand, at its new position. -/
theorem strand {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) :
    (ι.step h).strand = ι.pos h.strand :=
  Fin.ext (ι.kappa_strand h)

/-- The left strand of a new pair has the label of the left strand of the old pair. -/
theorem seq_lo (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)) :
    (ι.triple s).seq (lo (ι.pair a)) = s.seq (lo a) := ι.seq_pos s (lo a)

/-- The right strand of a new pair has the label of the right strand of the old pair. -/
theorem seq_hi (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)) :
    (ι.triple s).seq (hi (ι.pair a)) = s.seq (hi a) := by
  rw [ι.hi_pair, ι.seq_pos]

/-- The new position of the left strand of a pair is the left strand of the new pair. -/
theorem pos_lo (a : Fin (Multiset.card ν - 1)) : ι.pos (lo a) = lo (ι.pair a) := rfl

/-- The new position of the right strand of a pair is the right strand of the new pair. -/
theorem pos_hi' (a : Fin (Multiset.card ν - 1)) : ι.pos (hi a) = hi (ι.pair a) :=
  (ι.hi_pair a).symm

/-- A black strand other than the left strand of a pair does not get the new position of that
strand. -/
theorem pos_ne_lo {a : Fin (Multiset.card ν - 1)} {b : Fin (Multiset.card ν)} (h : b ≠ lo a) :
    ι.pos b ≠ lo (ι.pair a) := fun h' => h (ι.pos_injective h')

/-- A black strand other than the right strand of a pair does not get the new position of that
strand. -/
theorem pos_ne_hi {a : Fin (Multiset.card ν - 1)} {b : Fin (Multiset.card ν)} (h : b ≠ hi a) :
    ι.pos b ≠ hi (ι.pair a) := fun h' => h (ι.pos_injective (h'.trans (ι.hi_pair a)))

/-- Two pairs of neighbours that do not follow each other do not follow each other at their new
positions. -/
theorem hi_pair_ne_lo_pair {a b : Fin (Multiset.card ν - 1)} (h : hi a ≠ lo b) :
    hi (ι.pair a) ≠ lo (ι.pair b) := fun h' =>
  h (ι.pos_injective ((ι.hi_pair a).symm.trans h'))

/-- Two pairs of neighbours that follow each other (three neighbouring strands) follow each other at
their new positions. -/
theorem hi_pair_eq_lo_pair {a b : Fin (Multiset.card ν - 1)} (h : hi a = lo b) :
    hi (ι.pair a) = lo (ι.pair b) := by
  rw [ι.hi_pair, h]
  rfl

/-- A step between swapped triples, after the strands are added. -/
theorem step_swap {s t : StendhalTriple lam ν} {m : Fin l} {a : Fin (Multiset.card ν - 1)}
    (h : (s.swap a).Step m (t.swap a)) :
    ((ι.triple s).swap (ι.pair a)).Step m ((ι.triple t).swap (ι.pair a)) := by
  rw [← ι.triple_swap, ← ι.triple_swap]
  exact ι.step h

open StendhalAlgebra

/-- The generator of `T̃^λ` for the black strands `ν'` with the same picture as a generator for
the black strands `ν`. -/
def gen : Gen lam ν → Gen lam ν'
  | Sum.inl s => Sum.inl (ι.triple s)
  | Sum.inr (Sum.inl (a, s)) => Sum.inr (Sum.inl (ι.pos a, ι.triple s))
  | Sum.inr (Sum.inr (Sum.inl ⟨(a, s), h⟩)) =>
    Sum.inr (Sum.inr (Sum.inl ⟨(ι.pair a, ι.triple s), ι.adjacent h⟩))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(m, s, t), h⟩))) =>
    Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(m, ι.triple s, ι.triple t), ι.step h⟩)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(m, s, t), h⟩))) =>
    Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(m, ι.triple s, ι.triple t), ι.step h⟩)))

variable {k : Type v} [CommRing k]

/-- The homomorphism of free algebras that sends each generator to the generator with the same
picture. -/
noncomputable def freeMap : FreeAlgebra k (Gen lam ν) →ₐ[k] FreeAlgebra k (Gen lam ν') :=
  FreeAlgebra.lift k fun g => FreeAlgebra.ι k (ι.gen g)

/-- The homomorphism of free algebras sends the generator `e(s)` to the generator of the new
triple. -/
@[simp]
theorem freeMap_idemF (s : StendhalTriple lam ν) :
    ι.freeMap (idemF s : FreeAlgebra k (Gen lam ν)) = idemF (ι.triple s) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The homomorphism of free algebras sends a dot to the dot on the same strand, at its new
position. -/
@[simp]
theorem freeMap_dotF (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    ι.freeMap (dotF a s : FreeAlgebra k (Gen lam ν)) = dotF (ι.pos a) (ι.triple s) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The homomorphism of free algebras sends a crossing of two black strands to the crossing of the
same strands, at their new positions. -/
@[simp]
theorem freeMap_crossF (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    ι.freeMap (crossF a s h : FreeAlgebra k (Gen lam ν)) =
      crossF (ι.pair a) (ι.triple s) (ι.adjacent h) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The homomorphism of free algebras sends a crossing `up` to the crossing `up` of the new step. -/
@[simp]
theorem freeMap_upF {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    ι.freeMap (upF h : FreeAlgebra k (Gen lam ν)) = upF (ι.step h) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The homomorphism of free algebras sends a crossing `down` to the crossing `down` of the new
step. -/
@[simp]
theorem freeMap_downF {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    ι.freeMap (downF h : FreeAlgebra k (Gen lam ν)) = downF (ι.step h) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The images of the relations of composition are relations of composition, except for the
relation that the idempotents add up to `1`. -/
theorem freeMap_idemRel {p q : FreeAlgebra k (Gen lam ν)} (h : IdemRel p q) :
    IdemRel (ι.freeMap p) (ι.freeMap q) ∨
      (p = ∑ᶠ s : StendhalTriple lam ν, idemF s ∧ q = 1) := by
  rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | h | ⟨a, s, rfl, rfl⟩ |
    ⟨a, s, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩
  · exact Or.inl (Or.inl ⟨ι.triple s, by simp, by simp⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨ι.triple s, ι.triple t, ι.triple_injective.ne hst,
      by simp, by simp⟩))
  · exact Or.inr h
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨ι.pos a, ι.triple s, by simp, by simp⟩))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ι.pair a, ι.triple s, ι.adjacent h,
      by simp [ι.triple_swap], by simp⟩)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, ι.triple s, ι.triple t,
      ι.step h, by simp, by simp⟩))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, ι.triple s, ι.triple t,
      ι.step h, by simp, by simp⟩))))))

/-- The images of the isotopy relations are isotopy relations. -/
theorem freeMap_isotopyRel {p q : FreeAlgebra k (Gen lam ν)} (h : IsotopyRel p q) :
    IsotopyRel (ι.freeMap p) (ι.freeMap q) := by
  rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, h, hb1, hb2, rfl, rfl⟩ |
    ⟨a, b, s, ha, hb, hab, h1, h2, rfl, rfl⟩ | ⟨b, m, s, t, h, rfl, rfl⟩ |
    ⟨b, m, s, t, h, rfl, rfl⟩ | ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
    ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ | ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩
  · exact Or.inl ⟨ι.pos a, ι.pos b, ι.triple s, by simp, by simp⟩
  · exact Or.inr (Or.inl ⟨ι.pair a, ι.pos b, ι.triple s, ι.adjacent h, ι.pos_ne_lo hb1,
      ι.pos_ne_hi hb2, by simp, by simp [ι.triple_swap]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ι.pair a, ι.pair b, ι.triple s, ι.adjacent ha, ι.adjacent hb,
      ι.pair_injective.ne hab, ι.hi_pair_ne_lo_pair h1, ι.hi_pair_ne_lo_pair h2,
      by simp [ι.triple_swap], by simp [ι.triple_swap]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ι.pos b, m, ι.triple s, ι.triple t, ι.step h,
      by simp, by simp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ι.pos b, m, ι.triple s, ι.triple t, ι.step h,
      by simp, by simp⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ι.pair a, m, ι.triple s, ι.triple t,
      ι.step h, ι.step_swap h', ι.adjacent hs, ι.adjacent ht, by simp,
      by simp [ι.triple_swap]⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ι.pair a, m, ι.triple s,
      ι.triple t, ι.step h, ι.step_swap h', ι.adjacent hs, ι.adjacent ht, by simp,
      by simp [ι.triple_swap]⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, m', ι.triple s,
      ι.triple t, ι.triple t', ι.triple u, ι.step h1, ι.step h2, ι.step h1', ι.step h2', hm,
      by simp, by simp⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, m',
      ι.triple s, ι.triple t, ι.triple t', ι.triple u, ι.step h1, ι.step h2, ι.step h1',
      ι.step h2', hm, by simp, by simp⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, m',
      ι.triple s, ι.triple t, ι.triple t', ι.triple u, ι.step h1, ι.step h2, ι.step h1',
      ι.step h2', hm, by simp, by simp⟩))))))))

/-- Two neighbouring black strands with different labels have different labels at their new
positions. -/
theorem seq_lo_ne_seq_hi {s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)}
    (h : s.seq (lo a) ≠ s.seq (hi a)) :
    (ι.triple s).seq (lo (ι.pair a)) ≠ (ι.triple s).seq (hi (ι.pair a)) := by
  rw [ι.seq_lo, ι.seq_hi]
  exact h

/-- Two neighbouring black strands with the same label have the same label at their new
positions. -/
theorem seq_lo_eq_seq_hi {s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)}
    (h : s.seq (lo a) = s.seq (hi a)) :
    (ι.triple s).seq (lo (ι.pair a)) = (ι.triple s).seq (hi (ι.pair a)) := by
  rw [ι.seq_lo, ι.seq_hi]
  exact h

/-- The images of the relations of the Khovanov–Lauda–Rouquier algebra are relations of the
same kind. -/
theorem freeMap_blackRel (Q : I → I → MvPolynomial (Fin 2) k) {p q : FreeAlgebra k (Gen lam ν)}
    (h : BlackRel Q p q) : BlackRel Q (ι.freeMap p) (ι.freeMap q) := by
  rcases h with ⟨a, s, h, hne, rfl, rfl⟩ | ⟨a, s, h, hne, rfl, rfl⟩ | ⟨a, s, h, heq, rfl, rfl⟩ |
    ⟨a, s, h, heq, rfl, rfl⟩ | ⟨a, s, h, heq, rfl, rfl⟩ | ⟨a, s, h, hne, rfl, rfl⟩ |
    ⟨a, b, s, ha, hb, hab, hn, rfl, rfl⟩ | ⟨a, b, s, ha, hb, hab, h1, h2, rfl, rfl⟩
  · exact Or.inl ⟨ι.pair a, ι.triple s, ι.adjacent h, ι.seq_lo_ne_seq_hi hne,
      by simp [ι.pos_lo], by simp [ι.triple_swap, ι.pos_hi']⟩
  · exact Or.inr (Or.inl ⟨ι.pair a, ι.triple s, ι.adjacent h, ι.seq_lo_ne_seq_hi hne,
      by simp [ι.pos_hi'], by simp [ι.triple_swap, ι.pos_lo]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ι.pair a, ι.triple s, ι.adjacent h, ι.seq_lo_eq_seq_hi heq,
      by simp [ι.pos_lo], by simp [ι.pos_hi']⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ι.pair a, ι.triple s, ι.adjacent h,
      ι.seq_lo_eq_seq_hi heq, by simp [ι.pos_hi'], by simp [ι.pos_lo]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ι.pair a, ι.triple s, ι.adjacent h,
      ι.seq_lo_eq_seq_hi heq, by simp [ι.triple_swap], by simp⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ι.pair a, ι.triple s, ι.adjacent h,
      ι.seq_lo_ne_seq_hi hne, by simp [ι.triple_swap],
      by simp [KLRAlgebra.map_evalTwo, ι.seq_lo, ι.seq_hi, ι.pos_lo, ι.pos_hi']⟩)))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ι.pair a, ι.pair b,
      ι.triple s, ι.adjacent ha, ι.adjacent hb, ι.hi_pair_eq_lo_pair hab, ?_,
      by simp [ι.triple_swap], by simp [ι.triple_swap]⟩))))))
    rw [ι.seq_lo, ι.seq_hi, ι.seq_hi]
    exact hn
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ι.pair a, ι.pair b,
      ι.triple s, ι.adjacent ha, ι.adjacent hb, ι.hi_pair_eq_lo_pair hab, ?_,
      ι.seq_lo_ne_seq_hi h2, by simp [ι.triple_swap],
      by simp [KLRAlgebra.map_divDiff, ι.triple_swap, ι.seq_lo, ι.seq_hi, ι.pos_lo,
        ι.pos_hi']⟩))))))
    rw [ι.seq_lo, ι.seq_hi]
    exact h1

/-- If the strand that crosses a red strand is the left strand of a pair of neighbours, the same
holds at the new positions. -/
theorem strand_eq_lo {s t : StendhalTriple lam ν} {m : Fin l} {a : Fin (Multiset.card ν - 1)}
    (h : s.Step m t) (ha : h.strand = lo a) : (ι.step h).strand = lo (ι.pair a) := by
  rw [ι.strand h, ha]
  rfl

/-- The images of the relations with a red strand are relations with a red strand. -/
theorem freeMap_redRel {p q : FreeAlgebra k (Gen lam ν)}
    (h : RedRel lam p q) : RedRel lam (ι.freeMap p) (ι.freeMap q) := by
  rcases h with ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ |
    ⟨a, m, s, t, u, h1, h2, h1', h2', hs, hu, hstr, rfl, rfl⟩ |
    ⟨a, m, s, t, u, h1, h2, h1', h2', hs, hu, hstr, rfl, rfl⟩ |
    ⟨a, m, r, s, t, h1, h2, h1', h2', hr, ht, hstr, hne, rfl, rfl⟩ |
    ⟨a, m, r, s, t, h1, h2, h1', h2', hr, ht, hstr, heq, rfl, rfl⟩
  · exact Or.inl ⟨m, ι.triple s, ι.triple t, ι.step h, by simp,
      by simp [ι.strand h, ι.seq_pos]⟩
  · exact Or.inr (Or.inl ⟨m, ι.triple s, ι.triple t, ι.step h, by simp,
      by simp [ι.strand h, ι.seq_pos]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ι.pair a, m, ι.triple s, ι.triple t, ι.triple u, ι.step h1,
      ι.step h2, ι.step_swap h1', ι.step_swap h2', ι.adjacent hs, ι.adjacent hu,
      ι.strand_eq_lo h1 hstr, by simp [ι.triple_swap], by simp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ι.pair a, m, ι.triple s, ι.triple t, ι.triple u,
      ι.step h1, ι.step h2, ι.step_swap h1', ι.step_swap h2', ι.adjacent hs, ι.adjacent hu,
      ι.strand_eq_lo h1 hstr, by simp [ι.triple_swap], by simp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ι.pair a, m, ι.triple r, ι.triple s,
      ι.triple t, ι.step h1, ι.step h2, ι.step_swap h1', ι.step_swap h2', ι.adjacent hr,
      ι.adjacent ht, ι.strand_eq_lo h1 hstr, ι.seq_lo_ne_seq_hi hne, by simp [ι.triple_swap],
      by simp [ι.triple_swap]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ι.pair a, m, ι.triple r, ι.triple s,
      ι.triple t, ι.step h1, ι.step h2, ι.step_swap h1', ι.step_swap h2', ι.adjacent hr,
      ι.adjacent ht, ι.strand_eq_lo h1 hstr, ι.seq_lo_eq_seq_hi heq, by simp [ι.triple_swap],
      by simp [ι.triple_swap, ι.seq_lo, ι.pos_lo, ι.pos_hi']⟩))))

/-- The images of the defining relations of `T̃^λ` are defining relations, except for the
relation that the idempotents add up to `1`. -/
theorem freeMap_rel (Q : I → I → MvPolynomial (Fin 2) k)
    {p q : FreeAlgebra k (Gen lam ν)} (h : Rel Q lam ν p q) :
    Rel Q lam ν' (ι.freeMap p) (ι.freeMap q) ∨
      (p = ∑ᶠ s : StendhalTriple lam ν, idemF s ∧ q = 1) := by
  rcases h with h | h | h | h
  · exact (ι.freeMap_idemRel h).imp Or.inl id
  · exact Or.inl (Or.inr (Or.inl (ι.freeMap_isotopyRel h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (ι.freeMap_blackRel Q h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (ι.freeMap_redRel h))))

end StrandEmbedding

namespace StendhalAlgebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν ν' : Multiset I} (ι : StrandEmbedding lam ν ν')

/-- The sum of the idempotents of the triples with the further strands: the image of the unit
when strands are added. -/
noncomputable def strandIdem : StendhalAlgebra Q lam ν' :=
  ∑ᶠ s : StendhalTriple lam ν, idem Q lam (ι.triple s)

/-- The image of the unit is the sum, over the finitely many old triples, of the idempotents of the
new triples. -/
theorem strandIdem_eq_sum :
    strandIdem Q lam ι = ∑ s : StendhalTriple lam ν, idem Q lam (ι.triple s) :=
  finsum_eq_sum_of_fintype _

/-- The idempotent of a new triple absorbs the image of the unit on the right. -/
@[simp]
theorem idem_mul_strandIdem (s : StendhalTriple lam ν) :
    idem Q lam (ι.triple s) * strandIdem Q lam ι = idem Q lam (ι.triple s) := by
  classical
  calc idem Q lam (ι.triple s) * strandIdem Q lam ι
      = idem Q lam (ι.triple s) * ∑ t : StendhalTriple lam ν, idem Q lam (ι.triple t) := by
        rw [strandIdem_eq_sum]
    _ = ∑ t : StendhalTriple lam ν, idem Q lam (ι.triple s) * idem Q lam (ι.triple t) :=
        Finset.mul_sum _ _ _
    _ = idem Q lam (ι.triple s) * idem Q lam (ι.triple s) :=
        Finset.sum_eq_single s
          (fun t _ hts => idem_mul_idem_of_ne Q lam (ι.triple_injective.ne hts.symm))
          (fun h => absurd (Finset.mem_univ s) h)
    _ = idem Q lam (ι.triple s) := idem_mul_idem Q lam _

/-- The idempotent of a new triple absorbs the image of the unit on the left. -/
@[simp]
theorem strandIdem_mul_idem (s : StendhalTriple lam ν) :
    strandIdem Q lam ι * idem Q lam (ι.triple s) = idem Q lam (ι.triple s) := by
  classical
  calc strandIdem Q lam ι * idem Q lam (ι.triple s)
      = (∑ t : StendhalTriple lam ν, idem Q lam (ι.triple t)) * idem Q lam (ι.triple s) := by
        rw [strandIdem_eq_sum]
    _ = ∑ t : StendhalTriple lam ν, idem Q lam (ι.triple t) * idem Q lam (ι.triple s) :=
        Finset.sum_mul _ _ _
    _ = idem Q lam (ι.triple s) * idem Q lam (ι.triple s) :=
        Finset.sum_eq_single s
          (fun t _ hts => idem_mul_idem_of_ne Q lam (ι.triple_injective.ne hts))
          (fun h => absurd (Finset.mem_univ s) h)
    _ = idem Q lam (ι.triple s) := idem_mul_idem Q lam _

/-- The image of the unit is an idempotent. -/
theorem strandIdem_mul_self : strandIdem Q lam ι * strandIdem Q lam ι = strandIdem Q lam ι :=
  calc strandIdem Q lam ι * strandIdem Q lam ι
      = (∑ t : StendhalTriple lam ν, idem Q lam (ι.triple t)) * strandIdem Q lam ι := by
        rw [← strandIdem_eq_sum]
    _ = ∑ t : StendhalTriple lam ν, idem Q lam (ι.triple t) * strandIdem Q lam ι :=
        Finset.sum_mul _ _ _
    _ = ∑ t : StendhalTriple lam ν, idem Q lam (ι.triple t) :=
        Finset.sum_congr rfl fun t _ => idem_mul_strandIdem Q lam ι t
    _ = strandIdem Q lam ι := (strandIdem_eq_sum Q lam ι).symm

/-- The image of a generator when strands are added: the class of the generator with the same
picture. -/
noncomputable def strandGen (g : Gen lam ν) : StendhalAlgebra Q lam ν' :=
  mk Q lam (FreeAlgebra.ι k (ι.gen g))

/-- The image of a generator absorbs the image of the unit on the right. -/
theorem strandGen_mul_strandIdem (g : Gen lam ν) :
    strandGen Q lam ι g * strandIdem Q lam ι = strandGen Q lam ι g := by
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact idem_mul_strandIdem Q lam ι s
  · change dot Q lam (ι.pos a) (ι.triple s) * _ = dot Q lam (ι.pos a) (ι.triple s)
    rw [← dot_mul_idem, mul_assoc, idem_mul_strandIdem]
  · change cross Q lam (ι.pair a) (ι.triple s) (ι.adjacent h) * _ =
      cross Q lam (ι.pair a) (ι.triple s) (ι.adjacent h)
    rw [← cross_mul_idem, mul_assoc, idem_mul_strandIdem]
  · change up Q lam (ι.step h) * _ = up Q lam (ι.step h)
    rw [← up_mul_idem, mul_assoc, idem_mul_strandIdem]
  · change down Q lam (ι.step h) * _ = down Q lam (ι.step h)
    rw [← down_mul_idem, mul_assoc, idem_mul_strandIdem]

/-- The image of a generator absorbs the image of the unit on the left. -/
theorem strandIdem_mul_strandGen (g : Gen lam ν) :
    strandIdem Q lam ι * strandGen Q lam ι g = strandGen Q lam ι g := by
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact strandIdem_mul_idem Q lam ι s
  · change _ * dot Q lam (ι.pos a) (ι.triple s) = dot Q lam (ι.pos a) (ι.triple s)
    rw [← idem_mul_dot, ← mul_assoc, strandIdem_mul_idem]
  · change _ * cross Q lam (ι.pair a) (ι.triple s) (ι.adjacent h) =
      cross Q lam (ι.pair a) (ι.triple s) (ι.adjacent h)
    rw [← idem_mul_cross, ← mul_assoc, ← ι.triple_swap, strandIdem_mul_idem]
  · change _ * up Q lam (ι.step h) = up Q lam (ι.step h)
    rw [← idem_mul_up, ← mul_assoc, strandIdem_mul_idem]
  · change _ * down Q lam (ι.step h) = down Q lam (ι.step h)
    rw [← idem_mul_down, ← mul_assoc, strandIdem_mul_idem]

/-- The images of the generators extend to words: the value of a word is the class of the word of
the generators with the same pictures. -/
theorem lift_strandGen (p : FreeAlgebra k (Gen lam ν)) :
    FreeAlgebra.lift k (strandGen Q lam ι) p = mk Q lam (ι.freeMap p) := by
  have h : FreeAlgebra.lift k (strandGen Q lam ι) = (mk Q lam).comp ι.freeMap := by
    apply FreeAlgebra.hom_ext
    funext g
    simp [strandGen, StrandEmbedding.freeMap]
  rw [h]
  rfl

/-- The images of the generators satisfy the relations of `T̃^λ` after multiplication with the image
of the unit. -/
theorem lift_strandGen_rel ⦃p q : FreeAlgebra k (Gen lam ν)⦄ (h : Rel Q lam ν p q) :
    FreeAlgebra.lift k (strandGen Q lam ι) p * strandIdem Q lam ι =
      FreeAlgebra.lift k (strandGen Q lam ι) q * strandIdem Q lam ι := by
  rw [lift_strandGen, lift_strandGen]
  rcases ι.freeMap_rel Q h with h | ⟨rfl, rfl⟩
  · rw [mk_rel Q lam h]
  · rw [map_one, map_one, one_mul, finsum_eq_sum_of_fintype, map_sum, map_sum]
    simp only [StrandEmbedding.freeMap_idemF, mk_idemF]
    rw [← strandIdem_eq_sum, strandIdem_mul_self]

/-- The non-unital homomorphism `T̃^λ_ν → T̃^λ_ν'` that draws the diagrams among further black
strands: it sends each generator to the generator with the same picture, and the unit to the
sum of the idempotents of the new triples. -/
noncomputable def strandMap : StendhalAlgebra Q lam ν →ₙₐ[k] StendhalAlgebra Q lam ν' :=
  (KLRAlgebra.quotLift (Rel Q lam ν)
    (KLRAlgebra.freeCut (strandGen Q lam ι) (strandIdem Q lam ι) (strandIdem_mul_self Q lam ι)
      fun g => by rw [strandGen_mul_strandIdem, strandIdem_mul_strandGen])
    (lift_strandGen_rel Q lam ι) :)

/-- The map that adds strands sends the class of a word to the class of the word with the same
pictures, times the image of the unit. -/
theorem strandMap_mk (p : FreeAlgebra k (Gen lam ν)) :
    strandMap Q lam ι (mk Q lam p) = mk Q lam (ι.freeMap p) * strandIdem Q lam ι := by
  rw [← lift_strandGen]
  exact KLRAlgebra.quotLift_mk (Rel Q lam ν) _ _ p

/-- The map that adds strands sends the unit to the sum of the idempotents of the new triples. -/
@[simp]
theorem strandMap_one : strandMap Q lam ι 1 = strandIdem Q lam ι := by
  rw [← map_one (mk Q lam), strandMap_mk, map_one, map_one, one_mul]

/-- The map that adds strands sends `e(s)` to the idempotent of the new triple. -/
@[simp]
theorem strandMap_idem (s : StendhalTriple lam ν) :
    strandMap Q lam ι (idem Q lam s) = idem Q lam (ι.triple s) := by
  rw [idem, strandMap_mk, StrandEmbedding.freeMap_idemF]
  exact idem_mul_strandIdem Q lam ι s

/-- The map that adds strands sends a dot to the dot on the same strand, at its new position. -/
@[simp]
theorem strandMap_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    strandMap Q lam ι (dot Q lam a s) = dot Q lam (ι.pos a) (ι.triple s) := by
  rw [dot, strandMap_mk, StrandEmbedding.freeMap_dotF]
  exact strandGen_mul_strandIdem Q lam ι (Sum.inr (Sum.inl (a, s)))

/-- The map that adds strands sends a crossing of two black strands to the crossing of the same
strands, at their new positions. -/
@[simp]
theorem strandMap_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    strandMap Q lam ι (cross Q lam a s h) = cross Q lam (ι.pair a) (ι.triple s) (ι.adjacent h) := by
  rw [cross, strandMap_mk, StrandEmbedding.freeMap_crossF]
  exact strandGen_mul_strandIdem Q lam ι (Sum.inr (Sum.inr (Sum.inl ⟨(a, s), h⟩)))

/-- The map that adds strands sends a crossing `up` to the crossing `up` of the new step. -/
@[simp]
theorem strandMap_up {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    strandMap Q lam ι (up Q lam h) = up Q lam (ι.step h) := by
  rw [up, strandMap_mk, StrandEmbedding.freeMap_upF]
  exact strandGen_mul_strandIdem Q lam ι (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(m, s, t), h⟩))))

/-- The map that adds strands sends a crossing `down` to the crossing `down` of the new step. -/
@[simp]
theorem strandMap_down {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    strandMap Q lam ι (down Q lam h) = down Q lam (ι.step h) := by
  rw [down, strandMap_mk, StrandEmbedding.freeMap_downF]
  exact strandGen_mul_strandIdem Q lam ι (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(m, s, t), h⟩))))

section Grading

variable (c : I → I → ℤ) (d : I → ℤ)

/-- A generator and its image when strands are added have the same degree. -/
theorem genDegree_gen (g : Gen lam ν) : genDegree c d lam (ι.gen g) = genDegree c d lam g := by
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · rfl
  · exact congrArg (fun i => 2 * d i) (ι.seq_pos s a)
  · change -c ((ι.triple s).seq (lo (ι.pair a))) ((ι.triple s).seq (hi (ι.pair a))) =
      -c (s.seq (lo a)) (s.seq (hi a))
    rw [ι.seq_lo, ι.seq_hi]
  · change d ((ι.triple s).seq (ι.step h).strand) * lam m ((ι.triple s).seq (ι.step h).strand) =
      d (s.seq h.strand) * lam m (s.seq h.strand)
    rw [ι.strand h, ι.seq_pos]
  · change d ((ι.triple s).seq (ι.step h).strand) * lam m ((ι.triple s).seq (ι.step h).strand) =
      d (s.seq h.strand) * lam m (s.seq h.strand)
    rw [ι.strand h, ι.seq_pos]

/-- The image of the unit has degree `0`. -/
theorem strandIdem_mem_grading : strandIdem Q lam ι ∈ grading c d Q lam ν' 0 := by
  rw [strandIdem_eq_sum]
  exact Submodule.sum_mem _ fun s _ => idem_mem_grading Q lam c d (ι.triple s)

/-- Adding strands keeps the degrees. -/
theorem strandMap_mem_grading {x : StendhalAlgebra Q lam ν} {n : ℤ}
    (hx : x ∈ grading c d Q lam ν n) : strandMap Q lam ι x ∈ grading c d Q lam ν' n := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    have h1 : (w.map fun g => mk Q lam (FreeAlgebra.ι k g)).prod =
        mk Q lam ((w.map (FreeAlgebra.ι k)).prod) := by
      rw [map_list_prod, List.map_map]
      rfl
    have h2 : mk Q lam (ι.freeMap ((w.map (FreeAlgebra.ι k)).prod)) =
        ((w.map ι.gen).map fun g => mk Q lam (FreeAlgebra.ι k g)).prod := by
      rw [map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun g _ => ?_)
      simp [StrandEmbedding.freeMap]
    have h3 : ((w.map ι.gen).map (genDegree c d lam)).sum = n := by
      rw [List.map_map, ← hw]
      exact congrArg List.sum (List.map_congr_left fun g _ => genDegree_gen lam ι c d g)
    rw [h1, strandMap_mk, h2, ← add_zero n, ← h3]
    exact mul_mem_grading Q lam c d (prod_mem_grading Q lam c d (w.map ι.gen))
      (strandIdem_mem_grading Q lam ι c d)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

end Grading

end StendhalAlgebra

namespace TensorProductAlgebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν ν' : Multiset I} (ι : StrandEmbedding lam ν ν')

/-- The non-unital homomorphism `T^λ_ν → T^λ_ν'` that draws the diagrams among further black
strands: it sends the class of each generator to the class of the generator with the same
picture. -/
noncomputable def strandMap : TensorProductAlgebra Q lam ν →ₙₐ[k] TensorProductAlgebra Q lam ν' :=
  (KLRAlgebra.quotLift (Rel Q lam ν)
    ((mk Q lam (ν := ν')).toNonUnitalAlgHom.comp (StendhalAlgebra.strandMap Q lam ι))
    (by
      rintro _ _ ⟨s, hs, rfl, rfl⟩
      change mk Q lam (StendhalAlgebra.strandMap Q lam ι (StendhalAlgebra.idem Q lam s)) =
        mk Q lam (StendhalAlgebra.strandMap Q lam ι 0)
      rw [StendhalAlgebra.strandMap_idem, map_zero, map_zero]
      exact idem_eq_zero_of_isViolated Q lam (ι.isViolated s hs)) :)

/-- The map of `T^λ` that adds strands is induced by the map of `T̃^λ`. -/
@[simp]
theorem strandMap_mk (x : StendhalAlgebra Q lam ν) :
    strandMap Q lam ι (mk Q lam x) = mk Q lam (StendhalAlgebra.strandMap Q lam ι x) :=
  KLRAlgebra.quotLift_mk (Rel Q lam ν) _ _ x

/-- The map of `T^λ` that adds strands sends `e(s)` to the idempotent of the new triple. -/
@[simp]
theorem strandMap_idem (s : StendhalTriple lam ν) :
    strandMap Q lam ι (idem Q lam s) = idem Q lam (ι.triple s) := by
  rw [idem, strandMap_mk, StendhalAlgebra.strandMap_idem]
  rfl

/-- The map of `T^λ` that adds strands sends the unit to the sum of the idempotents of the new
triples. -/
theorem strandMap_one :
    strandMap Q lam ι 1 = ∑ s : StendhalTriple lam ν, idem Q lam (ι.triple s) := by
  rw [← sum_idem Q lam, map_sum]
  exact Finset.sum_congr rfl fun s _ => strandMap_idem Q lam ι s

/-- Adding strands keeps the degrees. -/
theorem strandMap_mem_grading (c : I → I → ℤ) (d : I → ℤ) {x : TensorProductAlgebra Q lam ν}
    {n : ℤ} (hx : x ∈ grading c d Q lam ν n) : strandMap Q lam ι x ∈ grading c d Q lam ν' n := by
  obtain ⟨x, hx, rfl⟩ := hx
  change strandMap Q lam ι (mk Q lam x) ∈ grading c d Q lam ν' n
  rw [strandMap_mk]
  exact mk_mem_grading Q lam c d (StendhalAlgebra.strandMap_mem_grading Q lam ι c d hx)

end TensorProductAlgebra

end KLR
