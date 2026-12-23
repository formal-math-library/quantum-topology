/-
Closures of relations on finite types, read off a finite computation; small finite types.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Closures of relations on finite types, by computation

The laws of a combinatorial pointed Heegaard diagram are about closures of relations: one cycle
of arcs on every circle, connectedness, one basepoint in every class of regions, the count of the
boundary cycles of the regions in the Euler characteristic.  This file reads such closures off a
finite computation (`reach`, `forall_eqvGen`, `forall_existsUnique_eqvGen`, `natCard_quot`,
`euler_intro`), for any finite data, and declares the small finite types of points, arcs and
regions from which the example diagrams are built.
-/

namespace PointedHeegaardDiagram.Examples

open Relation

/-- One growth step of a finite set along a relation. -/
def grow {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop) [DecidableRel r]
    (s : Finset α) : Finset α :=
  s ∪ Finset.univ.filter (fun b => ∃ c ∈ s, r c b)

/-- The points reached from `a` in at most `n` steps of `r`. -/
def reach {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop) [DecidableRel r]
    (a : α) (n : ℕ) : Finset α :=
  (grow r)^[n] {a}

/-- One more step of `reach` is one more growth step. -/
theorem reach_succ {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop) [DecidableRel r]
    (a : α) (n : ℕ) : reach r a (n + 1) = grow r (reach r a n) :=
  Function.iterate_succ_apply' (f := grow r) n {a}

/-- The start lies in every `reach`. -/
theorem mem_reach_self {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] (a : α) (n : ℕ) : a ∈ reach r a n := by
  induction n with
  | zero => exact Finset.mem_singleton_self a
  | succ n ih => rw [reach_succ]; exact Finset.mem_union_left _ ih

/-- What is reached is joined by a chain of steps. -/
theorem reflTransGen_of_mem_reach {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] {a b : α} {n : ℕ} (h : b ∈ reach r a n) : ReflTransGen r a b := by
  induction n generalizing b with
  | zero =>
    have h' : b ∈ ({a} : Finset α) := h
    rw [Finset.mem_singleton] at h'
    subst h'
    exact .refl
  | succ n ih =>
    rw [reach_succ, grow, Finset.mem_union, Finset.mem_filter] at h
    rcases h with h | ⟨_, c, hc, hcb⟩
    · exact ih h
    · exact (ih hc).tail hcb

/-- Once `reach` is closed, every chain of steps stays in it. -/
theorem mem_reach_of_reflTransGen {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] {a b : α} {n : ℕ} (hc : reach r a (n + 1) ⊆ reach r a n)
    (h : ReflTransGen r a b) : b ∈ reach r a n := by
  induction h with
  | refl => exact mem_reach_self r a n
  | tail _ hbc ih =>
    apply hc
    rw [reach_succ, grow]
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, _, ih, hbc⟩)

/-- The symmetric closure of a relation. -/
abbrev symmClosure {α : Type} (r : α → α → Prop) : α → α → Prop := fun x y => r x y ∨ r y x

/-- Chains of the symmetric closure run both ways. -/
theorem reflTransGen_symmClosure_symm {α : Type} (r : α → α → Prop) {a b : α}
    (h : ReflTransGen (symmClosure r) a b) : ReflTransGen (symmClosure r) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ReflTransGen.head (Or.symm hbc) ih

/-- The equivalence closure is the reflexive-transitive closure of the symmetric closure. -/
theorem eqvGen_iff_reflTransGen {α : Type} (r : α → α → Prop) {a b : α} :
    EqvGen r a b ↔ ReflTransGen (symmClosure r) a b := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact .single (Or.inl h)
    | refl x => exact .refl
    | symm x y _ ih => exact reflTransGen_symmClosure_symm r ih
    | trans x y z _ _ h1 h2 => exact h1.trans h2
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ hbc ih =>
      rcases hbc with h | h
      · exact .trans _ _ _ ih (.rel _ _ h)
      · exact .trans _ _ _ ih (.symm _ _ (.rel _ _ h))

/-- The equivalence closure, read off a closed `reach`. -/
theorem eqvGen_iff_mem_reach {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] {a b : α} {n : ℕ}
    (hc : reach (symmClosure r) a (n + 1) ⊆ reach (symmClosure r) a n) :
    EqvGen r a b ↔ b ∈ reach (symmClosure r) a n := by
  rw [eqvGen_iff_reflTransGen]
  exact ⟨mem_reach_of_reflTransGen _ hc, reflTransGen_of_mem_reach _⟩

/-- Everything is joined when every `reach` is everything. -/
theorem forall_eqvGen {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] (n : ℕ) (h : ∀ a b, b ∈ reach (symmClosure r) a n) :
    ∀ a b, EqvGen r a b :=
  fun a b => (eqvGen_iff_reflTransGen r).2 (reflTransGen_of_mem_reach _ (h a b))

/-- Chains of steps, read off `reach`. -/
theorem forall_reflTransGen {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] (Q : α → α → Prop) (n : ℕ) (h : ∀ a b, Q a b → b ∈ reach r a n) :
    ∀ a b, Q a b → ReflTransGen r a b :=
  fun a b hq => reflTransGen_of_mem_reach _ (h a b hq)

/-- Unique existence, read off a count. -/
theorem forall_existsUnique {α β : Type} [Fintype α] (P : β → α → Prop)
    [∀ b a, Decidable (P b a)] (h : ∀ b, (Finset.univ.filter (P b)).card = 1) :
    ∀ b, ∃! a, P b a := by
  intro b
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (h b)
  refine ⟨a, ?_, fun y hy => ?_⟩
  · have : a ∈ Finset.univ.filter (P b) := ha ▸ Finset.mem_singleton_self a
    exact (Finset.mem_filter.1 this).2
  · have : y ∈ Finset.univ.filter (P b) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
    rw [ha] at this
    exact Finset.mem_singleton.1 this

/-- One basepoint in each class, read off closed `reach`es. -/
theorem forall_existsUnique_eqvGen {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] {k : ℕ} (bp : Fin k → α) (n : ℕ)
    (hc : ∀ a, reach (symmClosure r) a (n + 1) ⊆ reach (symmClosure r) a n)
    (h : ∀ a, (Finset.univ.filter (fun i => bp i ∈ reach (symmClosure r) a n)).card = 1) :
    ∀ a, ∃! i, EqvGen r a (bp i) := by
  intro a
  simp only [eqvGen_iff_mem_reach r (hc a)]
  exact forall_existsUnique (fun a i => bp i ∈ reach (symmClosure r) a n) h a

/-- The classes of `r` are counted by the distinct closures, once these are closed. -/
theorem natCard_quot {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] (n : ℕ)
    (hc : ∀ a, reach (symmClosure r) a (n + 1) ⊆ reach (symmClosure r) a n) :
    Nat.card (Quot r) = (Finset.univ.image (fun a => reach (symmClosure r) a n)).card := by
  have key : ∀ a b, EqvGen r a b → reach (symmClosure r) a n = reach (symmClosure r) b n := by
    intro a b hab
    ext x
    rw [← eqvGen_iff_mem_reach r (hc a), ← eqvGen_iff_mem_reach r (hc b)]
    exact ⟨fun h => .trans _ _ _ (.symm _ _ hab) h, fun h => .trans _ _ _ hab h⟩
  let F : Quot r → (Finset.univ.image (fun a => reach (symmClosure r) a n)) :=
    Quot.lift (fun a => ⟨reach (symmClosure r) a n, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
      (fun a b h => Subtype.ext (key a b (.rel _ _ h)))
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      induction x using Quot.ind with | mk a => ?_
      induction y using Quot.ind with | mk b => ?_
      apply Quot.eqvGen_sound
      have h : reach (symmClosure r) a n = reach (symmClosure r) b n := congrArg Subtype.val hxy
      rw [eqvGen_iff_mem_reach r (hc a), h]
      exact mem_reach_self _ b n
    · rintro ⟨s, hs⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨Quot.mk r a, rfl⟩
  rw [Nat.card_eq_of_bijective F hF, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The region on the left of a dart (an arc with a direction, `true` = along it). -/
abbrev dartRegion {A B R : Type} (aL aR : A → R) (bL bR : B → R) (d : (A ⊕ B) × Bool) : R :=
  d.1.elim (fun a => cond d.2 (aL a) (aR a)) (fun b => cond d.2 (bL b) (bR b))

/-- The darts whose left region is `X`. -/
abbrev Dart {A B R : Type} (aL aR : A → R) (bL bR : B → R) (X : R) : Type :=
  {d : (A ⊕ B) × Bool // dartRegion aL aR bL bR d = X}

/-- The directed ends of a dart. -/
abbrev dartEnds {P A B : Type} (aE : A → Option (P × P)) (bE : B → Option (P × P))
    (d : (A ⊕ B) × Bool) : Option (P × P) :=
  (d.1.elim aE bE).map (fun e => cond d.2 e e.swap)

/-- The turn of the carrier's Euler count: `d` arrives at `p`, `d'` of the other family leaves
`p` in the direction the sign fixes. -/
abbrev turnRaw {P A B : Type} (aE : A → Option (P × P)) (bE : B → Option (P × P))
    (pos : P → Bool) (d d' : (A ⊕ B) × Bool) : Prop :=
  d.1.isLeft ≠ d'.1.isLeft ∧ ∃ p q q', dartEnds aE bE d = some (q, p) ∧
    dartEnds aE bE d' = some (p, q') ∧ d'.2 = (pos p == (d.1.isLeft == d.2))

/-- The turn relation on the darts of region `X`. -/
abbrev turn {P A B R : Type} (aE : A → Option (P × P)) (bE : B → Option (P × P))
    (pos : P → Bool) (aL aR : A → R) (bL bR : B → R) (X : R)
    (d d' : Dart aL aR bL bR X) : Prop :=
  turnRaw aE bE pos d.1 d'.1

/-- The carrier's Euler count from a decidable count of the boundary cycles. -/
theorem euler_intro {P A B R : Type} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] {g : ℕ}
    {aE : A → Option (P × P)} {bE : B → Option (P × P)} {pos : P → Bool}
    {aL aR : A → R} {bL bR : B → R} (n : ℕ)
    (hc : ∀ X (d : Dart aL aR bL bR X), reach (symmClosure (turn aE bE pos aL aR bL bR X)) d
      (n + 1) ⊆ reach (symmClosure (turn aE bE pos aL aR bL bR X)) d n)
    (h : (2 - 2 * (g : ℤ)) = (∑ X : R, (2 - ((Finset.univ.image (fun d =>
      reach (symmClosure (turn aE bE pos aL aR bL bR X)) d n)).card : ℤ))) -
      ((Fintype.card {a // (aE a).isSome} : ℤ) + Fintype.card {b // (bE b).isSome}) +
      Fintype.card P) :
    (2 - 2 * (g : ℤ)) = (∑ X : R, (2 - (Nat.card (Quot (turn aE bE pos aL aR bL bR X)) : ℤ))) -
      ((Nat.card {a // (aE a).isSome} : ℤ) + Nat.card {b // (bE b).isSome}) + Nat.card P := by
  have e : ∀ X, Nat.card (Quot (turn aE bE pos aL aR bL bR X)) =
      (Finset.univ.image (fun d => reach (symmClosure (turn aE bE pos aL aR bL bR X)) d n)).card :=
    fun X => natCard_quot _ n (hc X)
  simp only [e, Nat.card_eq_fintype_card]
  exact h

/-- Two points `p`, `q`. -/
inductive Pt | p | q
  deriving DecidableEq

/-- The two points form a finite type. -/
instance instFintypePt : Fintype Pt :=
  ⟨{Pt.p, Pt.q}, fun x => by cases x <;> decide⟩

/-- Two arcs of one circle: `one` runs from `p` to `q`, `two` from `q` to `p`. -/
inductive Arc2 | one | two
  deriving DecidableEq

/-- The two arcs form a finite type. -/
instance instFintypeArc2 : Fintype Arc2 :=
  ⟨{Arc2.one, Arc2.two}, fun x => by cases x <;> decide⟩

/-- The ends of the two arcs. -/
def twoArcEnds : Arc2 → Option (Pt × Pt)
  | .one => some (.p, .q)
  | .two => some (.q, .p)

/-- The regions `U`, `V` of the lens space diagram. -/
inductive LensRegion | U | V
  deriving DecidableEq

/-- The regions of the lens space diagram form a finite type. -/
instance instFintypeLensRegion : Fintype LensRegion :=
  ⟨{LensRegion.U, LensRegion.V}, fun x => by cases x <;> decide⟩

/-- The regions of the two-point diagram of S¹ × S²: the annulus `A`, the bigons `B`, `B'`. -/
inductive ABRegion | A | B | B'
  deriving DecidableEq

/-- The regions `A`, `B`, `B'` form a finite type. -/
instance instFintypeABRegion : Fintype ABRegion :=
  ⟨{ABRegion.A, ABRegion.B, ABRegion.B'}, fun x => by cases x <;> decide⟩

/-- The regions of the zero-point diagram of S¹ × S². -/
inductive TwoRegion | R1 | R2
  deriving DecidableEq

/-- The regions `R1`, `R2` form a finite type. -/
instance instFintypeTwoRegion : Fintype TwoRegion :=
  ⟨{TwoRegion.R1, TwoRegion.R2}, fun x => by cases x <;> decide⟩

/-- A sum over the two arcs is the sum of its two terms. -/
theorem sum_arc2 (f : Arc2 → ℤ) : ∑ a, f a = f .one + f .two := by
  rw [show (Finset.univ : Finset Arc2) = {Arc2.one, Arc2.two} from rfl,
    Finset.sum_pair (by decide)]

end PointedHeegaardDiagram.Examples
