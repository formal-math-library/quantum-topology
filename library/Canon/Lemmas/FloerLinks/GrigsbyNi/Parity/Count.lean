/-
The number of annular generators of one degree modulo two.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Parity.Circles
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# The generators of one annular degree modulo two

A choice of a side of every arc follows both smoothings of a crossing if the two arcs that leave
it are opposite, one smoothing if they are neighbours, and none otherwise.  So modulo two the
generators of annular degree `k` are counted by the choices of flux `k` in which every strand goes
straight through the crossings, that is, by the directions of the components.  If a component has
flux zero, turning it round pairs these choices, and the count is even.

## Main results

* `FloerLinks.GrigsbyNi.natCast_card_kDegree`: the count as a count of directions.
* `FloerLinks.GrigsbyNi.even_card_kDegree`: a component of flux zero makes the count even.
-/

open Diagram KhovanovB

namespace FloerLinks.GrigsbyNi

noncomputable section

variable (A : AnnularPD)

/-- A choice of sides directs the strands straight through the crossings. -/
def GoesStraight (S : A.toPD.Side → Bool) : Prop :=
  ∀ d, S (Sum.inl (A.toPD.opp d)) = !S (Sum.inl d)

/-- A choice of sides follows the smoothing `b` at the crossing `c`. -/
def FollowsAt (S : A.toPD.Side → Bool) (c : A.toPD.Crossing) (b : Bool) : Prop :=
  ∀ i : ZMod 4,
    S (Sum.inl (if A.toPD.isOver (c, i) = b then (c, i + 1) else (c, i - 1))) = !S (Sum.inl (c, i))

instance (S : A.toPD.Side → Bool) (c : A.toPD.Crossing) (b : Bool) :
    Decidable (FollowsAt A S c b) := by
  unfold FollowsAt
  infer_instance

/-- Following a state is following its smoothing at every crossing. -/
theorem follows_iff (s : A.toPD.State) (S : A.toPD.Side → Bool) :
    Follows A s S ↔ ∀ c, FollowsAt A S c (s c) :=
  ⟨fun h c i => h (c, i), fun h d => h d.1 d.2⟩

open Classical in
/-- At one crossing the smoothings that a choice follows are odd in number exactly when the
choice goes straight through. -/
theorem natCast_card_followsAt (S : A.toPD.Side → Bool) (c : A.toPD.Crossing) :
    ((Finset.univ.filter fun b => FollowsAt A S c b).card : ZMod 2) =
      if ∀ i : ZMod 4, S (Sum.inl (c, i + 2)) = !S (Sum.inl (c, i)) then 1 else 0 := by
  have key : ∀ (f : ZMod 4 → Bool) (w : Bool),
      ((Finset.univ.filter fun b : Bool => ∀ i : ZMod 4,
        f (if (decide (i = 1 ∨ i = 3) == w) = b then i + 1 else i - 1) = !f i).card : ZMod 2) =
        if ∀ i : ZMod 4, f (i + 2) = !f i then 1 else 0 := by decide
  have h := key (fun i => S (Sum.inl (c, i))) (A.toPD.oddOver c)
  refine Eq.trans ?_ (h.trans (by congr))
  congr 2
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, FollowsAt, A.toPD.isOver_eq]
  exact forall_congr' fun i => by split_ifs <;> rfl

open Classical in
/-- The states that a choice follows are odd in number exactly when it goes straight through
every crossing. -/
theorem natCast_card_follows (S : A.toPD.Side → Bool) :
    ((Finset.univ.filter fun s => Follows A s S).card : ZMod 2) =
      if GoesStraight A S then 1 else 0 := by
  have h : (Finset.univ.filter fun s => Follows A s S) =
      Fintype.piFinset fun c => Finset.univ.filter fun b => FollowsAt A S c b := by
    ext s
    simp [follows_iff, Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset, Nat.cast_prod]
  simp only [natCast_card_followsAt]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  refine if_congr ⟨fun h d => h d.1 d.2, fun h c i => h (c, i)⟩ rfl rfl

open Classical in
/-- **The generators of one annular degree modulo two are the directions of the components with
that flux.** -/
theorem natCast_card_kDegree (k : ℤ) :
    ((Finset.univ.filter fun x : EnhancedState A.toPD => kDegree A x = k).card : ZMod 2) =
      ((Finset.univ.filter fun S : A.toPD.Side → Bool =>
        IsSideChoice A S ∧ GoesStraight A S ∧ flux A S = k).card : ZMod 2) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : EnhancedState A.toPD => x.state)
    (t := Finset.univ) fun x _ => Finset.mem_univ _]
  have h : ∀ s : A.toPD.State,
      ((Finset.univ.filter fun x : EnhancedState A.toPD => kDegree A x = k).filter
        fun x => x.state = s).card =
        (Finset.univ.filter fun S : A.toPD.Side → Bool =>
          IsSideChoice A S ∧ Follows A s S ∧ flux A S = k).card := fun s => by
    rw [← card_kDegree_state A s k, Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    exact and_comm
  rw [Finset.sum_congr rfl fun s _ => h s]
  simp only [Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : IsSideChoice A S ∧ flux A S = k
  · simp only [hS.1, hS.2, true_and, and_true]
    rw [← Nat.cast_sum, ← Finset.card_filter, natCast_card_follows]
    split_ifs <;> simp
  · rw [Finset.sum_eq_zero fun s _ => by rw [if_neg fun h => hS ⟨h.1, h.2.2⟩, Nat.cast_zero],
      if_neg fun h => hS ⟨h.1, h.2.2⟩, Nat.cast_zero]

/-- The flux of the sides in a set. -/
def fluxOn (K : A.toPD.Side → Bool) (S : A.toPD.Side → Bool) : ℤ :=
  ∑ m : Fin A.gamma.length,
    if K (A.gamma.get m) = true then (if S (A.gamma.get m) = true then 1 else -1) else 0

/-- A non-empty family of whole components on which every direction of the components agrees
with one direction `R` everywhere or nowhere, and on which `R` has flux zero, makes the number
of generators of every annular degree even. -/
theorem even_card_kDegree (K R : A.toPD.Side → Bool) (hne : ∃ a, K a = true)
    (hedge : ∀ a, K (A.toPD.otherSide a) = K a)
    (hopp : ∀ d, K (Sum.inl (A.toPD.opp d)) = K (Sum.inl d))
    (hrigid : ∀ S, IsSideChoice A S → GoesStraight A S → ∀ a b, K a = true → K b = true →
      (S a == R a) = (S b == R b))
    (hzero : fluxOn A K R = 0) (k : ℤ) :
    Even (Finset.univ.filter fun x : EnhancedState A.toPD => kDegree A x = k).card := by
  classical
  rw [← ZMod.natCast_eq_zero_iff_even, natCast_card_kDegree]
  obtain ⟨a₀, ha₀⟩ := hne
  have hflip : ∀ S, IsSideChoice A S → GoesStraight A S →
      flux A (fun a => S a ^^ K a) = flux A S := by
    intro S h1 h2
    set τ := (S a₀ == R a₀)
    have hSR : ∀ a, K a = true → S a = (R a == τ) := by
      intro a ha
      have := hrigid S h1 h2 a a₀ ha ha₀
      have key : ∀ x y t : Bool, (x == y) = t → x = (y == t) := by decide
      exact key _ _ _ this
    have hdiff : flux A S - flux A (fun a => S a ^^ K a) =
        (if τ = true then 2 else -2) * fluxOn A K R := by
      unfold flux fluxOn
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have key : ∀ r t x kk : Bool, (kk = true → x = (r == t)) →
          (if x = true then (1 : ℤ) else -1) - (if (x ^^ kk) = true then 1 else -1) =
            (if t = true then 2 else -2) *
              if kk = true then (if r = true then 1 else -1) else 0 := by decide
      exact key _ τ _ _ (hSR _)
    rw [hzero, mul_zero] at hdiff
    exact (sub_eq_zero.1 hdiff).symm
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_involution (fun S _ => fun a => S a ^^ K a) ?_ ?_ ?_ ?_
  · intro S _
    decide
  · intro S _ _ h
    have := congrFun h a₀
    rw [ha₀] at this
    cases hS : S a₀ <;> simp [hS] at this
  · intro S hS
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hS
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a => ?_, fun d => ?_, ?_⟩
    · simp only [hedge, h1 a]
      cases S a <;> cases K a <;> rfl
    · simp only [hopp, h2 d]
      cases S (Sum.inl d) <;> cases K (Sum.inl d) <;> rfl
    · rw [hflip S h1 h2, h3]
  · intro S _
    funext a
    simp

end

end FloerLinks.GrigsbyNi
