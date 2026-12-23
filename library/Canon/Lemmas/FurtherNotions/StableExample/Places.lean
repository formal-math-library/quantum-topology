import Canon.Lemmas.InfinityCat.CatElements.NerveToggle
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Sum.Order

/-!
# Places after the integers

The integers followed by finitely many further places form a linearly ordered set.  A map into a
quasicategory given on the chains that miss one of the further places and on those that meet at
most two adjacent integers extends to all chains: the others pair by inserting or removing the
successor of their first integer.

## Main definitions and results

* `FurtherNotions.StableExample.Places`: the ordered set.
* `FurtherNotions.StableExample.Places.exists_extension`: the extension.
-/

universe w

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace FurtherNotions.StableExample

/-- The integers followed by `r + 1` further places. -/
def Places (r : ℕ) : Type w := ULift.{w} (ℤ ⊕ₗ Fin (r + 1))

namespace Places

variable {r : ℕ}

instance : PartialOrder (Places.{w} r) := inferInstanceAs (PartialOrder (ULift (ℤ ⊕ₗ Fin (r + 1))))

/-- The place of an integer. -/
def low (a : ℤ) : Places.{w} r := ⟨toLex (.inl a)⟩

/-- A place after the integers. -/
def high (i : Fin (r + 1)) : Places.{w} r := ⟨toLex (.inr i)⟩

theorem low_le_low {a b : ℤ} : (low a : Places.{w} r) ≤ low b ↔ a ≤ b :=
  Sum.Lex.inl_le_inl_iff

theorem high_le_high {i j : Fin (r + 1)} : (high i : Places.{w} r) ≤ high j ↔ i ≤ j :=
  Sum.Lex.inr_le_inr_iff

theorem low_le_high (a : ℤ) (i : Fin (r + 1)) : (low a : Places.{w} r) ≤ high i :=
  Sum.Lex.inl_le_inr _ _

theorem not_high_le_low (a : ℤ) (i : Fin (r + 1)) : ¬ (high i : Places.{w} r) ≤ low a :=
  Sum.Lex.not_inr_le_inl

theorem low_injective : Function.Injective (low : ℤ → Places.{w} r) := fun _ _ h =>
  Sum.inl_injective (congrArg ULift.down h)

theorem high_injective : Function.Injective (high : Fin (r + 1) → Places.{w} r) := fun _ _ h =>
  Sum.inr_injective (congrArg ULift.down h)

theorem low_ne_high (a : ℤ) (i : Fin (r + 1)) : (low a : Places.{w} r) ≠ high i := fun h =>
  not_high_le_low a i h.ge

theorem cases (x : Places.{w} r) : (∃ a, low a = x) ∨ ∃ i, high i = x := by
  rcases x with ⟨a | i⟩
  exacts [.inl ⟨a, rfl⟩, .inr ⟨i, rfl⟩]

/-- A chain misses one of the further places. -/
def Misses (s : Set (Places.{w} r)) : Prop :=
  ∃ i, high i ∉ s

theorem misses_anti ⦃s t : Set (Places.{w} r)⦄ (h : s ⊆ t) (ht : Misses t) : Misses s :=
  ht.imp fun _ hi hs => hi (h hs)

/-- A chain is given when it misses one of the further places or meets at most two adjacent
integers. -/
def IsGiven (s : Set (Places.{w} r)) : Prop :=
  Misses s ∨ ∀ a b, low a ∈ s → low b ∈ s → b ≤ a + 1

theorem isGiven_anti ⦃s t : Set (Places.{w} r)⦄ (h : s ⊆ t) (ht : IsGiven t) : IsGiven s :=
  ht.imp (misses_anti h) fun ht a b ha hb => ht a b (h ha) (h hb)

/-- The least integer in a set. -/
def least (s : Finset (Places.{w} r)) : ℤ :=
  sInf {a | low a ∈ s}

/-- The greatest integer in a set. -/
def greatest (s : Finset (Places.{w} r)) : ℤ :=
  sSup {a | low a ∈ s}

theorem finite_low (s : Finset (Places.{w} r)) : {a : ℤ | low a ∈ s}.Finite :=
  s.finite_toSet.preimage low_injective.injOn

theorem isLeast_least {s : Finset (Places.{w} r)} {a : ℤ} (ha : low a ∈ s) :
    IsLeast {a : ℤ | low a ∈ s} (least s) :=
  ⟨Int.csInf_mem ⟨a, ha⟩ (finite_low s).bddBelow, fun _ h => csInf_le (finite_low s).bddBelow h⟩

theorem isGreatest_greatest {s : Finset (Places.{w} r)} {a : ℤ} (ha : low a ∈ s) :
    IsGreatest {a : ℤ | low a ∈ s} (greatest s) :=
  ⟨Int.csSup_mem ⟨a, ha⟩ (finite_low s).bddAbove, fun _ h => le_csSup (finite_low s).bddAbove h⟩

theorem least_eq {s : Finset (Places.{w} r)} {a : ℤ} (h : IsLeast {a : ℤ | low a ∈ s} a) :
    least s = a :=
  (isLeast_least h.1).unique h

/-- A chain that is not given meets all the further places and two distant integers. -/
theorem spread {s : Finset (Places.{w} r)} (h : ¬ IsGiven (↑s : Set (Places.{w} r))) :
    (∀ i, high i ∈ s) ∧ IsLeast {a : ℤ | low a ∈ s} (least s) ∧
      IsGreatest {a : ℤ | low a ∈ s} (greatest s) ∧ least s + 1 < greatest s := by
  simp only [IsGiven, Misses, Finset.mem_coe, not_or, not_exists, not_not, not_forall, not_le] at h
  obtain ⟨h, a, b, ha, hb, hab⟩ := h
  exact ⟨h, isLeast_least ha, isGreatest_greatest ha,
    (Int.add_le_add_right ((isLeast_least ha).2 ha) 1).trans_lt
      (hab.trans_le ((isGreatest_greatest ha).2 hb))⟩

open scoped Classical in
/-- The chains that are not given pair by the successor of their first integer. -/
def toggle (r : ℕ) : NerveToggle (IsGiven.{w} (r := r)) fun _ => True where
  pivot s := low (least s + 1)
  rank s := (greatest s - least s).toNat
  comparable {s} _ _ h y hy := by
    obtain ⟨a, rfl⟩ | ⟨i, rfl⟩ := cases y
    · exact (le_total a (least s + 1)).imp low_le_low.2 low_le_low.2
    · exact .inr (low_le_high _ _)
  exists_lt {s} _ _ h := ⟨low (least s), (spread h).2.1.1, lt_of_le_not_ge
    (low_le_low.2 (by omega)) fun e => absurd (low_le_low.1 e) (by omega)⟩
  exists_gt {s} _ _ h := ⟨high 0, (spread h).1 0, lt_of_le_not_ge (low_le_high _ _)
    (not_high_le_low _ _)⟩
  insert_mem {s} _ _ h _ := by
    have h₂ := (spread h).2.1
    have e : least (insert (low (least s + 1)) s) = least s :=
      least_eq ⟨Finset.mem_insert_of_mem h₂.1, fun a ha => by
        obtain ha | ha := Finset.mem_insert.1 ha
        · rw [low_injective ha]
          omega
        · exact h₂.2 ha⟩
    exact ⟨trivial, by rw [e]⟩
  erase_mem {s} _ _ h _ := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := spread h
    have h₂' : low (least s) ∈ s.erase (low (least s + 1)) :=
      Finset.mem_erase.2 ⟨fun e => absurd (low_injective e) (by omega), h₂.1⟩
    have e : least (s.erase (low (least s + 1))) = least s :=
      least_eq ⟨h₂', fun a ha => h₂.2 (Finset.mem_of_mem_erase ha)⟩
    refine ⟨fun h => ?_, by rw [e]⟩
    obtain ⟨i, hi⟩ | h := h
    · exact hi (Finset.mem_erase.2 ⟨(low_ne_high _ i).symm, h₁ i⟩)
    · exact absurd (h _ (greatest s) (Finset.mem_coe.2 h₂')
        (Finset.mem_erase.2 ⟨fun e => absurd (low_injective e) (by omega), h₃.1⟩)) (by omega)
  rank_lt {s t} _ _ ht _ _ _ hs hps hpt hst := by
    obtain ⟨-, ht₂, ht₃, ht₄⟩ := spread ht
    obtain ⟨-, hs₂, hs₃, hs₄⟩ := spread hs
    have hmem : ∀ a, low a ∈ s → a = least t + 1 ∨ least t ≤ a ∧ a ≤ greatest t := fun a ha =>
      (Finset.mem_insert.1 (hst ha)).imp (fun e => low_injective e)
        fun h => ⟨ht₂.2 h, ht₃.2 h⟩
    have h₁ := hmem _ hs₂.1
    have h₂ := hmem _ hs₃.1
    have h₃ := hs₂.2 hpt
    have h₄ : least s ≠ least t := fun e => hps (e ▸ hpt)
    omega

/-- **A map on the given chains extends to all chains.** -/
theorem exists_extension {r : ℕ} {W : SSet.{w}} [Quasicategory W]
    (f : (chainsWith (IsGiven.{w} (r := r)) isGiven_anti : SSet.{w}) ⟶ W) :
    ∃ g : nerve (Places.{w} r) ⟶ W, (chainsWith IsGiven isGiven_anti).ι ≫ g = f := by
  obtain ⟨g, hg⟩ := (toggle r).exists_extension isGiven_anti (fun _ _ _ _ => trivial)
    (chainsWith_mono fun _ _ => trivial) f
  exact ⟨Subcomplex.lift (𝟙 _) (by rintro _ _ _; exact trivial) ≫ g, hg⟩

end Places

end FurtherNotions.StableExample
