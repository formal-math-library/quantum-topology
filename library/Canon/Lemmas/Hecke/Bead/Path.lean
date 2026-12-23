import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.LinearCombination

/-!
# Paths of bead configurations on a circle

A configuration is a set of beads on the residues modulo `l`. A bead moves to the next residue
when this residue is free. A path of length `n` starts at the beads `0, …, k - 1` and is recorded
by the residues from which its `n` moves start. These configurations are the alcove diagrams with
`k` rows at level `l - k`, and the paths are their standard tableaux inside the alcove.

## Main results

* `HeckeAlgebraB.Bead.IsPath.ne_succ`, `HeckeAlgebraB.Bead.IsPath.ne_succ_succ`: neighbouring
  moves, and moves at distance two, start from different residues.
* `HeckeAlgebraB.Bead.IsPath.swap`: two neighbouring moves whose residues are not adjacent can be
  made in the other order.
* `HeckeAlgebraB.Bead.snocEquiv`: a path is a path with one move less and a last move.
-/

namespace HeckeAlgebraB

namespace Bead

variable {l : ℕ} {n : ℕ}

/-- The beads `0, …, k - 1` from which every path starts. -/
def start (l k : ℕ) : Finset (ZMod l) := (Finset.range k).image (Nat.cast : ℕ → ZMod l)

/-- The bead at `a` can move: it is present and the next residue is free. -/
def Movable (B : Finset (ZMod l)) (a : ZMod l) : Prop := a ∈ B ∧ a + 1 ∉ B

/-- The configuration after the move of the bead at `a`. -/
def move (B : Finset (ZMod l)) (a : ZMod l) : Finset (ZMod l) := insert (a + 1) (B.erase a)

/-- The configuration after the first `i` moves of a word. -/
def beads (k : ℕ) (f : Fin n → ZMod l) : ℕ → Finset (ZMod l)
  | 0 => start l k
  | i + 1 => if h : i < n then move (beads k f i) (f ⟨i, h⟩) else beads k f i

/-- A word is a path when every move can be made. -/
def IsPath (k : ℕ) (f : Fin n → ZMod l) : Prop := ∀ i : Fin n, Movable (beads k f i) (f i)

instance (B : Finset (ZMod l)) (a : ZMod l) : Decidable (Movable B a) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (k : ℕ) (f : Fin n → ZMod l) : Decidable (IsPath k f) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The paths of length `n` from the beads `0, …, k - 1`. -/
abbrev Path (l k n : ℕ) : Type := {f : Fin n → ZMod l // IsPath k f}

/-- The configuration at the end of a path. -/
def Path.finish {k : ℕ} (p : Path l k n) : Finset (ZMod l) := beads k p.1 n

/-- Membership in the configuration after a move. -/
theorem mem_move {B : Finset (ZMod l)} {a x : ZMod l} :
    x ∈ move B a ↔ x = a + 1 ∨ (x ≠ a ∧ x ∈ B) := by
  simp [move]

/-- A move keeps the number of beads. -/
theorem card_move {B : Finset (ZMod l)} {a : ZMod l} (h : Movable B a) :
    (move B a).card = B.card := by
  rw [move, Finset.card_insert_of_notMem (fun hm => h.2 (Finset.mem_of_mem_erase hm)),
    Finset.card_erase_add_one h.1]

/-- Two moves of different beads commute. -/
theorem move_comm {B : Finset (ZMod l)} {a b : ZMod l} (h₁ : b ≠ a + 1) (h₂ : a ≠ b + 1) :
    move (move B a) b = move (move B b) a := by
  ext x
  simp only [mem_move]
  constructor
  · rintro (rfl | ⟨hb, rfl | ⟨ha, hx⟩⟩)
    · exact Or.inr ⟨h₂.symm, Or.inl rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ha, Or.inr ⟨hb, hx⟩⟩
  · rintro (rfl | ⟨ha, rfl | ⟨hb, hx⟩⟩)
    · exact Or.inr ⟨h₁.symm, Or.inl rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hb, Or.inr ⟨ha, hx⟩⟩

/-- Two moves in succession start from different residues, and can be exchanged unless these are
adjacent. -/
theorem Movable.pair {B : Finset (ZMod l)} {a b : ZMod l} (ha : Movable B a)
    (hb : Movable (move B a) b) :
    a ≠ b ∧ (b ≠ a + 1 → a ≠ b + 1 → Movable B b ∧ Movable (move B b) a) := by
  obtain ⟨hb1, hb2⟩ := hb
  rw [mem_move] at hb1 hb2
  push Not at hb2
  refine ⟨fun hab => ?_, fun h₁ h₂ => ?_⟩
  · subst hab
    exact hb2.1 rfl
  rcases hb1 with h | ⟨hba, hbB⟩
  · exact absurd h h₁
  refine ⟨⟨hbB, hb2.2 h₂.symm⟩, ?_, ?_⟩
  · exact mem_move.2 (Or.inr ⟨hba.symm, ha.1⟩)
  · rw [mem_move]
    push Not
    exact ⟨fun h => hba (add_right_cancel h).symm, fun _ => ha.2⟩

/-- The first and the third of three moves start from different residues, once there are at
least three residues. -/
theorem Movable.triple [NeZero l] (hl : 3 ≤ l) {B : Finset (ZMod l)} {a b c : ZMod l}
    (hb : Movable (move B a) b) (hc : Movable (move (move B a) b) c) :
    a ≠ c := by
  rintro rfl
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hb1, hb2⟩ := hb
  rw [mem_move, mem_move] at hc1 hc2
  rw [mem_move] at hb1
  push Not at hc2
  have hne : a + 1 ≠ b := by
    intro h
    rcases hc1 with h1 | ⟨-, h1 | ⟨h1, -⟩⟩
    · rw [← h, add_assoc] at h1
      have h2 : ((2 : ℕ) : ZMod l) = 0 := by
        push_cast
        linear_combination -h1
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd two_pos h2
      omega
    · have h2 : ((1 : ℕ) : ZMod l) = 0 := by
        push_cast
        linear_combination -h1
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd one_pos h2
      omega
    · exact h1 rfl
  exact (hc2.2 hne).1 rfl

variable {k : ℕ} {f : Fin n → ZMod l}

/-- The configuration after one more move. -/
theorem beads_succ (i : Fin n) : beads k f (i + 1) = move (beads k f i) (f i) := by
  simp [beads]

/-- The configurations agree as long as the words do. -/
theorem beads_congr {m : ℕ} {g : Fin m → ZMod l} :
    ∀ {i : ℕ}, i ≤ n → i ≤ m → (∀ j (hn : j < n) (hm : j < m), j < i → f ⟨j, hn⟩ = g ⟨j, hm⟩) →
      beads k f i = beads k g i
  | 0, _, _, _ => rfl
  | i + 1, hn, hm, h => by
    refine (beads_succ (⟨i, hn⟩ : Fin n)).trans (Eq.trans ?_ (beads_succ (⟨i, hm⟩ : Fin m)).symm)
    exact congrArg₂ move
      (beads_congr (i := i) (by omega) (by omega) fun j a b c => h j a b (by omega))
      (h i hn hm (Nat.lt_succ_self i))

/-- The configurations of a path have `k` beads. -/
theorem IsPath.card_beads (h : IsPath k f) (hk : k ≤ l) : ∀ i, i ≤ n → (beads k f i).card = k
  | 0, _ => by
    rw [beads, start, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have := (ZMod.natCast_eq_natCast_iff' a b l).1 hab
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  | i + 1, hi => by
    rw [show i + 1 = ((⟨i, hi⟩ : Fin n) : ℕ) + 1 from rfl, beads_succ, card_move (h ⟨i, hi⟩)]
    exact h.card_beads hk i (by omega)

/-- Neighbouring moves of a path start from different residues. -/
theorem IsPath.ne_succ (h : IsPath k f) {i j : Fin n} (hij : j.val = i.val + 1) : f i ≠ f j := by
  have hj := h j
  rw [hij, beads_succ] at hj
  exact ((h i).pair hj).1

/-- Moves at distance two start from different residues. -/
theorem IsPath.ne_succ_succ [NeZero l] (hl : 3 ≤ l) (h : IsPath k f) {i j m : Fin n}
    (hij : j.val = i.val + 1) (hjm : m.val = j.val + 1) : f i ≠ f m := by
  have hj := h j
  have hm := h m
  rw [hjm, beads_succ, hij, beads_succ] at hm
  rw [hij, beads_succ] at hj
  exact Movable.triple hl hj hm

/-- Neighbouring moves from residues that are not adjacent can be exchanged; only the
configuration between them changes. -/
theorem IsPath.swap (h : IsPath k f) {i j : Fin n} (hij : j.val = i.val + 1)
    (h₁ : f j ≠ f i + 1) (h₂ : f i ≠ f j + 1) :
    IsPath k (f ∘ Equiv.swap i j) ∧
      ∀ p, p ≤ n → p ≠ j.val → beads k (f ∘ Equiv.swap i j) p = beads k f p := by
  set g := f ∘ Equiv.swap i j with hg
  have hgi : g i = f j := by simp [hg]
  have hgj : g j = f i := by simp [hg]
  have hgo : ∀ p : Fin n, p ≠ i → p ≠ j → g p = f p := fun p a b => by
    simp [hg, Equiv.swap_apply_of_ne_of_ne a b]
  have hlow : ∀ p, p ≤ i.val → beads k g p = beads k f p := fun p hp =>
    beads_congr (by omega) (by omega) fun q hq _ hqp =>
      hgo ⟨q, hq⟩ (Fin.ne_of_val_ne (by simp only; omega))
        (Fin.ne_of_val_ne (by simp only; omega))
  have hbj := h j
  rw [hij, beads_succ] at hbj
  obtain ⟨hne, hswap⟩ := (h i).pair hbj
  obtain ⟨hm1, hm2⟩ := hswap h₁ h₂
  have hmid : beads k g (i + 1) = move (beads k f i) (f j) := by
    rw [beads_succ, hgi, hlow i le_rfl]
  have hhigh : ∀ p, j.val + 1 ≤ p → p ≤ n → beads k g p = beads k f p := by
    intro p hp
    induction p, hp using Nat.le_induction with
    | base =>
      intro _
      rw [beads_succ, beads_succ, hgj, hij, hmid, beads_succ]
      exact (move_comm h₁ h₂).symm
    | succ p hp ih =>
      intro hpn
      rw [show p + 1 = ((⟨p, hpn⟩ : Fin n) : ℕ) + 1 from rfl, beads_succ, beads_succ,
        hgo ⟨p, hpn⟩ (Fin.ne_of_val_ne (by simp only; omega))
          (Fin.ne_of_val_ne (by simp only; omega))]
      show move (beads k g p) _ = move (beads k f p) _
      rw [ih (by omega)]
  have hall : ∀ p, p ≤ n → p ≠ j.val → beads k g p = beads k f p := fun p hp hpj => by
    rcases Nat.lt_or_ge p j.val with hlt | hge
    · exact hlow p (by omega)
    · exact hhigh p (by omega) hp
  refine ⟨fun p => ?_, hall⟩
  by_cases hpi : p = i
  · subst hpi
    rw [hgi, hlow _ le_rfl]
    exact hm1
  by_cases hpj : p = j
  · subst hpj
    rw [hgj, hij, hmid]
    exact hm2
  rw [hgo p hpi hpj, hall p p.isLt.le (fun e => hpj (Fin.ext e))]
  exact h p

/-- The configurations of a word with one more letter. -/
theorem beads_snoc (f : Fin n → ZMod l) (c : ZMod l) {i : ℕ} (hi : i ≤ n) :
    beads k (Fin.snoc f c) i = beads k f i := by
  refine beads_congr (by omega) hi fun j hn hm _ => ?_
  rw [show (⟨j, hn⟩ : Fin (n + 1)) = (⟨j, hm⟩ : Fin n).castSucc from rfl, Fin.snoc_castSucc]

/-- A word with one more letter is a path when the word is one and the letter can move. -/
theorem isPath_snoc (f : Fin n → ZMod l) (c : ZMod l) :
    IsPath k (Fin.snoc f c) ↔ IsPath k f ∧ Movable (beads k f n) c := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have hi := h i.castSucc
      rwa [Fin.snoc_castSucc, Fin.val_castSucc, beads_snoc f c i.isLt.le] at hi
    · have hi := h (Fin.last n)
      rwa [Fin.snoc_last, Fin.val_last, beads_snoc f c le_rfl] at hi
  · rintro ⟨hf, hc⟩ i
    induction i using Fin.lastCases with
    | last => rwa [Fin.snoc_last, Fin.val_last, beads_snoc f c le_rfl]
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.val_castSucc, beads_snoc f c i.isLt.le]
      exact hf i

/-- The path without its last move. -/
def Path.init (p : Path l k (n + 1)) : Path l k n :=
  ⟨Fin.init p.1, ((isPath_snoc _ _).1 (by rw [Fin.snoc_init_self]; exact p.2)).1⟩

/-- The residue from which the last move of a path starts. -/
def Path.last (p : Path l k (n + 1)) : ZMod l := p.1 (Fin.last n)

/-- The last move of a path can be made. -/
theorem Path.movable_last (p : Path l k (n + 1)) : Movable p.init.finish p.last := by
  have h := ((isPath_snoc (k := k) (Fin.init p.1) (p.1 (Fin.last n))).1
    (by rw [Fin.snoc_init_self]; exact p.2)).2
  exact h

/-- A path with one more move. -/
def Path.snoc (p : Path l k n) (c : ZMod l) (h : Movable p.finish c) : Path l k (n + 1) :=
  ⟨Fin.snoc p.1 c, (isPath_snoc _ _).2 ⟨p.2, h⟩⟩

/-- The configuration after one more move of a path. -/
theorem Path.finish_snoc (p : Path l k n) (c : ZMod l) (h : Movable p.finish c) :
    (p.snoc c h).finish = move p.finish c := by
  show beads k (Fin.snoc p.1 c) (n + 1) = _
  refine (beads_succ (Fin.last n)).trans ?_
  rw [Fin.snoc_last, Fin.val_last, beads_snoc _ _ le_rfl]
  rfl

/-- A path with one move more is a path and a last move. -/
def snocEquiv : (Σ p : Path l k n, {c : ZMod l // Movable p.finish c}) ≃ Path l k (n + 1) where
  toFun x := x.1.snoc x.2.1 x.2.2
  invFun p := ⟨p.init, p.last, p.movable_last⟩
  left_inv x := by
    obtain ⟨⟨f, hf⟩, c, hc⟩ := x
    have e : (Path.snoc ⟨f, hf⟩ c hc).init = ⟨f, hf⟩ := Subtype.ext (Fin.init_snoc (α := fun _ => ZMod l) c f)
    refine Sigma.subtype_ext e ?_
    exact Fin.snoc_last (α := fun _ => ZMod l) c f
  right_inv p := Subtype.ext (Fin.snoc_init_self p.1)

end Bead

end HeckeAlgebraB
