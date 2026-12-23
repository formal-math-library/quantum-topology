/-
The first copy directed like a component, turned against it.
-/
import Canon.Lemmas.Lasagna.PairStrands
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Turning the first copy of a component

In a cable with a copy of the `i`-th component directed like it, turn the first such copy against
the component: it becomes the first copy of that direction, and the other copies keep their order.
The class falls by twice the unit vector of `i`.

## Main definitions and results

* `Lasagna.flipIndex`, `Lasagna.unflipIndex`: the numbers of copies after and before turning.
* `Lasagna.Strand.code`: a strand as a component, a side and a place.
* `Lasagna.Strand.first`, `Lasagna.Strand.turned`: the copy that turns and what it becomes.
* `Lasagna.Strand.flip`: the strands before and after turning.
* `Lasagna.Strand.flip_old`, `Lasagna.Strand.flip_born`: turning and a further pair commute.
-/

noncomputable section

namespace Lasagna

variable {m : ℕ}

/-- The numbers of copies with one copy of the `i`-th component turned against it. -/
def flipIndex (i : Fin m) (k : (Fin m → ℕ) × (Fin m → ℕ)) : (Fin m → ℕ) × (Fin m → ℕ) :=
  (k.1 - Pi.single i 1, k.2 + Pi.single i 1)

/-- The numbers of copies with one copy of the `i`-th component turned along it. -/
def unflipIndex (i : Fin m) (l : (Fin m → ℕ) × (Fin m → ℕ)) : (Fin m → ℕ) × (Fin m → ℕ) :=
  (l.1 + Pi.single i 1, l.2 - Pi.single i 1)

theorem unflipIndex_flipIndex {i : Fin m} {k : (Fin m → ℕ) × (Fin m → ℕ)} (h : 1 ≤ k.1 i) :
    unflipIndex i (flipIndex i k) = k := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    rcases eq_or_ne j i with rfl | hj <;> simp [unflipIndex, flipIndex, *]

theorem flipIndex_unflipIndex {i : Fin m} {l : (Fin m → ℕ) × (Fin m → ℕ)} (h : 1 ≤ l.2 i) :
    flipIndex i (unflipIndex i l) = l := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    rcases eq_or_ne j i with rfl | hj <;> simp [unflipIndex, flipIndex, *]

theorem flipIndex_addPair {i j : Fin m} {k : (Fin m → ℕ) × (Fin m → ℕ)} (h : 1 ≤ k.1 i) :
    flipIndex i (addPair k j) = addPair (flipIndex i k) j := by
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_) <;>
    rcases eq_or_ne a i with rfl | ha <;> simp [addPair, flipIndex, *] <;> omega

theorem le_addPair_fst {i j : Fin m} {k : (Fin m → ℕ) × (Fin m → ℕ)} (h : 1 ≤ k.1 i) :
    1 ≤ (addPair k j).1 i :=
  h.trans (Strand.le_addPair k j i).1

namespace Strand

variable {i : Fin m} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The copy that turns. -/
def first (h : 1 ≤ k.1 i) : Strand k := ⟨i, Sum.inl ⟨0, h⟩⟩

/-- The copy it becomes. -/
def turned (i : Fin m) (k : (Fin m → ℕ) × (Fin m → ℕ)) : Strand (flipIndex i k) :=
  ⟨i, Sum.inr ⟨0, by simp [flipIndex]⟩⟩

/-- A strand as a component, a side and a place in the order of that side. -/
def code (a : Strand k) : Fin m × Bool × ℕ :=
  (a.1, Sum.elim (fun x : Fin (k.1 a.1) => (true, (x : ℕ)))
    (fun x : Fin (k.2 a.1) => (false, (x : ℕ))) a.2)

theorem code_injective : Function.Injective (code (k := k)) := by
  rintro ⟨j, x | x⟩ ⟨j', y | y⟩ h <;> simp only [code, Sum.elim_inl, Sum.elim_inr,
    Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, true_and] at h
  all_goals
    obtain ⟨rfl, h⟩ := h
    exact congrArg _ (congrArg _ (Fin.ext h))

/-- The code of a strand after turning, from its code before. -/
def flipCode (i : Fin m) : Fin m × Bool × ℕ → Fin m × Bool × ℕ
  | (j, b, x) => if j = i then
      (bif b then (if x = 0 then (j, false, 0) else (j, true, x - 1)) else (j, false, x + 1))
    else (j, b, x)

/-- The code of a strand before turning, from its code after. -/
def unflipCode (i : Fin m) : Fin m × Bool × ℕ → Fin m × Bool × ℕ
  | (j, b, x) => if j = i then
      (bif b then (j, true, x + 1) else (if x = 0 then (j, true, 0) else (j, false, x - 1)))
    else (j, b, x)

theorem unflipCode_flipCode (i : Fin m) (c : Fin m × Bool × ℕ) :
    unflipCode i (flipCode i c) = c := by
  obtain ⟨j, b, x⟩ := c
  by_cases hj : j = i
  · cases b <;> rcases x with _ | x <;> simp [flipCode, unflipCode, hj]
  · simp [flipCode, unflipCode, hj]

theorem flipCode_unflipCode (i : Fin m) (c : Fin m × Bool × ℕ) :
    flipCode i (unflipCode i c) = c := by
  obtain ⟨j, b, x⟩ := c
  by_cases hj : j = i
  · cases b <;> rcases x with _ | x <;> simp [flipCode, unflipCode, hj]
  · simp [flipCode, unflipCode, hj]

/-- Codes that are of strands of `k`. -/
theorem exists_code {c : Fin m × Bool × ℕ}
    (hc : c.2.2 < bif c.2.1 then k.1 c.1 else k.2 c.1) : ∃ a : Strand k, a.code = c := by
  obtain ⟨j, _ | _, x⟩ := c
  exacts [⟨⟨j, Sum.inr ⟨x, hc⟩⟩, rfl⟩, ⟨⟨j, Sum.inl ⟨x, hc⟩⟩, rfl⟩]

theorem code_lt (a : Strand k) :
    a.code.2.2 < bif a.code.2.1 then k.1 a.code.1 else k.2 a.code.1 := by
  obtain ⟨j, x | x⟩ := a <;> exact x.2

theorem exists_code_flip (h : 1 ≤ k.1 i) (a : Strand k) :
    ∃ b : Strand (flipIndex i k), b.code = flipCode i a.code := by
  refine exists_code ?_
  have ha := a.code_lt
  revert ha
  generalize a.code = c
  obtain ⟨j, b, x⟩ := c
  by_cases hj : j = i
  · subst hj
    cases b <;> rcases x with _ | x <;> simp [flipCode, flipIndex]
    all_goals omega
  · simp [flipCode, flipIndex, hj]

theorem exists_code_unflip (h : 1 ≤ k.1 i) (b : Strand (flipIndex i k)) :
    ∃ a : Strand k, a.code = unflipCode i b.code := by
  refine exists_code ?_
  have ha := b.code_lt
  revert ha
  generalize b.code = c
  obtain ⟨j, s, x⟩ := c
  by_cases hj : j = i
  · subst hj
    cases s <;> rcases x with _ | x <;> simp [unflipCode, flipIndex] <;> omega
  · simp [unflipCode, flipIndex, hj]

/-- **The strands before and after turning.** -/
def flip (h : 1 ≤ k.1 i) : Strand k ≃ Strand (flipIndex i k) where
  toFun a := (exists_code_flip h a).choose
  invFun b := (exists_code_unflip h b).choose
  left_inv a := code_injective (by
    rw [(exists_code_unflip h _).choose_spec, (exists_code_flip h a).choose_spec,
      unflipCode_flipCode])
  right_inv b := code_injective (by
    rw [(exists_code_flip h _).choose_spec, (exists_code_unflip h b).choose_spec,
      flipCode_unflipCode])

theorem code_flip (h : 1 ≤ k.1 i) (a : Strand k) : (flip h a).code = flipCode i a.code :=
  (exists_code_flip h a).choose_spec

theorem flip_first (h : 1 ≤ k.1 i) : flip h (first h) = turned i k :=
  code_injective ((code_flip h _).trans (by simp [code, first, turned, flipCode]))

/-- A strand of a cable is known by its code, whatever the cable. -/
theorem sigma_ext {l : (Fin m → ℕ) × (Fin m → ℕ)} {a : Strand k} {b : Strand l} (hkl : k = l)
    (hc : a.code = b.code) :
    (⟨k, a⟩ : Σ l : (Fin m → ℕ) × (Fin m → ℕ), Strand l) = ⟨l, b⟩ := by
  subst hkl
  rw [code_injective hc]

/-- **Turning commutes with a further pair** on the old strands. -/
theorem flip_old (h : 1 ≤ k.1 i) (j : Fin m) (a : Strand k) :
    (⟨_, flip (le_addPair_fst (j := j) h) (old j a)⟩ :
        Σ l : (Fin m → ℕ) × (Fin m → ℕ), Strand l) = ⟨_, old j (flip h a)⟩ := by
  have hold : ∀ {l} (b : Strand (m := m) l), (old j b).code = b.code := fun b => by
    obtain ⟨_, x | x⟩ := b <;> rfl
  exact sigma_ext (flipIndex_addPair h) (by rw [code_flip, hold, hold, code_flip])

/-- **Turning commutes with a further pair** on the new strands. -/
theorem flip_born (h : 1 ≤ k.1 i) (j : Fin m) (b : Bool) :
    (⟨_, flip (le_addPair_fst (j := j) h) (born k j b)⟩ :
        Σ l : (Fin m → ℕ) × (Fin m → ℕ), Strand l) = ⟨_, born (flipIndex i k) j b⟩ := by
  refine sigma_ext (flipIndex_addPair h) ?_
  rw [code_flip]
  cases b <;> rcases eq_or_ne j i with rfl | hj
  · simp [born, code, flipCode, flipIndex]
  · simp [born, code, flipCode, flipIndex, hj]
  · have h' : k.1 j ≠ 0 := by omega
    simp [born, code, flipCode, flipIndex, h']
  · simp [born, code, flipCode, flipIndex, hj]

end Strand

end Lasagna

end
