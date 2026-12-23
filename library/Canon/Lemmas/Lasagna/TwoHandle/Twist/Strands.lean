/-
The strands of a cable with one more pair of copies of a component.
-/
import Canon.Lasagna.Cable

/-!
# The strands of a cable with a further pair

`addPair k i` has the strands of `k` and two new ones, the ends of the born arc: one directed
like the `i`-th component at the start of the arc and one against it at its end.

## Main definitions and results

* `Lasagna.Strand.old a`, `Lasagna.Strand.born k i b`: the old and the new strands.
* `Lasagna.Strand.old_or_born`: there are no others.
* `Lasagna.Strand.point_born`: the new ones are the ends of the born arc.
-/

open Function

noncomputable section

namespace Lasagna.Strand

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}

theorem le_addPair (k : (Fin m → ℕ) × (Fin m → ℕ)) (i j : Fin m) :
    k.1 j ≤ (addPair k i).1 j ∧ k.2 j ≤ (addPair k i).2 j := by
  simp [addPair]

theorem addPair_self (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    (addPair k i).1 i = k.1 i + 1 ∧ (addPair k i).2 i = k.2 i + 1 := by
  simp [addPair]

/-- A strand of `k` among those of `addPair k i`, at the same point. -/
def old (i : Fin m) (a : Strand k) : Strand (addPair k i) :=
  ⟨a.1, Sum.map (Fin.castLE (le_addPair k i a.1).1) (Fin.castLE (le_addPair k i a.1).2) a.2⟩

/-- The new strands: directed like the component for `true`, against it for `false`. -/
def born (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) : Bool → Strand (addPair k i)
  | true => ⟨i, Sum.inl ⟨k.1 i, by rw [(addPair_self k i).1]; exact Nat.lt_succ_self _⟩⟩
  | false => ⟨i, Sum.inr ⟨k.2 i, by rw [(addPair_self k i).2]; exact Nat.lt_succ_self _⟩⟩

@[simp] theorem fst_old (a : Strand k) : (old i a).1 = a.1 := rfl

@[simp] theorem point_old (a : Strand k) : (old i a).point = a.point := by
  obtain ⟨j, x | x⟩ := a <;> rfl

@[simp] theorem direction_old (a : Strand k) : (old i a).direction = a.direction := by
  obtain ⟨j, x | x⟩ := a <;> rfl

@[simp] theorem fst_born (b : Bool) : (born k i b).1 = i := by cases b <;> rfl

/-- The new strands are the ends of the born arc. -/
theorem point_born (b : Bool) : (born k i b).point = bornArc k i (if b then 0 else 1) := by
  cases b <;> simp [born, point, bornArc]

theorem direction_born (b : Bool) : (born k i b).direction = if b then 1 else -1 := by
  cases b <;> rfl

theorem old_injective : Injective (old (k := k) i) := fun a b h => by
  obtain ⟨j, x | x⟩ := a <;> obtain ⟨j', y | y⟩ := b <;>
    simp only [old, Sum.map_inl, Sum.map_inr, Sigma.mk.injEq] at h <;>
    obtain ⟨rfl, h⟩ := h <;> simp_all

theorem old_ne_born (a : Strand k) (b : Bool) : old i a ≠ born k i b := fun h => by
  obtain ⟨j, x | x⟩ := a <;> cases b <;>
    simp only [old, born, Sum.map_inl, Sum.map_inr, Sigma.mk.injEq] at h <;>
    obtain ⟨rfl, h⟩ := h <;> simp [Fin.ext_iff] at h <;> exact x.2.ne h

/-- Every strand of `addPair k i` is an old or a new one. -/
theorem old_or_born (e : Strand (addPair k i)) :
    (∃ a : Strand k, e = old i a) ∨ ∃ b, e = born k i b := by
  obtain ⟨j, x | x⟩ := e
  · by_cases hx : (x : ℕ) < k.1 j
    · exact Or.inl ⟨⟨j, Sum.inl ⟨x, hx⟩⟩, rfl⟩
    · have h := x.2
      rcases eq_or_ne j i with rfl | hj
      · refine Or.inr ⟨true, ?_⟩
        simp only [born]
        congr 2
        have h' : (x : ℕ) < k.1 j + 1 := h.trans_eq (addPair_self k j).1
        exact Fin.ext (show (x : ℕ) = k.1 j by omega)
      · simp [addPair, hj] at h
        omega
  · by_cases hx : (x : ℕ) < k.2 j
    · exact Or.inl ⟨⟨j, Sum.inr ⟨x, hx⟩⟩, rfl⟩
    · have h := x.2
      rcases eq_or_ne j i with rfl | hj
      · refine Or.inr ⟨false, ?_⟩
        simp only [born]
        congr 2
        have h' : (x : ℕ) < k.2 j + 1 := h.trans_eq (addPair_self k j).2
        exact Fin.ext (show (x : ℕ) = k.2 j by omega)
      · simp [addPair, hj] at h
        omega

end Lasagna.Strand

end
