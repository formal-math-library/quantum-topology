import Canon.GarsideBaxter.CoxeterInterval
import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.Lemmas.Links3.Garside.PermThree

/-!
# Reflection lengths in the symmetric group of three letters

The reflections are the three transpositions, and both 3-cycles have reflection length two. So
the interval below a 3-cycle consists of the identity, the transpositions and the cycle.

## Main results

* `Published3.PermThree.reflectionLength_eq`: the reflection length.
* `Published3.PermThree.mem_reflectionInterval_iff`: the intervals, as sets that can be decided.
-/

namespace Published3.PermThree

open GarsideBaxter Equiv

/-- The reflections of the symmetric group of three letters are the odd permutations. -/
theorem isReflection_iff (g : Perm (Fin 3)) :
    (Perm.coxeterSystem 2).IsReflection g ↔ g.sign = -1 := by
  constructor
  · rintro ⟨h, i, rfl⟩
    have hi : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
    simp [Perm.coxeterSystem_simple, Perm.sign_swap hi]
  · intro h
    have key : ∀ g : Perm (Fin 3), g.sign = -1 →
        ∃ (h : Perm (Fin 3)) (i : Fin 2), g = h * swap i.castSucc i.succ * h⁻¹ := by decide
    obtain ⟨k, i, hk⟩ := key g h
    exact ⟨k, i, by rw [Perm.coxeterSystem_simple, hk]⟩

/-- The reflection length is the least number of transpositions in a product. -/
theorem reflectionLength_eq (g : Perm (Fin 3)) :
    reflectionLength (Perm.coxeterSystem 2) g = transpositions g := by
  have hodd (g : Perm (Fin 3)) (h : g.sign = -1) :
      reflectionLength (Perm.coxeterSystem 2) g ≤ 1 := by
    simpa using reflectionLength_prod_le (Perm.coxeterSystem 2) (l := [g])
      (by simpa using (isReflection_iff g).2 h)
  have h0 : g ≠ 1 → reflectionLength (Perm.coxeterSystem 2) g ≠ 0 := fun h h' =>
    h (eq_one_of_reflectionLength_eq_zero _ h')
  unfold transpositions
  split_ifs with h1 h2
  · rw [h1, reflectionLength_one]
  · exact le_antisymm (hodd g h2) (Nat.one_le_iff_ne_zero.2 (h0 h1))
  · have hle : reflectionLength (Perm.coxeterSystem 2) g ≤ 2 := by
      have h3 : ∀ g : Perm (Fin 3), g ≠ 1 → ¬ g.sign = -1 →
          (swap 0 1 * g).sign = -1 ∧ swap 0 1 * (swap 0 1 * g) = g := by decide
      obtain ⟨h3, h4⟩ := h3 g h1 h2
      have h5 := reflectionLength_mul_le (Perm.coxeterSystem 2) (swap 0 1) (swap 0 1 * g)
      rw [h4] at h5
      exact h5.trans (add_le_add (hodd _ (by decide)) (hodd _ h3))
    have hne : reflectionLength (Perm.coxeterSystem 2) g ≠ 1 := fun h => by
      obtain ⟨l, hl, hr, rfl⟩ := exists_minimal_reflection_word (Perm.coxeterSystem 2) g
      obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 (hl.trans h)
      exact h2 (by simpa using (isReflection_iff t).1 (hr t (by simp)))
    have := h0 h1
    omega

/-- An interval is described by numbers of transpositions. -/
theorem mem_reflectionInterval_iff (w u : Perm (Fin 3)) :
    u ∈ reflectionInterval (Perm.coxeterSystem 2) w ↔
      transpositions u + transpositions (u⁻¹ * w) = transpositions w := by
  rw [mem_reflectionInterval, reflectionLength_eq, reflectionLength_eq, reflectionLength_eq]

end Published3.PermThree
