/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Annulus
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Chords

/-!
# Names of the chords of a thin knot

At each slice of a thin knot the strands are numbered.  A chord is named by its slice and by the
numbers of its ends.

## Main results

* `KnotContact.Thin.IsSteep.eventually_exists_slicedChord`: the chords and their names.
-/

open Filter Topology Braid

noncomputable section

namespace KnotContact.Thin

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- The points of a slice, which may lie beyond a full turn, with any numbers of the strands. -/
private theorem exists_perm (hm : 0 < m) (h : IsConfLoop ρ r z) (ε : ℝ)
    (σ : ZMod (2 * m) → Equiv.Perm (Fin n)) (c : ℝ) (u : ℤ) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, point r z ε (σ u (τ i))
      ((2 * (u : ZMod (2 * m)).val + c) * (Real.pi / (2 * m))) =
        point r z ε i ((2 * u + c) * (Real.pi / (2 * m))) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h1 : (u : ℝ) = (u : ZMod (2 * m)).val + 2 * m * (u / (2 * m : ℕ) : ℤ) := by
    have h2 := Int.emod_add_mul_ediv u (2 * m : ℕ)
    rw [← ZMod.val_intCast] at h2
    exact_mod_cast h2.symm
  refine ⟨(ρ ^ (u / (2 * m : ℕ))).trans (σ u).symm, fun i => ?_⟩
  rw [Equiv.trans_apply, Equiv.apply_symm_apply, ← point_add h]
  congr 1
  rw [h1]
  field_simp
  ring

/-- The numbers of the names. -/
private theorem card_slicedChord (hm : 0 < m) :
    Nat.card (SlicedChord n m) ≤ Nat.card (ChordName n m) ∧ Finite (SlicedChord n m) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  let N := {p : Fin n × Fin n // p.1 ≠ p.2} ⊕ Fin n × Fin n
  let e : SlicedChord n m ≃ (ZMod (2 * m) ⊕ ZMod (2 * m)) × N :=
    { toFun
        | .a s p => (.inl s, .inl p)
        | .b s p => (.inr s, .inl p)
        | .c s i j => (.inl s, .inr (i, j))
        | .e s i j => (.inr s, .inr (i, j))
      invFun
        | (.inl s, .inl p) => .a s p
        | (.inr s, .inl p) => .b s p
        | (.inl s, .inr (i, j)) => .c s i j
        | (.inr s, .inr (i, j)) => .e s i j
      left_inv := by rintro (_ | _ | _ | _) <;> rfl
      right_inv := by rintro ⟨_ | _, _ | _⟩ <;> rfl }
  let e' : ChordName n m ≃ Fin (4 * m) × N :=
    { toFun
        | .short k p => (k, .inl p)
        | .long k i j => (k, .inr (i, j))
      invFun
        | (k, .inl p) => .short k p
        | (k, .inr (i, j)) => .long k i j
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro ⟨_, _ | _⟩ <;> rfl }
  refine ⟨le_of_eq ?_, .of_equiv _ e.symm⟩
  rw [Nat.card_congr e, Nat.card_congr e', Nat.card_prod, Nat.card_prod, Nat.card_sum,
    Nat.card_zmod, Nat.card_fin]
  ring

/-- **The chords of a thin knot**, named by their slices, for any numbers `narrow s`, `wide s` of
the strands at the slices. -/
theorem IsSteep.eventually_exists_slicedChord (hm : 0 < m) (C : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      (∀ i j, ρ.SameCycle i j) → ∀ (narrow wide : ZMod (2 * m) → Equiv.Perm (Fin n))
      (K : SpaceKnot), IsKnot r z ε K →
      let P (s : ZMod (2 * m)) (i : Fin n) :=
        point r z ε (narrow s i) ((2 * s.val + 1) * (Real.pi / (2 * m)))
      let Q (s : ZMod (2 * m)) (i : Fin n) :=
        point r z ε (wide s i) ((2 * s.val + 2) * (Real.pi / (2 * m)))
      ∃ e : SlicedChord n m ≃ ReebChord K, (∀ x, (e x).degree = x.degree) ∧
        (∀ s p, (e (.a s p)).start.1 = P s p.1.2 ∧ (e (.a s p)).finish.1 = P s p.1.1) ∧
        (∀ s p, (e (.b s p)).start.1 = Q s p.1.2 ∧ (e (.b s p)).finish.1 = Q s p.1.1) ∧
        (∀ s i j, (e (.c s i j)).start.1 = P s j ∧ (e (.c s i j)).finish.1 = P (opposite s) i) ∧
        ∀ s i j, (e (.e s i j)).start.1 = Q s j ∧ (e (.e s i j)).finish.1 = Q (opposite s) i := by
  filter_upwards [IsSteep.eventually_exists_chords hm C, self_mem_nhdsWithin] with ε h1 (hε : 0 < ε)
    ρ r z h hρ narrow wide K hK P Q
  obtain ⟨-, e, he⟩ := h1 h hρ K hK
  let S : SlicedChord n m → Space × Space
    | .a s p => (P s p.1.2, P s p.1.1)
    | .b s p => (Q s p.1.2, Q s p.1.1)
    | .c s i j => (P s j, P (opposite s) i)
    | .e s i j => (Q s j, Q (opposite s) i)
  have key (y : ChordName n m) :
      ∃ x : SlicedChord n m, S x = (y.start r z ε, y.finish r z ε) ∧ x.degree = y.degree := by
    have hopp (u : ℤ) : opposite (u : ZMod (2 * m)) = ((u + m : ℤ) : ZMod (2 * m)) := by
      rw [opposite]
      push_cast
      rfl
    have hpi (u : ℤ) (c : ℝ) : (2 * ((u + m : ℤ) : ℝ) + c) * (Real.pi / (2 * m)) =
        (2 * u + c) * (Real.pi / (2 * m)) + Real.pi := by
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
      push_cast
      field_simp
      ring
    have hk (k : Fin (4 * m)) : (∃ u : ℤ, ((k : ℕ) : ℝ) = 2 * u + 1 ∧ ¬ Even (k : ℕ)) ∨
        ∃ u : ℤ, ((k : ℕ) : ℝ) = 2 * u + 2 ∧ Even (k : ℕ) := by
      rcases (k : ℕ).even_or_odd' with ⟨u, hu | hu⟩ <;> rw [hu]
      · exact Or.inr ⟨u - 1, by push_cast; ring, even_two_mul u⟩
      · exact Or.inl ⟨u, by push_cast; ring, by simp⟩
    rcases y with ⟨k, ⟨⟨i, j⟩, hp⟩⟩ | ⟨k, i, j⟩ <;> rcases hk k with ⟨u, hu, hk⟩ | ⟨u, hu, hk⟩
    · obtain ⟨τ, hτ⟩ := exists_perm hm h.toIsConfLoop ε narrow 1 u
      exact ⟨.a u ⟨(τ j, τ i), τ.injective.ne hp.symm⟩, by
        simp only [S, P, hτ, ChordName.start, ChordName.finish, hu], (if_neg hk).symm⟩
    · obtain ⟨τ, hτ⟩ := exists_perm hm h.toIsConfLoop ε wide 2 u
      exact ⟨.b u ⟨(τ j, τ i), τ.injective.ne hp.symm⟩, by
        simp only [S, Q, hτ, ChordName.start, ChordName.finish, hu], (if_pos hk).symm⟩
    · obtain ⟨τ, hτ⟩ := exists_perm hm h.toIsConfLoop ε narrow 1 u
      obtain ⟨τ', hτ'⟩ := exists_perm hm h.toIsConfLoop ε narrow 1 (u + m)
      exact ⟨.c u (τ' j) (τ i), by
        simp only [S, P, hopp, hτ, hτ', hpi, ChordName.start, ChordName.finish, hu],
          (if_neg hk).symm⟩
    · obtain ⟨τ, hτ⟩ := exists_perm hm h.toIsConfLoop ε wide 2 u
      obtain ⟨τ', hτ'⟩ := exists_perm hm h.toIsConfLoop ε wide 2 (u + m)
      exact ⟨.e u (τ' j) (τ i), by
        simp only [S, Q, hopp, hτ, hτ', hpi, ChordName.start, ChordName.finish, hu],
          (if_pos hk).symm⟩
  choose g hg hg' using key
  have hinj : Function.Injective g := fun y y' hy => by
    have h2 := (hg y).symm.trans ((congrArg S hy).trans (hg y'))
    exact ChordName.eq_of_ends h.toIsConfLoop hm hε (congrArg Prod.fst h2) (congrArg Prod.snd h2)
  have := (card_slicedChord (n := n) hm).2
  let f := Equiv.ofBijective g (hinj.bijective_of_nat_card_le (card_slicedChord hm).1)
  have hS (x : SlicedChord n m) : ((e (f.symm x)).start.1, (e (f.symm x)).finish.1) = S x := by
    rw [(he _).1, (he _).2.1, ← hg]
    exact congrArg S (f.apply_symm_apply x)
  refine ⟨f.symm.trans e, fun x => ?_, fun s p => ?_, fun s p => ?_, fun s i j => ?_,
    fun s i j => ?_⟩
  · exact (he _).2.2.trans ((hg' _).symm.trans (congrArg _ (f.apply_symm_apply x)))
  · exact Prod.ext_iff.1 (hS _)
  · exact Prod.ext_iff.1 (hS _)
  · exact Prod.ext_iff.1 (hS _)
  · exact Prod.ext_iff.1 (hS _)

end KnotContact.Thin

end
