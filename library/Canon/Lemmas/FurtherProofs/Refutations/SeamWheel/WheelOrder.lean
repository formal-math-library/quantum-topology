/-
The order of the factors of a wheel with three spokes.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.Wedge

/-!
# The order of the factors of the wheel

Three vertices with two outgoing edges each are joined in a circle and with three boundary fields.
The factors of the edges stand in the order of the vertices.  The sign of putting them in the order
of the wheel is that of the structure constants of the Lie algebra of rotations.

## Main definitions

* `FurtherProofs.SeamWheel.wheelEnd`: the ends of the edges.
* `FurtherProofs.SeamWheel.wheelOrder`: the factors in the order of the vertices.
* `FurtherProofs.SeamWheel.wheelCoefficient`: the product of the structure constants.

## Main results

* `FurtherProofs.SeamWheel.sign_mul_wheelCoefficient`: **the signs agree.**
* `FurtherProofs.SeamWheel.exists_order`: points whose heights are related as in a wheel are
  joined in a circle.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV Function

noncomputable section

namespace FurtherProofs.SeamWheel

/-- The number of pairs in the wrong order. -/
def inversions : List (Fin 7) → ℕ
  | [] => 0
  | a :: l => l.countP (· < a) + inversions l

/-- The sign of sorting factors of degree three. -/
theorem signValue_sortingSign_three (L : List (Fin 7)) :
    signValue (sortingSign (L.map fun a => ((3 : ℤ), a))) = (-1) ^ inversions L := by
  have hs : ∀ (a : Fin 7) (l : List (Fin 7)),
      (((l.map fun b => ((3 : ℤ), b)).filter fun x => x.2 < a).map Prod.fst).sum =
        3 * (l.countP (· < a) : ℤ) := fun a l => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      by_cases hb : b < a
      · simp [hb, ih]
        ring
      · simp [hb, ih]
  have h : ∀ L : List (Fin 7), sortingParity (L.map fun a => ((3 : ℤ), a)) =
      (9 * inversions L : ℕ) := fun L => by
    induction L with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, sortingParity, hs, ih, inversions]
      push_cast
      ring
  rw [sortingSign, h, signValue_negOnePow, pow_mul]
  norm_num

/-- **Putting the factors in order.** -/
theorem wedgeValue_map_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : Fin 7 → V [⋀^Fin 3]→L[ℝ] ℝ) {L : List (Fin 7)} (h : L.Perm (List.finRange 7)) {N : ℕ}
    (w : Fin N → V) : wedgeValue (L.map fun t => (⟨3, ω t⟩ : HomForm V)) w =
      (-1) ^ inversions L *
        wedgeValue ((List.finRange 7).map fun t => (⟨3, ω t⟩ : HomForm V)) w := by
  have h1 := wedgeValue_perm (fun t => (⟨3, ω t⟩ : HomForm V)) (g := id) h
    (by rw [List.map_id]; exact h.nodup_iff.2 (List.nodup_finRange 7)) w
  have e : ∀ L : List (Fin 7), keyed (fun t => (((⟨3, ω t⟩ : HomForm V).1 : ℕ) : ℤ)) id L =
      L.map fun a => ((3 : ℤ), a) := fun L => rfl
  rw [e, e, signValue_sortingSign_three, signValue_sortingSign_three,
    show inversions (List.finRange 7) = 0 by decide, pow_zero, one_mul] at h1
  rw [← h1, ← mul_assoc, ← pow_add, Even.neg_one_pow (Even.add_self _), one_mul]

/-- The sign of three letters. -/
def letterSign (i j k : Fin 3) : ℤ :=
  ((j : ℤ) - i) * (k - i) * (k - j) / 2

/-- The place of the factor of an edge in the order of the wheel, by its end. -/
def edgeKey (ρ : Equiv.Perm (Fin 3)) : Fin 3 ⊕ Fin 3 → Fin 7 :=
  Sum.elim (fun v => ![3, 4, 5] (ρ.symm v)) ![1, 2, 6]

/-- The ends of the edges of a wheel with the circle `ρ 0`, `ρ 1`, `ρ 2`: the edge `w v` of `v` is
in the circle, the other one goes to the boundary field `ℓ v`. -/
def wheelEnd (ρ ℓ : Equiv.Perm (Fin 3)) (w : Fin 3 → Fin 2) (s : Fin 3 × Fin 2) : Fin 3 ⊕ Fin 3 :=
  if s.2 = w s.1 then Sum.inl (ρ (ρ.symm s.1 - 1)) else Sum.inr (ℓ s.1)

/-- The edges in the order of their vertices. -/
def edgeList : List (Fin 3 × Fin 2) :=
  [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)]

/-- The factors of the last boundary field and of the edges, in the order of the vertices. -/
def wheelOrder (ρ ℓ : Equiv.Perm (Fin 3)) (w : Fin 3 → Fin 2) : List (Fin 7) :=
  0 :: edgeList.map fun s => edgeKey ρ (wheelEnd ρ ℓ w s)

/-- The product of the structure constants at the vertices, with the letters `β` on the circle. -/
def wheelCoefficient (ρ ℓ : Equiv.Perm (Fin 3)) (w : Fin 3 → Fin 2) (β : Fin 3 → Fin 3) : ℤ :=
  ∏ v, letterSign (β v) (Sum.elim β id (wheelEnd ρ ℓ w (v, 0)))
    (Sum.elim β id (wheelEnd ρ ℓ w (v, 1)))

theorem wheelOrder_perm : ∀ ρ ℓ w, (wheelOrder ρ ℓ w).Perm (List.finRange 7) := by
  decide +kernel

/-- **The signs agree.** -/
theorem sign_mul_wheelCoefficient : ∀ ρ ℓ w β, wheelCoefficient ρ ℓ w β = 0 ∨
    (-1) ^ inversions (wheelOrder ρ ℓ w) * wheelCoefficient ρ ℓ w β = 1 := by
  decide +kernel

/-- **The order of three points each of which is joined with another one.** -/
theorem exists_order {H X : Fin 3 → ℝ} (hH : ∀ v, 0 < H v) {f : Fin 3 → Fin 3} (hf : ∀ v, f v ≠ v)
    (h : ∀ v, (9 / 5 * H v < H (f v) ∧ H (f v) < 11 / 5 * H v ∧ 3 / 5 * H v < X (f v) - X v) ∨
      (7 * H v < H (f v) ∧ H (f v) < 9 * H v ∧ -(1 / 50) * H v < X (f v) - X v) ∨
      (173 / 10 * H (f v) < H v ∧ H v < 177 / 10 * H (f v) ∧ X v - X (f v) < 11 / 10 * H (f v))) :
    ∃ ρ : Equiv.Perm (Fin 3), (∀ i, f (ρ i) = ρ (i + 1)) ∧
      9 / 5 * H (ρ 0) < H (ρ 1) ∧ H (ρ 1) < 11 / 5 * H (ρ 0) ∧ 173 / 10 * H (ρ 0) < H (ρ 2) := by
  obtain ⟨m, hm⟩ := Finite.exists_max H
  have pm := hH m
  rcases h m with h1 | h1 | h1
  · exact absurd (hm (f m)) (by linarith only [h1.1, pm])
  · exact absurd (hm (f m)) (by linarith only [h1.1, pm])
  have hl := hf m
  generalize hl' : f m = l at h1 hl
  have pl := hH l
  have hk := hf l
  have hkm : f l ≠ m := fun e => by
    rcases h l with h2 | h2 | h2 <;> rw [e] at h2
    · linarith only [h1.1, h2.2.1, pl]
    · linarith only [h1.1, h2.2.1, pl]
    · linarith only [h1.1, h2.1, pm, pl]
  have h2 := h l
  generalize hk' : f l = k at h2 hk hkm
  have pk := hH k
  have h3 := h k
  have hfk := hf k
  have hkl : f k ≠ l := fun e => by
    rw [e] at h3
    rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
    all_goals linarith only [h2.1, h2.2.1, h3.1, h3.2.1, pk, pl]
  have hfm : f k = m := by
    revert hfk hkl
    generalize f k = j
    revert hl hk hkm
    clear * -
    revert m l k j
    decide
  rw [hfm] at h3
  obtain ⟨ρ, r0, r1, r2⟩ : ∃ ρ : Equiv.Perm (Fin 3), ρ 0 = l ∧ ρ 1 = k ∧ ρ 2 = m := by
    revert hl hk hkm
    clear * -
    revert m l k
    decide
  refine ⟨ρ, fun i => ?_, ?_⟩
  · rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl
    · rw [r0, hk']
      exact r1.symm
    · rw [r1, hfm]
      exact r2.symm
    · rw [r2, hl']
      exact r0.symm
  rw [r0, r1, r2]
  rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  · linarith only [h1.1, h2.2.1, h3.2.1, pl]
  · exact ⟨h2.1, h2.2.1, h1.1⟩
  · linarith only [h1.1, h2.2.1, h3.1, pl, pk, pm]
  · linarith only [h1.2.2, h2.1, h2.2.2, h3.2.2, pl]
  · linarith only [h1.2.1, h2.1, h3.1, pl]
  · linarith only [h1.1, h2.2.1, h3.1, pl, pk, pm]
  · linarith only [h1.1, h2.1, h3.2.1, pl, pk, pm]
  · linarith only [h1.1, h2.1, h3.2.1, pl, pk, pm]
  · linarith only [h1.1, h2.1, h3.1, pl, pk, pm]

/-- **A circle of three points determines the wheel.** -/
theorem exists_eq_wheelEnd {T : Fin 3 × Fin 2 ≃ Fin 3 ⊕ Fin 3} {ρ : Equiv.Perm (Fin 3)}
    (hρ : ∀ i, (T.symm (Sum.inl (ρ i))).1 = ρ (i + 1)) :
    ∃ (ℓ : Equiv.Perm (Fin 3)) (w : Fin 3 → Fin 2), ∀ s, T s = wheelEnd ρ ℓ w s := by
  let w : Fin 3 → Fin 2 := fun v => (T.symm (Sum.inl (ρ (ρ.symm v - 1)))).2
  have hw : ∀ v, T (v, w v) = Sum.inl (ρ (ρ.symm v - 1)) := fun v => by
    rw [← Equiv.eq_symm_apply]
    refine Prod.ext ?_ rfl
    rw [hρ, sub_add_cancel, Equiv.apply_symm_apply]
  have hne : ∀ s : Fin 3 × Fin 2, s.2 ≠ w s.1 → ∃ j, T s = Sum.inr j := fun s hs => by
    rcases hT : T s with v | j
    · refine absurd ?_ hs
      have h1 : T.symm (Sum.inl (ρ (ρ.symm v))) = s := by
        rw [Equiv.apply_symm_apply, ← hT, Equiv.symm_apply_apply]
      have h2 : s.1 = ρ (ρ.symm v + 1) := by rw [← hρ, h1]
      show s.2 = (T.symm (Sum.inl (ρ (ρ.symm s.1 - 1)))).2
      rw [h2, Equiv.symm_apply_apply, add_sub_cancel_right, h1]
    · exact ⟨j, rfl⟩
  choose ℓ hℓ using fun v => hne (v, w v + 1) (by simp)
  have hinj : Injective ℓ := fun v v' h => by
    have h1 := (hℓ v).trans ((congrArg Sum.inr h).trans (hℓ v').symm)
    exact congrArg Prod.fst (T.injective h1)
  refine ⟨Equiv.ofBijective ℓ (Finite.injective_iff_bijective.1 hinj), w, fun s => ?_⟩
  obtain ⟨v, k⟩ := s
  by_cases hk : k = w v
  · rw [wheelEnd, if_pos hk, hk, hw]
  · rw [wheelEnd, if_neg hk]
    have : k = w v + 1 := by
      revert hk
      generalize w v = k'
      revert k k'
      decide
    rw [this]
    exact hℓ v

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
