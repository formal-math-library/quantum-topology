import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.PointPotential

/-!
# The swings of a chord

The moving end of a string swings over or under the legs that its chord passes. For a function
`c` on the darts the sum of `c` over these swings is the difference of the potentials at the two
ends of the chord, and the total of `c` at the vertex once more when the chord passes the cut. A
chord that starts at the middle of an edge that comes in starts with a turn or with a swing
that does not turn back, and no other chord has either.

## Main definitions

* `LatticeConjectures.swingValue`: the value of a function on darts at a swing.
* `LatticeConjectures.entryCount`: counts turns and swings that enter along an edge.

## Main results

* `LatticeConjectures.sum_rot_pow`: a sum of successive darts round a vertex.
* `LatticeConjectures.cutPosition_add_legsPassed_div`: when a chord passes the cut.
* `LatticeConjectures.sum_swingValue_chordSteps`, `LatticeConjectures.sum_entryCount_chordSteps`.
-/

namespace LatticeConjectures

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  (Γ : CombinatorialMapB D V E F) (r : V → D) {A : Type*} [AddCommGroup A]

/-- The position of the next dart round a trivalent vertex. -/
theorem cutPosition_rot (hΓ : Γ.IsTrivalent) (hr : ∀ v, Γ.vert (r v) = v) (d : D) :
    cutPosition Γ r (Γ.rot d) = (cutPosition Γ r d + 1) % 3 := by
  obtain ⟨p₀, p₁, p₂⟩ := cutPosition_cases Γ r hΓ hr (Γ.vert d)
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq (hr (Γ.vert d)).symm with h | h | h
  · rw [h, p₁, p₀]
  · rw [h, p₂, p₁]
  · rw [h, hΓ.rot_rot_rot, p₀, p₂]

/-- The potential before the next dart, for any function on the darts: the total at the vertex is
lost when the cut is passed. -/
theorem sumBefore_rot_of_any (hΓ : Γ.IsTrivalent) (hr : ∀ v, Γ.vert (r v) = v) (c : D → A)
    (d : D) :
    sumBefore Γ r c (Γ.rot d) = sumAfter Γ r c d -
      if cutPosition Γ r d = 2 then c d + c (Γ.rot d) + c (Γ.rot (Γ.rot d)) else 0 := by
  simp only [sumAfter, sumBefore, cutPosition, Γ.vert_rot_apply]
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq (hr (Γ.vert d)) with e | e | e
  · simp [e, hΓ.rot_ne]
  · simp [e, (hΓ.rot_ne d).symm, (hΓ.rot_rot_ne d).symm]
    abel
  · simp [e, hΓ.rot_rot_rot, (hΓ.rot_rot_ne_rot d).symm, (hΓ.rot_rot_ne d).symm,
      hΓ.rot_ne]

/-- A sum over successive darts round a vertex is the difference of the potentials before them,
and the total at the vertex for each time that the cut is passed. -/
theorem sum_rot_pow (hΓ : Γ.IsTrivalent) (hr : ∀ v, Γ.vert (r v) = v) (c : D → A) (d : D) :
    ∀ n : ℕ, (cutPosition Γ r ((Γ.rot ^ n) d) = (cutPosition Γ r d + n) % 3 ∧
      ∑ j ∈ Finset.range n, c ((Γ.rot ^ j) d) =
        sumBefore Γ r c ((Γ.rot ^ n) d) - sumBefore Γ r c d +
          ((cutPosition Γ r d + n) / 3) • (c d + c (Γ.rot d) + c (Γ.rot (Γ.rot d))))
  | 0 => by
    have := cutPosition_lt Γ r d
    simp [Nat.mod_eq_of_lt this, Nat.div_eq_of_lt this]
  | n + 1 => by
    obtain ⟨hp, hs⟩ := sum_rot_pow hΓ hr c d n
    have hstep : (Γ.rot ^ (n + 1)) d = Γ.rot ((Γ.rot ^ n) d) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    refine ⟨by rw [hstep, cutPosition_rot Γ r hΓ hr, hp]; omega, ?_⟩
    rw [Finset.sum_range_succ, hs, hstep, sumBefore_rot_of_any Γ r hΓ hr, sumAfter]
    have htot : c ((Γ.rot ^ n) d) + c (Γ.rot ((Γ.rot ^ n) d)) +
        c (Γ.rot (Γ.rot ((Γ.rot ^ n) d))) = c d + c (Γ.rot d) + c (Γ.rot (Γ.rot d)) := by
      clear hp hs hstep
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hΓ.rot_rot_rot, ← ih]
        abel
    rw [htot]
    split_ifs with h
    · rw [show (cutPosition Γ r d + (n + 1)) / 3 = (cutPosition Γ r d + n) / 3 + 1 by omega,
        succ_nsmul]
      abel
    · rw [show (cutPosition Γ r d + (n + 1)) / 3 = (cutPosition Γ r d + n) / 3 by omega]
      abel

variable {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- A chord passes the cut exactly when its end comes before its start in the order from the
cut. -/
theorem cutPosition_add_legsPassed_div (hΓ : Γ.IsTrivalent) (hr : ∀ v, Γ.vert (r v) = v)
    {x y : Γ.SidePoint mid corner} (hv : Γ.vert y.1 = Γ.vert x.1) :
    (cutPosition Γ r x.1 + legsPassed x y) / 3 =
      if toLex (cutPosition Γ r y.1, toLex (y.2.1, (y.2.2.2 : ℕ))) <
        toLex (cutPosition Γ r x.1, toLex (x.2.1, (x.2.2.2 : ℕ))) then 1 else 0 := by
  have hx := cutPosition_lt Γ r x.1
  have hp := (sum_rot_pow Γ r hΓ hr (fun _ => (0 : ℤ)) x.1 (legsPassed x y)).1
  rw [hΓ.rot_pow_legsPassed hv] at hp
  by_cases hxy : x.1 = y.1
  · have hl : legsPassed x y =
        if toLex (y.2.1, (y.2.2.2 : ℕ)) < toLex (x.2.1, (x.2.2.2 : ℕ)) then 3 else 0 :=
      if_pos hxy
    have hc := congrArg (cutPosition Γ r) hxy
    rw [hl]
    simp only [← hc, Prod.Lex.lt_iff, ofLex_toLex, lt_irrefl, false_or, true_and]
    split_ifs <;> omega
  · have hl : legsPassed x y = if Γ.rot x.1 = y.1 then 1 else 2 := if_neg hxy
    have hlt : toLex (cutPosition Γ r y.1, toLex (y.2.1, (y.2.2.2 : ℕ))) <
        toLex (cutPosition Γ r x.1, toLex (x.2.1, (x.2.2.2 : ℕ))) ↔
          cutPosition Γ r y.1 < cutPosition Γ r x.1 := by
      simp only [Prod.Lex.lt_iff, ofLex_toLex]
      refine ⟨fun h => h.resolve_right fun h' => ?_, Or.inl⟩
      split_ifs at hl <;> omega
    simp only [hlt]
    split_ifs at hl <;> split_ifs <;> omega

variable {P : Type*} (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir})

/-- The value of a function on the darts at a swing, and zero at the other steps. -/
def swingValue (c : D → A) : LoopStep D → A :=
  Sum.elim (Sum.elim (fun _ => 0) fun p => c p.1) fun _ => 0

/-- One for a turn and for a swing that does not turn back on an edge that comes in, zero for
the other steps. -/
def entryCount : LoopStep D → ℕ :=
  Sum.elim
    (Sum.elim (fun _ => 0) fun p => if p.2.2 = false ∧ b.1 (Γ.edge p.1) ≠ p.1 then 1 else 0)
    (Sum.elim (fun _ => 1) fun _ => 0)

/-- The values of a function on the darts at the swings along a chord add up to the difference of
the potentials at its ends, and the total at the vertex if it passes the cut. -/
theorem sum_swingValue_chordSteps (hr : ∀ v, Γ.vert (r v) = v) (c : D → A)
    {x y : Γ.SidePoint L.mid L.corner} (hv : Γ.vert y.1 = Γ.vert x.1) :
    ((L.chordSteps b x y).map (swingValue c)).sum =
      pointPotential Γ r b.1 c y - pointPotential Γ r b.1 c x +
        if toLex (cutPosition Γ r y.1, toLex (y.2.1, (y.2.2.2 : ℕ))) <
            toLex (cutPosition Γ r x.1, toLex (x.2.1, (x.2.2.2 : ℕ))) then
          c x.1 + c (Γ.rot x.1) + c (Γ.rot (Γ.rot x.1)) else 0 := by
  have hΓ := L.trivalent
  have hs := (sum_rot_pow Γ r hΓ hr c x.1 (legsPassed x y)).2
  rw [cutPosition_add_legsPassed_div Γ r hΓ hr hv, hΓ.rot_pow_legsPassed hv, ite_smul, one_smul,
    zero_smul] at hs
  have key : ∀ q : Γ.SidePoint L.mid L.corner, pointPotential Γ r b.1 c q =
      sumBefore Γ r c q.1 + if q.2.1 = true ∨ b.1 (Γ.edge q.1) = q.1 then c q.1 else 0 := by
    intro q
    simp only [pointPotential, leftPotential_apply, sumAfter]
    cases q.2.1 <;> by_cases b.1 (Γ.edge q.1) = q.1 <;> simp [*]
  suffices h : ((L.chordSteps b x y).map (swingValue c)).sum =
      ∑ j ∈ Finset.range (legsPassed x y), c ((Γ.rot ^ j) x.1) +
        ((if y.2.1 = true ∨ b.1 (Γ.edge y.1) = y.1 then c y.1 else 0) -
          if x.2.1 = true ∨ b.1 (Γ.edge x.1) = x.1 then c x.1 else 0) by
    rw [h, hs, key, key]
    abel
  have hrot := hΓ.rot_pow_legsPassed hv
  unfold PlaquetteCurves.chordSteps
  by_cases ht : legsPassed x y = 0 ∧ x.2.1 = false ∧ y.2.1 = false
  · obtain ⟨h0, hx, hy⟩ := ht
    rw [h0, pow_zero, Equiv.Perm.one_apply] at hrot
    by_cases ho : b.1 (Γ.edge x.1) = x.1 <;> simp [h0, hx, hy, ho, ← hrot, swingValue]
  · rw [if_neg ht]
    have hk : legsPassed x y = 0 ∨ legsPassed x y = 1 ∨ legsPassed x y = 2 ∨
        legsPassed x y = 3 := by
      unfold legsPassed
      split_ifs <;> simp
    obtain ⟨dx, cx, tx, ix⟩ := x
    obtain ⟨dy, cy, ty, iy⟩ := y
    dsimp only at ht hk hrot hv ⊢
    cases cx <;> cases cy <;> rcases hk with h0 | h0 | h0 | h0 <;>
      rw [h0] at hrot ⊢ <;>
      simp only [pow_zero, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at hrot
    all_goals
      first
        | (simp [h0] at ht; done)
        | (subst hrot
           by_cases hox : b.1 (Γ.edge dx) = dx <;> simp [swingValue, hox] <;> done)
        | (by_cases hox : b.1 (Γ.edge dx) = dx <;> by_cases hoy : b.1 (Γ.edge dy) = dy <;>
            simp [List.range_succ, Finset.sum_range_succ, swingValue, hox, hoy, hrot,
              pow_succ] <;>
            abel)
        | (unfold legsPassed at h0
           split_ifs at h0 with e e' <;> simp_all [Prod.Lex.lt_iff])

/-- A chord has one turn or entering swing when it starts at the middle of an edge that comes
in, and none otherwise. -/
theorem sum_entryCount_chordSteps (x y : Γ.SidePoint L.mid L.corner) :
    ((L.chordSteps b x y).map (entryCount Γ b)).sum = 1 - pointShift Γ b.1 x := by
  unfold PlaquetteCurves.chordSteps
  have hk : legsPassed x y = 0 ∨ legsPassed x y = 1 ∨ legsPassed x y = 2 ∨
      legsPassed x y = 3 := by
    unfold legsPassed
    split_ifs <;> simp
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dy, cy, ty, iy⟩ := y
  cases cx <;> cases cy <;> by_cases hox : b.1 (Γ.edge dx) = dx <;>
    by_cases hoy : b.1 (Γ.edge dy) = dy <;> rcases hk with h0 | h0 | h0 | h0 <;>
    simp [h0, hox, hoy, List.range_succ, entryCount, pointShift]

end LatticeConjectures
