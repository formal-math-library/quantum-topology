/-
The splits of a domain with a reflex corner.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.Exchange

/-!
# Reflex corners

At a reflex corner of a domain of index two at the first generator, the first part of a split
holds one of the two outer quadrants.  It is then developed from that quadrant, the second part
from the point where the cut between them ends, and this determines the split.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.IsReflex.cases`: the two kinds of splits.
* `FloerTheory.BorderedUniqueness.CodeSquare.IsReflex.exists_tiles`: the two developments.
* `FloerTheory.BorderedUniqueness.CodeSquare.IsReflex.unique`: one split of each kind at most.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Finset Function HeegaardFloer FloerAnalysis FloerAnalysis.CodeDarts

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {x y z : Finset (Fin m)} {D A B : Fin m × ZMod 4 → ℤ}
  {h : Fin m × ZMod 4}

variable (hc : IsDartCode edge circ) in
/-- An end on a lower circle with one quadrant outside a domain, before it. -/
structure IsReflex (D : Fin m × ZMod 4 → ℤ) (h : Fin m × ZMod 4) : Prop where
  /-- The end is on a lower circle. -/
  colour_eq : endColour h = false
  /-- Its quadrant is inside. -/
  apply_self : D h = 1
  /-- The quadrant after it is inside. -/
  apply_rot : D ((codeMap hc).rot h) = 1
  /-- The opposite quadrant is inside. -/
  apply_rot_rot : D ((codeMap hc).rot ((codeMap hc).rot h)) = 1
  /-- The quadrant before it is outside. -/
  apply_rot_rot_rot : D ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).rot h))) = 0

/-- The alternating sum read from an end on a lower circle. -/
theorem alternation_eq (hc : IsDartCode edge circ) (f : Fin m × ZMod 4 → ℤ) {k : Fin m × ZMod 4}
    (hk : endColour k = false) :
    alternation f k.1 = f ((codeMap hc).rot k) +
      f ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).rot k))) - f k -
        f ((codeMap hc).rot ((codeMap hc).rot k)) := by
  obtain ⟨p, j⟩ := k
  simp only [endColour, decide_eq_false_iff_not] at hk
  have key : ∀ j : ZMod 4, ¬(j = 1 ∨ j = 3) → j = 0 ∨ j = 2 := by decide
  rw [codeMap_rot_rot_rot, codeMap_rot_rot, codeMap_rot]
  rcases key j hk with rfl | rfl
  · rfl
  · simp only [alternation, show (2 : ZMod 4) + 1 = 3 from by decide,
      show (2 : ZMod 4) + 2 = 0 from by decide, show (2 : ZMod 4) + 3 = 1 from by decide]
    ring

variable (hN : IsNiceClosedCode edge circ P) (hx : IsGenerator circ x) (hz : IsGenerator circ z)

include hN in
/-- The values of a domain of index one are zero and one. -/
theorem IsSmallDomain.le_one (hA : IsSmallDomain hN.dart P x y A) (hx : IsGenerator circ x)
    (hy : IsGenerator circ y) (d : Fin m × ZMod 4) : A d ≤ 1 := by
  obtain ⟨S, rfl, -⟩ := exists_polygon hN.dart hN.nice hx hy hN.jump hA.domain hA.nonneg hA.index_eq
  unfold ind
  split_ifs <;> norm_num

include hN in
/-- A domain of index one vanishes around the common points. -/
theorem IsSmallDomain.eq_zero_of_both (hA : IsSmallDomain hN.dart P x y A)
    (hx : IsGenerator circ x) (hy : IsGenerator circ y) {d : Fin m × ZMod 4} (h₁ : d.1 ∈ x)
    (h₂ : d.1 ∈ y) : A d = 0 :=
  (isNiceDomain hN.dart hN.nice hx hy hN.jump hA.domain hA.nonneg).apply_eq_zero_of_both
    hA.index_eq h₁ h₂

/-- A corner of a domain of index one has one non-zero quadrant. -/
theorem IsSmallDomain.tip (hA : IsSmallDomain hN.dart P x y A) (hx : IsGenerator circ x)
    (hy : IsGenerator circ y) {k : Fin m × ZMod 4} (hk : ¬ (k.1 ∈ x ↔ k.1 ∈ y)) (hne : A k ≠ 0) :
    (codeMap hN.dart).IsTip A k := by
  obtain ⟨L, n, μ, T⟩ := exists_tile hN hx hy hA hk hne
  simpa [DartMap.IsTip, T.width_pos, T.height_pos] using T.values 0 0 (Nat.zero_le L) (Nat.zero_le n)

include hx hz in
/-- **A split at a reflex corner** puts one outer quadrant into the first part. -/
theorem IsReflex.cases (hR : IsReflex hN.dart D h) (hS : IsSplit hN.dart P x z D y A B) :
    h.1 ∈ x ∧ h.1 ∉ y ∧ h.1 ∉ z ∧
      ((codeMap hN.dart).IsTip A h ∨
        (codeMap hN.dart).IsTip A ((codeMap hN.dart).rot ((codeMap hN.dart).rot h))) := by
  have hD := congrFun hS.add_eq
  simp only [Pi.add_apply] at hD
  have eD := (isDomain_add hS.first.domain hS.second.domain).2.2 h.1
  have eA := hS.first.domain.2.2 h.1
  have e₁ : alternation (A + B) h.1 = -1 := by
    rw [alternation_eq hN.dart _ hR.colour_eq, hS.add_eq, hR.apply_self, hR.apply_rot,
      hR.apply_rot_rot, hR.apply_rot_rot_rot]
    norm_num
  have e₂ := alternation_eq hN.dart A hR.colour_eq
  simp only [alternation] at e₁ e₂
  rw [e₁] at eD
  have hx' : h.1 ∈ x := by by_contra q; simp [q] at eD; split_ifs at eD
  have hz' : h.1 ∉ z := fun q => by simp [q, hx'] at eD
  have hy' : h.1 ∉ y := by
    intro hy
    have a := hS.first.eq_zero_of_both hN hx hS.generator hx' hy
    have a' := hS.first.eq_zero_of_both hN hx hS.generator (d := (codeMap hN.dart).rot h) hx' hy
    have hb : B h ≠ 0 := by have := hD h; rw [a, hR.apply_self] at this; omega
    have t := (hS.second.tip hN hS.generator hz (by simp [hy, hz']) hb).2.1
    have := hD ((codeMap hN.dart).rot h)
    rw [a', t, hR.apply_rot] at this
    omega
  rw [e₂] at eA
  simp only [hx', hy', if_true, if_false] at eA
  have hcor : ¬ (h.1 ∈ x ↔ h.1 ∈ y) := by simp [hx', hy']
  refine ⟨hx', hy', hz', ?_⟩
  by_cases h0 : A h = 0
  · refine Or.inr (hS.first.tip hN hx hS.generator hcor fun h2 => ?_)
    have := hS.first.nonneg ((codeMap hN.dart).rot h)
    have := hS.first.nonneg ((codeMap hN.dart).rot ((codeMap hN.dart).rot ((codeMap hN.dart).rot h)))
    omega
  · exact Or.inl (hS.first.tip hN hx hS.generator hcor h0)

/-- The development beyond the end of the left column of another is the old column turned. -/
theorem pos_seam {H : Type*} (M : DartMap H) (a : H) (n : ℕ) :
    ∀ t ≤ n, M.pos (M.rot (M.rot (M.pos a 0 n))) 0 t = M.rot (M.rot (M.pos a 0 (n - t))) := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨r, hr⟩ : ∃ r, n - t = r + 1 := ⟨n - t - 1, by omega⟩
    rw [DartMap.pos_succ_right, ih (by omega), hr, DartMap.pos_succ_right, north_rot_rot,
      show n - (t + 1) = r by omega]

include hx hz in
/-- **The developments of a split**: the first part from the reflex end, the second from the end
of the cut, which is reached before the second part ends. -/
theorem IsReflex.exists_tiles (hR : IsReflex hN.dart D h) (hS : IsSplit hN.dart P x z D y A B)
    (hA : A h = 1) : ∃ L n μ L' n' μ', Tile hN.dart A h L n μ ∧
      Tile hN.dart B ((codeMap hN.dart).rot ((codeMap hN.dart).rot
        ((codeMap hN.dart).pos h 0 n))) L' n' μ' ∧ n < n' ∧
      (∀ b < n, D ((codeMap hN.dart).pos h 0 b) = 1) ∧ D ((codeMap hN.dart).pos h 0 n) = 0 := by
  obtain ⟨hx', hy', hz', -⟩ := hR.cases hN hx hz hS
  obtain ⟨L, n, μ, T⟩ := exists_tile hN hx hS.generator hS.first (k := h) (by simp [hx', hy'])
    (by rw [hA]; norm_num)
  have hL := T.width_pos
  have hn := T.height_pos
  have hD := congrFun hS.add_eq
  simp only [Pi.add_apply] at hD
  obtain ⟨v0, v1, v2, v3⟩ := T.values 0 0 (Nat.zero_le L) (Nat.zero_le n)
  simp only [DartMap.pos_zero, lt_self_iff_false, false_and, and_false, hL, hn, and_self, if_true,
    if_false] at v0 v1 v2 v3
  have hcol : ∀ i s, endColour ((codeMap hN.dart).pos h i s) = false :=
    fun i s => (((codeMap hN.dart).colour_pos h i s)).trans hR.colour_eq
  have hcorner := T.corners hR.colour_eq hS.first.domain (vert hN.dart h 0 n)
  obtain ⟨hcy, hcx⟩ := hcorner.2.2 (Or.inr rfl)
  have column : ∀ b, b < n →
      B ((codeMap hN.dart).rot ((codeMap hN.dart).pos h 0 b)) = 1 ∧ B ((codeMap hN.dart).pos h 0 b) = 0 ∧ vert hN.dart h 0 b ∉ z := by
    intro b hb
    induction b with
    | zero =>
      have := hD h
      have := hD ((codeMap hN.dart).rot h)
      rw [hR.apply_self] at *
      rw [hR.apply_rot] at *
      exact ⟨by rw [DartMap.pos_zero]; omega, by rw [DartMap.pos_zero]; omega, hz'⟩
    | succ b ih =>
      obtain ⟨i1, i0, -⟩ := ih (by omega)
      have face : (codeMap hN.dart).IsFaceConstant B := fun d => by rw [codeMap_next, hS.second.domain.1]
      have b2 : B ((codeMap hN.dart).rot ((codeMap hN.dart).rot ((codeMap hN.dart).pos h 0 (b + 1)))) = 1 := by
        rw [DartMap.pos_succ_right, DartMap.apply_rot_rot_north face, i1]
      have b3 : B ((codeMap hN.dart).rot ((codeMap hN.dart).rot ((codeMap hN.dart).rot ((codeMap hN.dart).pos h 0 (b + 1))))) = 0 := by
        rw [DartMap.pos_succ_right, DartMap.apply_rot_rot_rot_north face, i0]
      have hny : vert hN.dart h 0 (b + 1) ∉ y := fun q => by
        have e := eq_of_circ_eq hS.generator (s := true) hcy q
          (by rw [circ_column hN.dart hR.colour_eq 0 (b + 1), circ_column hN.dart hR.colour_eq 0 n])
        rcases T.vert_eq 0 0 (b + 1) n (Nat.zero_le L) (Nat.zero_le L) hb.le le_rfl e with w | w <;>
          omega
      have eB := hS.second.domain.2.2 (vert hN.dart h 0 (b + 1))
      have e := alternation_eq hN.dart B (hcol 0 (b + 1))
      simp only [alternation] at e
      rw [vert, e, b2, b3] at eB
      have n0 := hS.second.nonneg ((codeMap hN.dart).pos h 0 (b + 1))
      have l1 := hS.second.le_one hN hS.generator hz ((codeMap hN.dart).rot ((codeMap hN.dart).pos h 0 (b + 1)))
      have hnz : vert hN.dart h 0 (b + 1) ∉ z := fun q => by
        have t := hS.second.tip hN hS.generator hz (k := (codeMap hN.dart).rot ((codeMap hN.dart).rot ((codeMap hN.dart).pos h 0 (b + 1))))
          (fun w => hny (w.2 q)) (by rw [b2]; norm_num)
        have t3 := t.2.2.2
        rw [(codeMap hN.dart).rot_four] at t3
        simp only [vert] at q hny
        simp only [q, hny, if_true, if_false, t3] at eB
        omega
      simp only [vert] at hnz hny
      simp only [hnz, hny, if_false] at eB
      exact ⟨by omega, by omega, hnz⟩
  obtain ⟨r, hr⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have bg : B ((codeMap hN.dart).rot ((codeMap hN.dart).rot ((codeMap hN.dart).pos h 0 n))) = 1 := by
    rw [hr, DartMap.pos_succ_right, DartMap.apply_rot_rot_north
      (M := codeMap hN.dart) (D := B) (fun d => by rw [codeMap_next, hS.second.domain.1]),
      (column r (by omega)).1]
  have hcz : vert hN.dart h 0 n ∉ z := fun q => by
    have := hS.second.eq_zero_of_both hN hS.generator hz
      (d := (codeMap hN.dart).rot ((codeMap hN.dart).rot ((codeMap hN.dart).pos h 0 n))) hcy q
    omega
  obtain ⟨L', n', μ', T'⟩ := exists_tile hN hS.generator hz hS.second
    (k := (codeMap hN.dart).rot ((codeMap hN.dart).rot ((codeMap hN.dart).pos h 0 n))) (fun w => hcz (w.1 hcy)) (by rw [bg]; norm_num)
  refine ⟨L, n, μ, L', n', μ', T, T', ?_, fun b hb => ?_, ?_⟩
  · by_contra! hle
    have hk : endColour ((codeMap hN.dart).rot ((codeMap hN.dart).rot ((codeMap hN.dart).pos h 0 n))) = false := by
      show (codeMap hN.dart).colour _ = false
      simp only [DartMap.colour_rot, Bool.not_not]
      exact hcol 0 n
    obtain ⟨q, -⟩ := (T'.corners hk hS.second.domain _).2.2 (Or.inr rfl)
    rw [vert, pos_seam (codeMap hN.dart) h n n' hle] at q
    exact (column (n - n') (by have := T'.height_pos; omega)).2.2 q
  · rw [← hD, (T.values 0 b (Nat.zero_le L) hb.le).1, (column b hb).2.1, if_pos ⟨hL, hb⟩]
    norm_num
  · obtain ⟨-, -, w, -⟩ := T'.values 0 0 (Nat.zero_le L') (Nat.zero_le n')
    simp only [DartMap.pos_zero, (codeMap hN.dart).rot_four, lt_self_iff_false, and_false, if_false] at w
    rw [← hD, w, (T.values 0 n (Nat.zero_le L) le_rfl).1]
    simp

include hx hz in
/-- **At most one split has a given outer quadrant in its first part.** -/
theorem IsReflex.unique (hR : IsReflex hN.dart D h) (hS : IsSplit hN.dart P x z D y A B)
    {y' : Finset (Fin m)} {A' B' : Fin m × ZMod 4 → ℤ}
    (hS' : IsSplit hN.dart P x z D y' A' B') (hA : A h = 1) (hA' : A' h = 1) :
    y' = y ∧ A' = A ∧ B' = B := by
  obtain ⟨L, n, μ, -, -, -, T, -, -, hn, hn0⟩ := hR.exists_tiles hN hx hz hS hA
  obtain ⟨L₁, n₁, μ₁, -, -, -, T₁, -, -, hn', hn0'⟩ := hR.exists_tiles hN hx hz hS' hA'
  obtain rfl : n₁ = n := by
    rcases lt_trichotomy n₁ n with q | q | q
    · rw [hn n₁ q] at hn0'; norm_num at hn0'
    · exact q
    · rw [hn' n q] at hn0; norm_num at hn0
  have mem : ∀ {w : Finset (Fin m)} {C : Fin m × ZMod 4 → ℤ} {K ν : ℕ},
      Tile hN.dart C h K n₁ ν → HeegaardFloer.IsDomain edge P C x w →
      vert hN.dart h K n₁ ∈ x ∧ circ (vert hN.dart h K n₁, false) =
        circ (vert hN.dart h 0 n₁, false) := fun U hU =>
    ⟨((U.corners hR.colour_eq hU _).1.2 (Or.inr rfl)).1,
      circ_row hN.dart hR.colour_eq U.commutes le_rfl le_rfl⟩
  obtain ⟨a, a'⟩ := mem T hS.first.domain
  obtain ⟨b, b'⟩ := mem T₁ hS'.first.domain
  have e := eq_of_circ_eq hx a b (b'.trans a'.symm)
  have hL : L₁ = L := by
    have hp := T.height_pos
    rcases le_total L L₁ with q | q
    · rcases T₁.vert_eq L₁ L n₁ n₁ le_rfl q le_rfl le_rfl e with w | w <;> omega
    · rcases T.vert_eq L₁ L n₁ n₁ q le_rfl le_rfl le_rfl e with w | w <;> omega
  subst hL
  obtain rfl := T₁.ext T
  refine ⟨Finset.ext fun p => ?_, rfl, ?_⟩
  · have e₁ := hS.first.domain.2.2 p
    have e₂ := hS'.first.domain.2.2 p
    rw [e₁] at e₂
    have q : (if p ∈ y then (1 : ℤ) else 0) = if p ∈ y' then 1 else 0 := by linarith
    by_cases p₁ : p ∈ y <;> by_cases p₂ : p ∈ y' <;> simp [p₁, p₂] at q ⊢
  · exact add_left_cancel (hS'.add_eq.trans hS.add_eq.symm)

end FloerTheory.BorderedUniqueness.CodeSquare
