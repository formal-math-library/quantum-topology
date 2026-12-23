import Canon.Bridge.Proofs.Montesinos.Small.Reduction
import Canon.Lemmas.Links2.Proofs.Montesinos.Turning
import Canon.Published2.MontesinosInvariants

/-!
# Invariants and small types of Montesinos links

The classification of Montesinos links compares the sum of the slopes and the slopes modulo one.
The proof treats the links over a sphere with cone points of negative Euler number at once, and
the others by a list of normal forms.

## Main results

* `Published2.Links.Montesinos.haveEqualInvariants_iff`: the invariants.
* `Published2.Links.Montesinos.isSmallType_iff`: the normal forms.
-/

namespace Published2.Links.Montesinos

open _root_.Montesinos

/-- **The invariants agree.**  Two Montesinos links have the same official invariants exactly when
`Montesinos.HaveEqualInvariants` holds, which compares the slopes modulo one by their fractional
parts. -/
theorem haveEqualInvariants_iff {e e' : ℤ} {r r' : List ℚ} :
    HaveEqualInvariants e r e' r' ↔ MontesinosInvariants.HaveSameInvariants e r e' r' := by
  have h₁ (l : List ℚ) : (l.map (↑) : List (AddCircle (1 : ℚ))).map
      (fun x => (AddCircle.equivIco 1 0 x : ℚ)) = l.map Int.fract := by
    simp [AddCircle.coe_equivIco_mk_apply]
  have h₂ (l : List ℚ) : (l.map Int.fract).map (↑) = (l.map (↑) : List (AddCircle (1 : ℚ))) := by
    simp
  refine ⟨fun h => ⟨h.2.1, ?_⟩, fun h => ⟨?_, h.1, ?_⟩⟩
  · rw [← h₂ r, ← h₂ r', ← List.map_reverse]
    exact h.2.2.imp (.map · _) (.map · _)
  · obtain h | h := h.2 <;> simpa using h.perm.length_eq
  · rw [← h₁, ← h₁, ← List.map_reverse]
    exact h.2.imp (.map · _) (.map · _)

/-- The denominator of a fraction in lowest terms. -/
theorem den_natCast_div {a b : ℕ} (hb : 0 < b) (h : a.Coprime b) : ((a : ℚ) / b).den = b := by
  have := Rat.den_div_eq_of_coprime (a := a) (b := b) (by omega) h
  push_cast at this
  omega

/-- **The small types are the rows of the spherical and euclidean links.**  A list of fractions is
one of the normal forms `Montesinos.IsSmallType` exactly when it consists of at least three
fractions between `0` and `1`, in the order of their denominators and then of their size, and the
sphere whose cone points have the denominators as orders has no negative Euler number. -/
theorem isSmallType_iff {r : List ℚ} : IsSmallType r ↔ 3 ≤ r.length ∧ (∀ x ∈ r, 0 < x ∧ x < 1) ∧
    r.Pairwise (fun x y => toLex (x.den, x) ≤ toLex (y.den, y)) ∧
      0 ≤ Orbifold.eulerNumber 2 0 (r.map Rat.den) := by
  have h₁ {r : List ℚ} (h : IsSmallType r) : 3 ≤ r.length ∧ (∀ x ∈ r, 0 < x ∧ x < 1) ∧
      r.Pairwise (fun x y => toLex (x.den, x) ≤ toLex (y.den, y)) ∧
        0 ≤ Orbifold.eulerNumber 2 0 (r.map Rat.den) := by
    obtain @⟨n, b, hn, hb, hbn, hcop⟩ | ⟨rfl | rfl, rfl | rfl, h⟩ | ⟨rfl | rfl, rfl | rfl⟩ |
      ⟨rfl | rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ |
      ⟨rfl | rfl, rfl | rfl, rfl | rfl, h, h'⟩ | ⟨rfl | rfl, rfl | rfl, h⟩ | _ := h
    · have hd : ((b : ℚ) / n).den = n := den_natCast_div (by omega) hcop
      have hn' : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
      have hb' : (0 : ℚ) < b / n ∧ (b : ℚ) / n < 1 :=
        ⟨by positivity, (div_lt_one hn').2 (by exact_mod_cast hbn)⟩
      have hs : toLex ((2 : ℕ), (1 / 2 : ℚ)) ≤ toLex (n, (b : ℚ) / n) := by
        rw [Prod.Lex.toLex_le_toLex]
        obtain h | rfl := hn.lt_or_eq
        · exact .inl h
        · obtain rfl : b = 1 := by omega
          simp
      have h2 : (1 / 2 : ℚ).den = 2 := by norm_num
      refine ⟨le_rfl, ?_, ?_, ?_⟩
      · simp only [List.forall_mem_cons]
        exact ⟨by norm_num, by norm_num, hb', by simp⟩
      · simp only [List.pairwise_cons, List.forall_mem_cons, h2, hd]
        exact ⟨⟨le_rfl, hs, by simp⟩, ⟨hs, by simp⟩, by simp⟩
      · simp only [Orbifold.eulerNumber, List.map_cons, List.map_nil, h2, hd]
        norm_num
        linarith [inv_pos.2 hn']
    all_goals first | omega | norm_num [Orbifold.eulerNumber, Prod.Lex.toLex_le_toLex]
  refine ⟨h₁, fun ⟨hl, h01, hs, he⟩ => ?_⟩
  have hf {l : List ℚ} (h : ∀ x ∈ l, 0 < x ∧ x < 1) : l.map Int.fract = l :=
    (List.map_congr_left fun x hx => Int.fract_eq_self.2 ⟨(h x hx).1.le, (h x hx).2⟩).trans
      (List.map_id _)
  have hden : ∀ x ∈ r, 2 ≤ x.den := fun x hx => by
    by_contra h
    have h' := Rat.num_div_den x
    rw [show x.den = 1 by have := x.den_pos; omega, Nat.cast_one, div_one] at h'
    have := h01 x hx
    rw [← h'] at this
    norm_cast at this
    omega
  obtain ⟨-, r₀, h₀, -, -, -, h⟩ := exists_smallType 0 hl hden (by
    rw [hyperbolicExcess_eq]
    simpa using he)
  obtain ⟨-, h01', hs', -⟩ := h₁ h₀
  rw [hf h01, hf h01'] at h
  have hp : r.Perm r₀ := h.elim (·.perm) fun h => (List.reverse_perm r).symm.trans h.perm
  rwa [hp.eq_of_pairwise (fun x y _ _ h h' => ?_) hs hs']
  exact (Prod.ext_iff.1 (toLex.injective (le_antisymm h h'))).2

end Published2.Links.Montesinos
