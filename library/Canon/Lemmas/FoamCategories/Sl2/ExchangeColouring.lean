/-
An exchange of a raising and a lowering rung at different places keeps the colourings.
-/
import Canon.Lemmas.FoamCategories.Sl2.RungColouring

/-!
# Colourings along an exchange

At the common region of a raising rung at `i` and a lowering rung at `j ≠ i` no pigment can make
both moves at a shared upright.  So the region between the rungs in the other order is the sum
modulo two of the three regions, and it is the only one.

## Main results

* `FoamCat.Sl2.Colouring.exchangeEquiv`: the bijection of colourings.
* `FoamCat.Sl2.Colouring.subsingleton_exchange`: there is at most one.
-/

namespace FoamCat.Sl2.Colouring

variable {m : ℕ} {i j : Fin (m - 1)} {L M R : Colouring m} {r s : ℕ}

/-- The sum modulo two of three colourings. -/
def xor₃ (L R M : Colouring m) : Colouring m :=
  fun a u => xor (xor (L a u) (R a u)) (M a u)

/-- Adding twice gives back. -/
theorem xor₃_xor₃ : xor₃ L R (xor₃ L R M) = M := by
  funext a u
  unfold xor₃
  cases L a u <;> cases R a u <;> cases M a u <;> rfl

/-- Away from a rung the sum is the third colouring. -/
theorem AgreeAway.xor₃_right (h : AgreeAway i L M) : AgreeAway i (xor₃ L R M) R :=
  fun a u h₁ h₂ => by
    show xor (xor (L a u) (R a u)) (M a u) = R a u
    rw [h a u h₁ h₂]
    cases M a u <;> cases R a u <;> rfl

/-- Away from a rung the sum is the third colouring. -/
theorem AgreeAway.xor₃_left (h : AgreeAway i M R) : AgreeAway i L (xor₃ L R M) :=
  fun a u h₁ h₂ => by
    show L a u = xor (xor (L a u) (R a u)) (M a u)
    rw [← h a u h₁ h₂]
    cases L a u <;> cases M a u <;> rfl

/-- Where two colourings agree, the sum is the third. -/
theorem xor₃_of_eq {a : Bool} {u : Fin m} (h : R a u = M a u) : xor₃ L R M a u = L a u := by
  show xor (xor (L a u) (R a u)) (M a u) = L a u
  rw [h]
  cases L a u <;> cases M a u <;> rfl

/-- Where the outer and the middle colouring agree, the sum is the other outer one. -/
theorem xor₃_of_eq' {a : Bool} {u : Fin m} (h : L a u = M a u) : xor₃ L R M a u = R a u := by
  show xor (xor (L a u) (R a u)) (M a u) = R a u
  rw [h]
  cases R a u <;> cases M a u <;> rfl

/-- A pigment that has moved up at `i` in one pair of regions has not moved at the uprights of
`i` by a rung at `j`, when both rungs raise from, or both to, the common region. -/
theorem eq_of_moved (hij : i ≠ j) {a : Bool} {U : Colouring m} (haway : AgreeAway j U M)
    (h : (LocalMoved a (localPart i L) (localPart i M) ∧
        ∀ b, LocalMoved b (localPart j U) (localPart j M) ∨
          LocalStays b (localPart j U) (localPart j M)) ∨
      (LocalMoved a (localPart i M) (localPart i L) ∧
        ∀ b, LocalMoved b (localPart j M) (localPart j U) ∨
          LocalStays b (localPart j M) (localPart j U))) (c : Bool) :
    localPart i U a c = localPart i M a c := by
  by_cases hl : (if c = true then hi i else lo i) = lo j
  · rcases h with ⟨hT, hS⟩ | ⟨hT, hS⟩
    all_goals
      cases c with
      | false => exact absurd (lo_inj.1 (by simpa using hl)) hij
      | true =>
        have hl' : hi i = lo j := by simpa using hl
        rcases hS a with hS | hS <;>
          simp only [LocalMoved, LocalStays, localPart, Bool.false_eq_true, if_false,
            if_true] at hT hS ⊢ <;> simp_all
  · by_cases hh : (if c = true then hi i else lo i) = hi j
    · rcases h with ⟨hT, hS⟩ | ⟨hT, hS⟩
      all_goals
        cases c with
        | true => exact absurd (hi_inj.1 (by simpa using hh)) hij
        | false =>
          have hh' : lo i = hi j := by simpa using hh
          rcases hS a with hS | hS <;>
            simp only [LocalMoved, LocalStays, localPart, Bool.false_eq_true, if_false,
              if_true] at hT hS ⊢ <;> simp_all
    · exact haway a _ hl hh

/-- The rung at `i` in the other order, when both raise from the common region. -/
theorem raise_xor₃ (hij : i ≠ j) (hi : rungStep (i, true, r) L M)
    (hj : rungStep (j, true, s) R M) : rungStep (i, true, r) (xor₃ L R M) R := by
  obtain ⟨hLM, hT, hcard⟩ := hi
  obtain ⟨hRM, hS, -⟩ := hj
  refine ⟨hLM.xor₃_right, ?_⟩
  have key : ∀ a, (LocalMoved a (localPart i (xor₃ L R M)) (localPart i R) ↔
      LocalMoved a (localPart i L) (localPart i M)) ∧
      (LocalMoved a (localPart i (xor₃ L R M)) (localPart i R) ∨
        LocalStays a (localPart i (xor₃ L R M)) (localPart i R)) := by
    intro a
    rcases hT a with h | h
    · have e := eq_of_moved hij hRM (Or.inl ⟨h, hS⟩)
      have e₁ : ∀ c, localPart i (xor₃ L R M) a c = localPart i L a c := fun c =>
        xor₃_of_eq (e c)
      simp [LocalMoved, e, e₁, h.1, h.2.1, h.2.2.1, h.2.2.2]
    · have e₁ : ∀ c, localPart i (xor₃ L R M) a c = localPart i R a c := fun c =>
        xor₃_of_eq' (by cases c <;> [exact h.1; exact h.2])
      refine ⟨⟨fun hm => ?_, fun hm => ?_⟩, Or.inr ⟨e₁ false, e₁ true⟩⟩
      · have := hm.1
        simp [e₁, hm.2.2.1] at this
      · have := hm.1
        simp [h.1, hm.2.2.1] at this
  exact ⟨fun a => (key a).2, by simp only [(key _).1]; exact hcard⟩

/-- The rung at `i` in the first order, when both raise to the common region. -/
theorem lower_xor₃ (hij : i ≠ j) (hi : rungStep (i, true, r) M R)
    (hj : rungStep (j, true, s) M L) : rungStep (i, true, r) L (xor₃ L R M) := by
  obtain ⟨hMR, hT, hcard⟩ := hi
  obtain ⟨hML, hS, -⟩ := hj
  refine ⟨hMR.xor₃_left, ?_⟩
  have key : ∀ a, (LocalMoved a (localPart i L) (localPart i (xor₃ L R M)) ↔
      LocalMoved a (localPart i M) (localPart i R)) ∧
      (LocalMoved a (localPart i L) (localPart i (xor₃ L R M)) ∨
        LocalStays a (localPart i L) (localPart i (xor₃ L R M))) := by
    intro a
    rcases hT a with h | h
    · have e := eq_of_moved hij hML.symm (Or.inr ⟨h, hS⟩)
      have e₁ : ∀ c, localPart i (xor₃ L R M) a c = localPart i R a c := fun c =>
        xor₃_of_eq' (e c)
      simp [LocalMoved, e, e₁, h.1, h.2.1, h.2.2.1, h.2.2.2]
    · have e₁ : ∀ c, localPart i (xor₃ L R M) a c = localPart i L a c := fun c =>
        xor₃_of_eq (by cases c <;> [exact h.1.symm; exact h.2.symm])
      refine ⟨⟨fun hm => ?_, fun hm => ?_⟩, Or.inr ⟨(e₁ false).symm, (e₁ true).symm⟩⟩
      · have := hm.1
        rw [← e₁, hm.2.2.1] at this
        simp at this
      · have := hm.1
        simp [h.1, hm.2.2.1] at this
  exact ⟨fun a => (key a).2, by simp only [(key _).1]; exact hcard⟩

/-- A lowering rung is a raising one read backwards. -/
theorem rungStep_false_iff : rungStep (i, false, r) L R ↔ rungStep (i, true, r) R L :=
  and_congr ⟨AgreeAway.symm, AgreeAway.symm⟩ Iff.rfl

/-- The sum does not depend on the order of the outer colourings. -/
theorem xor₃_comm : xor₃ L R M = xor₃ R L M := by
  funext a u
  unfold xor₃
  cases L a u <;> cases R a u <;> rfl

/-- The middle colourings of a raising rung and a lowering one at different places, in the two
orders. -/
def exchangeMiddleEquiv (hij : i ≠ j) :
    {M // rungStep (i, true, r) L M ∧ rungStep (j, false, s) M R} ≃
      {M // rungStep (j, false, s) L M ∧ rungStep (i, true, r) M R} where
  toFun M := ⟨xor₃ L R M.1,
    rungStep_false_iff.2 (xor₃_comm ▸ raise_xor₃ hij.symm (rungStep_false_iff.1 M.2.2) M.2.1),
    raise_xor₃ hij M.2.1 (rungStep_false_iff.1 M.2.2)⟩
  invFun M := ⟨xor₃ L R M.1, lower_xor₃ hij M.2.2 (rungStep_false_iff.1 M.2.1),
    rungStep_false_iff.2 (xor₃_comm ▸ lower_xor₃ hij.symm (rungStep_false_iff.1 M.2.1) M.2.2)⟩
  left_inv _ := Subtype.ext xor₃_xor₃
  right_inv _ := Subtype.ext xor₃_xor₃

/-- **An exchange keeps the colourings.** -/
noncomputable def exchangeEquiv (hij : i ≠ j) :
    Between rungStep [(i, true, r), (j, false, s)] L R ≃
      Between rungStep [(j, false, s), (i, true, r)] L R :=
  Between.twoEquiv.trans ((exchangeMiddleEquiv hij).trans Between.twoEquiv.symm)

/-- There is at most one colouring between a raising rung and a lowering one at different
places. -/
theorem subsingleton_exchange (hij : i ≠ j) :
    Subsingleton (Between rungStep [(i, true, r), (j, false, s)] L R) := by
  refine Between.twoEquiv.subsingleton_congr.2 ⟨fun P Q => Subtype.ext ?_⟩
  obtain ⟨M, ⟨hLM, hT, -⟩, hMR⟩ := P
  obtain ⟨N, ⟨hLN, hT', -⟩, hNR⟩ := Q
  funext a u
  by_cases h₁ : u = lo i
  · by_cases h₂ : u = hi j
    · subst h₁
      have e : hi i ≠ lo j ∧ hi i ≠ hi j := by
        simp only [lo, hi, ne_eq, Fin.ext_iff] at h₂ ⊢
        omega
      have hM := hMR.1 a _ e.1 e.2
      have hN := hNR.1 a _ e.1 e.2
      rcases hT a with h | h <;> rcases hT' a with h' | h' <;>
        simp [LocalMoved, LocalStays, localPart] at h h' <;> simp_all
    · have e : u ≠ lo j := fun e => hij (lo_inj.1 (h₁.symm.trans e))
      exact (hMR.1 a u e h₂).trans (hNR.1 a u e h₂).symm
  · by_cases h₂ : u = hi i
    · by_cases h₃ : u = lo j
      · subst h₂
        have e : lo i ≠ lo j ∧ lo i ≠ hi j := by
          simp only [lo, hi, ne_eq, Fin.ext_iff] at h₃ ⊢
          omega
        have hM := hMR.1 a _ e.1 e.2
        have hN := hNR.1 a _ e.1 e.2
        rcases hT a with h | h <;> rcases hT' a with h' | h' <;>
          simp [LocalMoved, LocalStays, localPart] at h h' <;> simp_all
      · have e : u ≠ hi j := fun e => hij (hi_inj.1 (h₂.symm.trans e))
        exact (hMR.1 a u h₃ e).trans (hNR.1 a u h₃ e).symm
    · exact (hLM a u h₁ h₂).symm.trans (hLN a u h₁ h₂)

end FoamCat.Sl2.Colouring
