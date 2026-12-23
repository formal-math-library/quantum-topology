/-
The integers of the flat discs and of the half turns of a family of thin knots.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordSums
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Family
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.NormalTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.OtherLongChords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Totals
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.SecondDegree

/-!
# A family of thin knots is thin

In a family of thin knots the discs over a step depend on the step and its letter alone, and the
half turns over the resting half on nothing.  So there are integers for the steps and for the half
turns that count the discs of all closed blocks.

## Main results

* `KnotContact.Thin.IsThinFamily.exists_isThin`: these integers exist.
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA Windows

variable {n m : ℕ}

/-- A derivation that kills the cords acts on the long chords alone. -/
theorem StepCounts.signedDer_long {R : Type*} [CommRing R] (D : StepCounts n) (q : ℕ) (β : Blocks n)
    (l : Rˣ) {h : SlicedChord n m → FreeAlgebra R (SlicedChord n m)} (ha : ∀ s p, h (.a s p) = 0)
    (s : ZMod (2 * m)) (i j : Fin n) :
    signedDer SlicedChord.degree h (D.long q β l s (longChords R s) (longChords R (s + 1)) i j) =
      D.long q β l s (fun i j => h (.c s i j)) (fun i j => h (.c (s + 1) i j)) i j := by
  have h1 (s p) (u) : h (β.short q s (p, u)) = 0 := by cases u <;> exact ha _ _
  have h2 (s p) (u) : (β.short (m := m) q s (p, u)).degree = 0 := by cases u <;> rfl
  unfold long
  rcases β.letter q (opposite s) with _ | g <;> rcases β.letter q s with _ | g' <;>
    simp [longChords, signedDer_mul, h1, h2, apply_ite (signedDer SlicedChord.degree h)]

variable {M q : ℕ} {β : Blocks n}

namespace Blocks

theorem IsClosed.val_lt (h : β.IsClosed M) (hq : 0 < q) {s : ZMod (2 * (M * q))}
    {g : Fin (n - 1) × Bool} (hg : β.letter q s = some g) : s.val < M * q := by
  by_contra hs
  rw [letter, List.getD_eq_default _ _
    (h.length_eq.trans_le ((Nat.le_div_iff_mul_le hq).2 (not_lt.1 hs)))] at hg
  cases hg

theorem IsClosed.letter_opposite (h : β.IsClosed M) (hq : 0 < q) {s : ZMod (2 * (M * q))}
    {g : Fin (n - 1) × Bool} (hg : β.letter q s = some g) : β.letter q (opposite s) = none := by
  by_contra h1
  obtain ⟨g', hg'⟩ := Option.ne_none_iff_exists'.1 h1
  have h2 := h.val_lt hq hg'
  rw [val_opposite_of_lt (h.val_lt hq hg)] at h2
  omega

theorem IsClosed.letter_one (h : β.IsClosed M) (hq : 2 ≤ q) (hM : 0 < M) :
    β.letter q (1 : ZMod (2 * (M * q))) = none := by
  have h1 : 1 * 2 ≤ M * q := Nat.mul_le_mul hM hq
  have : Fact (1 < 2 * (M * q)) := ⟨by omega⟩
  rw [letter, ZMod.val_one, Nat.div_eq_of_lt (by omega), h.first]

theorem IsClosed.letter_opposite_one (h : β.IsClosed M) (hq : 2 ≤ q) (hM : 0 < M) :
    β.letter q (opposite (1 : ZMod (2 * (M * q)))) = none := by
  have h1 : 1 * 2 ≤ M * q := Nat.mul_le_mul hM hq
  have : Fact (1 < 2 * (M * q)) := ⟨by omega⟩
  by_contra h2
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 h2
  have h3 := h.val_lt (by omega) hg
  rw [val_opposite_of_lt (by rw [ZMod.val_one]; omega)] at h3
  omega

/-- At a letter the knot is not cut. -/
theorem IsClosed.ne_one_of_letter (h : β.IsClosed M) (hq : 2 ≤ q) (hM : 0 < M)
    {s : ZMod (2 * (M * q))} {g : Fin (n - 1) × Bool} (hg : β.letter q s = some g) :
    s ≠ 1 ∧ opposite s ≠ 1 := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rw [h1, h.letter_one hq hM] at hg
    cases hg
  · rw [← opposite_opposite s, h1, h.letter_opposite_one hq hM] at hg
    cases hg

theorem IsClosed.flatClass_b (h : β.IsClosed M) (hq : 2 ≤ q) (hM : 0 < M)
    {s : ZMod (2 * (M * q))} {g : Fin (n - 1) × Bool} (hg : β.letter q s = some g)
    (p : OffDiag (Fin n)) (w : List (SlicedChord n (M * q))) : β.flatClass (.b s p) w = 0 := by
  rw [flatClass, if_neg (by simp [(h.ne_one_of_letter hq hM hg).1])]

end Blocks

/-! ### The words of the flat discs -/

section Words

variable {flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
  {half : Blocks n → ℤˣ → SlicedChord n (M * q) →
    FreeAlgebra Coefficient (SlicedChord n (M * q))}

/-- A short chord of degree zero next to a step. -/
private theorem exists_short_eq {s : ZMod (2 * m)} {p : OffDiag (Fin n)} {y : SlicedChord n m}
    (hy : y ∈ β.beside q s p) (h0 : y.degree = 0) : ∃ u, y = β.short q s (p, u) := by
  rcases hy with rfl | rfl | rfl
  · exact ⟨false, rfl⟩
  · cases h0
  · exact ⟨true, rfl⟩

/-- A long chord next to a step has positive degree; if this is one, the chord lies at a narrow
slice. -/
private theorem exists_long_eq {s : ZMod (2 * m)} {i j : Fin n} {y : SlicedChord n m}
    (hy : y ∈ β.besideLong q s i j) :
    1 ≤ y.degree ∧ (y.degree = 1 → ∃ v, y = β.long q s i j v) := by
  rcases hy with rfl | rfl | rfl
  · exact ⟨le_rfl, fun _ => ⟨false, rfl⟩⟩
  · exact ⟨one_le_two, fun h => by cases h⟩
  · exact ⟨le_rfl, fun _ => ⟨true, rfl⟩⟩

/-- The words of a long chord. -/
private theorem flat_e_word (h : HasFamilyWords flat half) (hβ : β.IsClosed M) {s i j w a}
    (hw : wordCount w a (flat β (.e s i j)) ≠ 0) : a = β.flatClass (.e s i j) w ∧
      ((∃ v, w = [β.long q s i j v]) ∨
      (∃ g u v, β.letter q (opposite s) = some g ∧ i = outer g ∧
        w = [β.short q (opposite s) (outward g, u), β.long q s (inner g) j v]) ∨
      ∃ g u v, β.letter q s = some g ∧ j = outer g ∧
        w = [β.long q s i (inner g) u, β.short q s (inward g, v)]) := by
  obtain ⟨length, hl⟩ := h.flat_word β hβ
  obtain ⟨h1, h2, h3⟩ := hl _ _ _ hw
  refine ⟨h2, ?_⟩
  cases h1 with
  | refl => simp [SlicedChord.degree] at h3
  | long mem =>
    obtain ⟨v, rfl⟩ := (exists_long_eq mem).2 (by simpa [SlicedChord.degree] using h3)
    exact .inl ⟨v, rfl⟩
  | finish letter mem mem' =>
    have h4 := (exists_long_eq mem').1
    replace h3 : _ = 2 := h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h3
    obtain ⟨u, rfl⟩ := exists_short_eq mem (by omega)
    obtain ⟨v, rfl⟩ := (exists_long_eq mem').2 (by omega)
    exact .inr (.inl ⟨_, u, v, letter, rfl, rfl⟩)
  | start letter mem mem' =>
    have h4 := (exists_long_eq mem).1
    replace h3 : _ = 2 := h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h3
    obtain ⟨v, rfl⟩ := exists_short_eq mem' (by omega)
    obtain ⟨u, rfl⟩ := (exists_long_eq mem).2 (by omega)
    exact .inr (.inr ⟨_, u, v, letter, rfl, rfl⟩)

/-- The words of a short chord. -/
private theorem flat_b_word {length : SlicedChord n (M * q) → ℝ} {s p}
    {w : List (SlicedChord n (M * q))}
    (h1 : β.FlatWord q length (.b s p) w)
    (h3 : (w.map SlicedChord.degree).sum + 1 = (SlicedChord.b s p : SlicedChord n (M * q)).degree) :
    (∃ u, w = [β.short q s (p, u)]) ∨ ∃ g, β.letter q s = some g ∧ p ≠ outward g ∧ p ≠ inward g ∧
      ∃ w' : List (OffDiag (Fin n) × Bool), w = w'.map (β.short q s) ∧ 2 ≤ w'.length ∧
        ∀ a ∈ w', length (.b s a.1) < length (.b s p) := by
  cases h1 with
  | refl => simp [SlicedChord.degree] at h3
  | short mem =>
    obtain ⟨u, rfl⟩ := exists_short_eq mem (by simpa [SlicedChord.degree] using h3)
    exact .inl ⟨u, rfl⟩
  | @split _ _ g _ letter ne ne' two_le mem =>
    have h4 : (w.map SlicedChord.degree).sum = 0 := by simpa [SlicedChord.degree] using h3
    obtain ⟨l, rfl⟩ : w ∈ Set.range (List.map fun a : {a : OffDiag (Fin n) × Bool //
        length (.b s a.1) < length (.b s p)} => β.short q s a.1) := by
      rw [Set.range_list_map]
      intro y hy
      obtain ⟨p', hp', hy'⟩ := mem y hy
      obtain ⟨u, rfl⟩ := exists_short_eq hy'
        (List.sum_eq_zero_iff.1 h4 _ (List.mem_map_of_mem hy))
      exact ⟨⟨(p', u), hp'⟩, rfl⟩
    refine .inr ⟨g, letter, ne, ne', l.map Subtype.val, by rw [List.map_map]; rfl,
      by simpa using two_le, fun a ha => ?_⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha
    exact a.2

private theorem flat_c (h : HasFamilyWords flat half) (hβ : β.IsClosed M) (s i j) :
    flat β (.c s i j) = 0 := by
  obtain ⟨length, hl⟩ := h.flat_word β hβ
  refine ext_wordCount fun w a => ?_
  rw [map_zero]
  by_contra h1
  obtain ⟨h2, -, h3⟩ := hl _ _ _ h1
  cases h2
  simp [SlicedChord.degree] at h3

private theorem half_short (h : HasFamilyWords flat half) (hβ : β.IsClosed M) (σ : ℤˣ)
    {x : SlicedChord n (M * q)} (hx : ¬ x.IsLong) : half β σ x = 0 := by
  refine ext_wordCount fun w a => ?_
  rw [map_zero]
  by_contra h1
  exact hx (h.half_word β hβ σ _ _ _ h1).1

end Words

/-! ### The classes of the flat discs -/

/-- The unit with the exponents `a`. -/
private abbrev monomial (a : Fin 3 → ℤ) : Coefficientˣ :=
  ∏ k, coefficientUnit k ^ a k

private theorem monomial_smul (z : ℤ) (a : Fin 3 → ℤ) : monomial (z • a) = monomial a ^ z := by
  simp only [monomial, Pi.smul_apply, smul_eq_mul, mul_comm z, zpow_mul, Finset.prod_zpow]

private theorem natCast_ne_zero {k : ℕ} (hk : 0 < k) (hk' : k < 2 * m) : (k : ZMod (2 * m)) ≠ 0 :=
  fun h => by
    have := Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff _ _).1 h)
    omega

private theorem one_ne_two (hm : 1 < m) : (1 : ZMod (2 * m)) ≠ 2 := fun h =>
  natCast_ne_zero (m := m) one_pos (by omega) (by rw [Nat.cast_one]; linear_combination -h)

private theorem opposite_one_ne_two (hm : 1 < m) : opposite (1 : ZMod (2 * m)) ≠ 2 := fun h =>
  natCast_ne_zero (m := m) (k := m - 1) (by omega) (by omega) (by
    rw [opposite] at h
    rw [Nat.cast_sub hm.le, Nat.cast_one]
    linear_combination h)

private theorem opposite_ne (hm : 0 < m) (s : ZMod (2 * m)) : opposite s ≠ s := fun h =>
  natCast_ne_zero (m := m) hm (by omega) (by rw [opposite] at h; linear_combination h)

private theorem firstScale_eq (l : Coefficientˣ) (i : Fin n) :
    firstScale l i = l ^ (if i.val = 0 then 1 else 0 : ℤ) := by
  unfold firstScale
  split_ifs <;> simp

/-- The units of the two strips of a long chord of the step `s`, if the knot is cut on the strand
`0` in the step `1`. -/
private def stripScale {R : Type*} [CommRing R] (l : Rˣ) (s : ZMod (2 * m)) (i j : Fin n)
    (v : Bool) : Rˣ :=
  if v then (if opposite s = 1 then firstScale l i else 1) *
    (if s = 1 then firstScale l j else 1)⁻¹ else 1

private theorem stripScale_eq_one {R : Type*} [CommRing R] (l : Rˣ) {s : ZMod (2 * m)} (hs : s ≠ 1)
    (hs' : opposite s ≠ 1) (i j : Fin n) (v : Bool) : stripScale l s i j v = 1 := by
  cases v <;> simp [stripScale, hs, hs']

/-- The unit of the two strips of a long chord. -/
private theorem monomial_flatClass_long (hβ : β.IsClosed M) (hM : 0 < M) (hq : 2 ≤ q)
    (s : ZMod (2 * (M * q))) (i j : Fin n) (v : Bool) :
    monomial (β.flatClass (.e s i j) [β.long q s i j v]) =
      stripScale (monomial β.loopClass) s i j v := by
  unfold stripScale
  have hm : 1 < M * q := by nlinarith
  have h1 := one_ne_two hm
  have h2 := opposite_one_ne_two hm
  have h3 := opposite_ne (m := M * q) (by omega)
  have h4 := Blocks.renumber_of_none (hβ.letter_one hq hM)
  have h5 := Blocks.renumber_of_none (hβ.letter_opposite_one hq hM)
  by_cases hs : s = 1
  · subst hs
    rw [Blocks.flatClass, if_pos (.inr ⟨i, j, .inl rfl⟩), monomial_smul]
    cases v
    · simp [Blocks.long, SlicedChord.firstEnds, h1, h2]
    · simp [Blocks.long, SlicedChord.firstEnds, h3, h4, h5, one_add_one_eq_two, firstScale_eq]
  · by_cases hs' : s = opposite 1
    · subst hs'
      rw [Blocks.flatClass, if_pos (.inr ⟨i, j, .inr rfl⟩), monomial_smul]
      cases v
      · simp [Blocks.long, SlicedChord.firstEnds, h1, h2, opposite_opposite]
      · simp [Blocks.long, SlicedChord.firstEnds, h3, h4, h5, one_add_one_eq_two, firstScale_eq,
          opposite_opposite, ← opposite_add_one]
    · rw [Blocks.flatClass, if_neg (by simp [hs, hs'])]
      have hs'' : opposite s ≠ 1 := fun h => hs' (by rw [← h, opposite_opposite])
      simp [hs, hs'', monomial]

/-- The unit of the two strips of a short chord. -/
private theorem monomial_flatClass_short (hβ : β.IsClosed M) (hM : 0 < M) (hq : 2 ≤ q)
    (s : ZMod (2 * (M * q))) (p : OffDiag (Fin n)) (v : Bool) :
    monomial (β.flatClass (.b s p) [β.short q s (p, v)]) = if v ∧ s = 1 then
      firstScale (monomial β.loopClass) p.1.1 * (firstScale (monomial β.loopClass) p.1.2)⁻¹
        else 1 := by
  have hm : 1 < M * q := by nlinarith
  have h1 := one_ne_two hm
  have h4 := Blocks.renumber_of_none (hβ.letter_one hq hM)
  by_cases hs : s = 1
  · subst hs
    rw [Blocks.flatClass, if_pos (.inl ⟨p, rfl⟩), monomial_smul]
    cases v
    · simp [Blocks.short, SlicedChord.firstEnds, h1]
    · simp [Blocks.short, SlicedChord.firstEnds, h4, one_add_one_eq_two, firstScale_eq, pairMap,
        zpow_sub]
  · rw [Blocks.flatClass, if_neg (by simp [hs])]
    simp [hs, monomial]

private theorem flatClass_e_of_ne_one {s : ZMod (2 * m)} (hs : s ≠ 1) (hs' : opposite s ≠ 1)
    (i j : Fin n) (w : List (SlicedChord n m)) : β.flatClass (.e s i j) w = 0 := by
  refine if_neg ?_
  rintro (⟨p, ⟨⟩⟩ | ⟨i', j', h | h⟩)
  · exact hs (SlicedChord.e.inj h).1
  · exact hs' (by rw [(SlicedChord.e.inj h).1, opposite_opposite])

/-! ### The integers of the steps -/

section Counts

variable {flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
  {half : Blocks n → ℤˣ → SlicedChord n (M * q) →
    FreeAlgebra Coefficient (SlicedChord n (M * q))} {β' : Blocks n}

private theorem renumber_congr {s : ZMod (2 * m)} (h : β.letter q s = β'.letter q s) :
    β.renumber q s = β'.renumber q s := by
  rw [Blocks.renumber, Blocks.renumber, h]

private theorem short_congr {s : ZMod (2 * m)} (h : β.letter q s = β'.letter q s) :
    β.short q s = β'.short q s := by
  funext ⟨p, u⟩
  cases u
  · rfl
  · rw [Blocks.short, Blocks.short, renumber_congr h]

private theorem long_congr {s : ZMod (2 * m)} (h : β.letter q s = β'.letter q s)
    (h' : β.letter q (opposite s) = β'.letter q (opposite s)) :
    β.long q s = β'.long q s := by
  funext i j v
  cases v
  · rfl
  · rw [Blocks.long, Blocks.long, renumber_congr h, renumber_congr h']

/-- The differential of a short chord in a step through a letter. -/
private theorem exists_short (h : IsThinFamily flat half fun _ v => if v then -1 else 1)
    (hM : 0 < M) (hq : 2 ≤ q) (k : ℕ) (g : Fin (n - 1) × Bool) : ∃ rank : OffDiag (Fin n) → ℕ, ∀ p,
      ∃ (z : FreeAlgebra ℤ (OffDiag (Fin n) × Bool)) (x y : ℤˣ),
      z - ((x : ℤ) • FreeAlgebra.ι ℤ (p, false) + (y : ℤ) • FreeAlgebra.ι ℤ (p, true)) ∈
        Submodule.span ℤ {z | (p ≠ outward g ∧ p ≠ inward g) ∧
          ∃ w : List (OffDiag (Fin n) × Bool), 2 ≤ w.length ∧ (∀ a ∈ w, rank a.1 < rank p) ∧
            z = (w.map (FreeAlgebra.ι ℤ)).prod} ∧
      ∀ β : Blocks n, β.IsClosed M → ∀ s : ZMod (2 * (M * q)), s.val = k → β.letter q s = some g →
        flat β (.b s p) =
          FreeAlgebra.lift ℤ (FreeAlgebra.ι Coefficient ∘ β.short q s) z := by
  classical
  have : NeZero (2 * (M * q)) := ⟨by positivity⟩
  by_cases hex : ∃ β : Blocks n, β.IsClosed M ∧ ∃ s : ZMod (2 * (M * q)), s.val = k ∧
      β.letter q s = some g
  · obtain ⟨β, hβ, s, rfl, hg⟩ := hex
    obtain ⟨length, hl⟩ := h.flat_word β hβ
    refine ⟨fun p => (Finset.univ.filter fun p' : OffDiag (Fin n) =>
      length (.b s p') < length (.b s p)).card, fun p => ?_⟩
    set rank : OffDiag (Fin n) → ℕ := fun p => (Finset.univ.filter fun p' : OffDiag (Fin n) =>
      length (.b s p') < length (.b s p)).card with hrank
    have hlt : ∀ p' p, length (.b s p') < length (.b s p) → rank p' < rank p := fun p' p hp =>
      Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.trans hp).2 ⟨p', by simpa using hp, by simp⟩
    obtain ⟨x, hx⟩ := h.strip_letter β hβ s g p false hg
    obtain ⟨y, hy⟩ := h.strip_letter β hβ s g p true hg
    set Φ := FreeAlgebra.lift ℤ (FreeAlgebra.ι Coefficient ∘ β.short q s)
    set S := Submodule.span ℤ {z | (p ≠ outward g ∧ p ≠ inward g) ∧
      ∃ w : List (OffDiag (Fin n) × Bool), 2 ≤ w.length ∧ (∀ a ∈ w, rank a.1 < rank p) ∧
        z = (w.map (FreeAlgebra.ι ℤ)).prod} with hS
    set z₀ := (x : ℤ) • FreeAlgebra.ι ℤ (p, false) + (y : ℤ) • FreeAlgebra.ι ℤ (p, true) with hz₀
    have hne : β.short q s (p, false) ≠ β.short q s (p, true) := fun h1 =>
      natCast_ne_zero (m := M * q) one_pos (by nlinarith) (by
        have h2 := (SlicedChord.a.inj h1).1
        rw [Nat.cast_one]
        linear_combination -h2)
    have h1 (w : List (SlicedChord n (M * q))) (a : Fin 3 → ℤ) : wordCount w a (Φ z₀) =
        (x : ℤ) * (if w = [β.short q s (p, false)] ∧ a = 0 then 1 else 0) +
          (y : ℤ) * (if w = [β.short q s (p, true)] ∧ a = 0 then 1 else 0) := by
      rw [← wordCount_word, ← wordCount_word]
      simp [Φ, hz₀, -zsmul_eq_mul]
    have h2 : flat β (.b s p) - Φ z₀ ∈ S.toAddSubgroup.map (Φ : _ →+ _) := by
      refine mem_of_wordCount fun w a hw => ?_
      rw [map_sub, h1] at hw
      have h3 (u) : ¬ (w = [β.short q s (p, u)] ∧ a = 0) := by
        rintro ⟨rfl, rfl⟩
        cases u <;> simp [hx, hy, hne, hne.symm] at hw
      rw [if_neg (h3 _), if_neg (h3 _), mul_zero, mul_zero, add_zero, sub_zero] at hw
      obtain ⟨h4, h5, h6⟩ := hl _ _ _ hw
      rw [hβ.flatClass_b hq hM hg] at h5
      subst h5
      obtain ⟨u, rfl⟩ | ⟨g', hg', ne, ne', w', rfl, hw', hw''⟩ := flat_b_word h4 h6
      · exact absurd ⟨rfl, rfl⟩ (h3 u)
      · obtain rfl : g = g' := Option.some_injective _ (hg.symm.trans hg')
        refine ⟨_, Submodule.subset_span ⟨⟨ne, ne'⟩, w', hw', fun a ha => hlt _ _ (hw'' a ha), rfl⟩,
          ?_⟩
        rw [single_one_eq_prod, Finset.prod_eq_one fun i _ => zpow_zero _, Units.val_one, one_smul]
        simp [Φ, map_list_prod]
    obtain ⟨z, hz, hz'⟩ := h2
    refine ⟨z + z₀, x, y, by rwa [add_sub_cancel_right], fun β' hβ' s' hs' hg' => ?_⟩
    obtain rfl : s' = s := ZMod.val_injective _ hs'
    rw [h.flat_b β' β hβ' hβ s' p (hβ.ne_one_of_letter hq hM hg).1 (hg'.trans hg.symm),
      short_congr (hg'.trans hg.symm), map_add]
    exact (sub_eq_iff_eq_add.1 hz'.symm)
  · exact ⟨0, fun p => ⟨_, 1, 1, by rw [sub_self]; exact zero_mem _, fun β hβ s hs hg =>
      absurd ⟨β, hβ, s, hs, hg⟩ hex⟩⟩

/-- The discs from a long chord that ends on the outer strand of a letter. -/
private theorem exists_finish (h : IsFamilyLocal flat half) (hM : 0 < M) (hq : 2 ≤ q) (k : ℕ)
    (g : Fin (n - 1) × Bool) (j : Fin n) (u v : Bool) : ∃ z : ℤ, ∀ β : Blocks n, β.IsClosed M →
      ∀ s : ZMod (2 * (M * q)), (opposite s).val = k → β.letter q (opposite s) = some g →
        wordCount [β.short q (opposite s) (outward g, u), β.long q s (inner g) j v] 0
          (flat β (.e s (outer g) j)) = z := by
  have : NeZero (2 * (M * q)) := ⟨by positivity⟩
  by_cases hex : ∃ β : Blocks n, β.IsClosed M ∧ ∃ s : ZMod (2 * (M * q)), (opposite s).val = k ∧
      β.letter q (opposite s) = some g
  · obtain ⟨β, hβ, s, rfl, hg⟩ := hex
    refine ⟨wordCount [β.short q (opposite s) (outward g, u), β.long q s (inner g) j v] 0
      (flat β (.e s (outer g) j)), fun β' hβ' s' hs' hg' => ?_⟩
    obtain rfl : s' = s := by
      rw [← opposite_opposite s', ZMod.val_injective _ hs', opposite_opposite]
    obtain ⟨h1, h2⟩ := hβ.ne_one_of_letter hq hM hg
    have h3 := (hβ'.letter_opposite (by omega) hg').trans (hβ.letter_opposite (by omega) hg).symm
    rw [opposite_opposite] at h2 h3
    have h4 := hg'.trans hg.symm
    rw [short_congr h4, long_congr h3 h4, h.flat_e β' β hβ' hβ s' _ _ h2 h1 h3 h4]
  · exact ⟨0, fun β hβ s hs hg => absurd ⟨β, hβ, s, hs, hg⟩ hex⟩

/-- The discs from a long chord that begins on the outer strand of a letter. -/
private theorem exists_start (h : IsFamilyLocal flat half) (hM : 0 < M) (hq : 2 ≤ q) (k : ℕ)
    (g : Fin (n - 1) × Bool) (i : Fin n) (u v : Bool) : ∃ z : ℤ, ∀ β : Blocks n, β.IsClosed M →
      ∀ s : ZMod (2 * (M * q)), s.val = k → β.letter q s = some g →
        wordCount [β.long q s i (inner g) u, β.short q s (inward g, v)] 0
          (flat β (.e s i (outer g))) = z := by
  have : NeZero (2 * (M * q)) := ⟨by positivity⟩
  by_cases hex : ∃ β : Blocks n, β.IsClosed M ∧ ∃ s : ZMod (2 * (M * q)), s.val = k ∧
      β.letter q s = some g
  · obtain ⟨β, hβ, s, rfl, hg⟩ := hex
    refine ⟨wordCount [β.long q s i (inner g) u, β.short q s (inward g, v)] 0
      (flat β (.e s i (outer g))), fun β' hβ' s' hs' hg' => ?_⟩
    obtain rfl : s' = s := ZMod.val_injective _ hs'
    obtain ⟨h1, h2⟩ := hβ.ne_one_of_letter hq hM hg
    have h3 := (hβ'.letter_opposite (by omega) hg').trans (hβ.letter_opposite (by omega) hg).symm
    have h4 := hg'.trans hg.symm
    rw [short_congr h4, long_congr h4 h3, h.flat_e β' β hβ' hβ s' _ _ h1 h2 h4 h3]
  · exact ⟨0, fun β hβ s hs hg => absurd ⟨β, hβ, s, hs, hg⟩ hex⟩

/-- The half turns over the resting half as a matrix of cords. -/
private theorem exists_turn (h : HasFamilyWords flat half) (h' : IsFamilyLocal flat half)
    (hm : 0 < M * q) {N : ℤ} (hN : ∀ β : Blocks n, β.IsClosed M → ∀ σ δ i,
      wordCount [] (turnClass σ δ) (half β σ (.c (restSlice (M * q) σ) i i)) = N) (σ : ℤˣ) :
    ∃ w : Weight ℤ (Fin n), (∀ i j, j < i → w.α i j = 0) ∧ (∀ i j, i < j → w.β i j = 0) ∧
      w.δ = N ∧ w.γ = N ∧ ∀ β : Blocks n, β.IsClosed M → ∀ i j,
        collapse Coefficient (half β σ (.c (restSlice (M * q) σ) i j)) =
          weighted (fun i j => (monomial (turnClass σ 1) : Coefficient) * w.α i j +
              (monomial (turnClass σ (-1)) : Coefficient) * w.β i j)
            ((monomial (turnClass σ 1) : Coefficient) * w.δ +
              (monomial (turnClass σ (-1)) : Coefficient) * w.γ)
            (FreeAlgebra.ι Coefficient) i j := by
  classical
  have : NeZero (2 * (M * q)) := ⟨by omega⟩
  have hne : turnClass σ 1 ≠ turnClass σ (-1) := fun h1 => by
    have h2 := congrFun h1 1
    simp [turnClass] at h2
  by_cases hex : ∃ β : Blocks n, β.IsClosed M
  · obtain ⟨β₀, hβ₀⟩ := hex
    let c (δ : ℤˣ) (i j : Fin n) : ℤ := if hij : i ≠ j then ∑ s : ZMod (2 * (M * q)),
      wordCount [.a s ⟨(i, j), hij⟩] (turnClass σ δ)
        (half β₀ σ (.c (restSlice (M * q) σ) i j)) else 0
    have key (δ : ℤˣ) {i j : Fin n} (hij : i ≠ j) (hδ : if δ = 1 then i < j else j < i) :
        collapse Coefficient (half β₀ σ (.c (restSlice (M * q) σ) i j)) =
          ((monomial (turnClass σ δ) : Coefficient) * c δ i j) •
            FreeAlgebra.ι Coefficient (⟨(i, j), hij⟩ : OffDiag (Fin n)) := by
      let f (s : ZMod (2 * (M * q))) : List (SlicedChord n (M * q)) × (Fin 3 → ℤ) :=
        ([.a s ⟨(i, j), hij⟩], turnClass σ δ)
      have hf : Function.Injective f := fun s s' hs => by simpa [f] using hs
      rw [congrArg (collapse Coefficient) (eq_sum_of_wordCount hf fun w a hw => ?_)]
      · simp [f, c, hij, collapse, Finset.mul_sum, Finset.sum_smul, smul_smul, mul_comm]
      · obtain ⟨δ', rfl, ⟨rfl, -⟩ | ⟨s, p, hp, rfl, hδ'⟩⟩ := h.rest_word β₀ hβ₀ σ i j w a hw
        · exact absurd rfl hij
        · obtain rfl : p = ⟨(i, j), hij⟩ := Subtype.ext hp
          refine ⟨s, ?_⟩
          rcases Int.units_eq_one_or δ with rfl | rfl <;>
            rcases Int.units_eq_one_or δ' with rfl | rfl
          · rfl
          · exact absurd hδ (by simpa using hδ'.not_gt)
          · exact absurd hδ (by simpa using hδ'.not_gt)
          · rfl
    refine ⟨⟨fun i j => if i < j then c 1 i j else 0, fun i j => if j < i then c (-1) i j else 0,
      N, N⟩, fun i j hij => if_neg hij.not_gt, fun i j hij => if_neg hij.not_gt, rfl, rfl,
      fun β hβ i j => ?_⟩
    rw [h'.half_c β β₀ hβ hβ₀]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [key 1 hij.ne (by simpa using hij), weighted_ne _ _ _ hij.ne]
      simp [hij, hij.not_gt]
    · let f (δ : ℤˣ) : List (SlicedChord n (M * q)) × (Fin 3 → ℤ) := ([], turnClass σ δ)
      have hf : Function.Injective f := fun δ δ' hδ => by
        have h1 := congrArg Prod.snd hδ
        rcases Int.units_eq_one_or δ with rfl | rfl <;> rcases Int.units_eq_one_or δ' with rfl | rfl
        exacts [rfl, absurd h1 hne, absurd h1.symm hne, rfl]
      rw [congrArg (collapse Coefficient) (eq_sum_of_wordCount hf fun w a hw => ?_), weighted_self]
      · simp [f, hN β₀ hβ₀, UnitsInt.univ, Algebra.algebraMap_eq_smul_one, add_smul, smul_smul,
          mul_comm]
      · obtain ⟨δ, rfl, ⟨-, rfl⟩ | ⟨s, p, hp, -⟩⟩ := h.rest_word β₀ hβ₀ σ i i w a hw
        · exact ⟨δ, rfl⟩
        · exact absurd (by rw [hp]) p.2
    · rw [key (-1) hij.ne' (by simpa using hij), weighted_ne _ _ _ hij.ne']
      simp [hij, hij.not_gt]
  · exact ⟨⟨0, 0, N, N⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl,
      fun β hβ => absurd ⟨β, hβ⟩ hex⟩

private theorem injective_long (hm : 0 < m) (s : ZMod (2 * m)) (i j : Fin n) :
    Function.Injective (β.long q s i j) := by
  have h1 : s ≠ s + 1 := fun h => natCast_ne_zero (m := m) one_pos (by omega) (by
    rw [Nat.cast_one]
    linear_combination -h)
  rintro (_ | _) (_ | _) h
  · rfl
  · exact absurd (SlicedChord.c.inj h).1 h1
  · exact absurd (SlicedChord.c.inj h).1 h1.symm
  · rfl

private theorem injective_short (hm : 0 < m) (s : ZMod (2 * m)) (p : OffDiag (Fin n)) :
    Function.Injective fun u => β.short q s (p, u) := by
  have h1 : s ≠ s + 1 := fun h => natCast_ne_zero (m := m) one_pos (by omega) (by
    rw [Nat.cast_one]
    linear_combination -h)
  rintro (_ | _) (_ | _) h
  · rfl
  · exact absurd (SlicedChord.a.inj h).1 h1
  · exact absurd (SlicedChord.a.inj h).1 h1.symm
  · rfl

/-- The words with a long chord as sums. -/
private theorem long_longChords {R : Type*} [CommRing R] (D : StepCounts n) (l : Rˣ)
    (s : ZMod (2 * m)) (i j : Fin n) :
    D.long q β l s (longChords R s) (longChords R (s + 1)) i j =
      FreeAlgebra.ι R (β.long q s i j false) -
        (stripScale l s i j true : R) • FreeAlgebra.ι R (β.long q s i j true) +
      ((β.letter q (opposite s)).elim 0 fun g => if i = outer g then ∑ u, ∑ v,
        (D.finish (opposite s).val g j u v : R) • (stripScale l s (inner g) j v : R) •
          (FreeAlgebra.ι R (β.short q (opposite s) (outward g, u)) *
            FreeAlgebra.ι R (β.long q s (inner g) j v)) else 0) +
      (β.letter q s).elim 0 fun g => if j = outer g then ∑ u, ∑ v,
        (D.start s.val g i u v : R) • (stripScale l s i (inner g) u : R) •
          (FreeAlgebra.ι R (β.long q s i (inner g) u) *
            FreeAlgebra.ι R (β.short q s (inward g, v))) else 0 := by
  rw [StepCounts.long]
  rcases β.letter q (opposite s) with _ | g <;> rcases β.letter q s with _ | g' <;>
    simp [longChords, Blocks.long, stripScale]

/-- The two strips of a chord have opposite signs. -/
private theorem sum_strips {X : Type*} (x : Bool → FreeAlgebra Coefficient X) :
    ∑ v, (((if v then -1 else 1 : ℤˣ) : ℤ) : Coefficient) • x v = x false - x true := by
  rw [Fintype.sum_bool, sub_eq_neg_add]
  refine congrArg₂ (· + ·) ?_ (by simp)
  rw [if_pos rfl, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  exact neg_one_smul Coefficient (x true)

/-- The flat discs of a long chord at a wide slice. -/
private theorem flat_e_eq (h : IsThinFamily flat half fun _ v => if v then -1 else 1) (hM : 0 < M)
    (hq : 2 ≤ q) {D : StepCounts n}
    (hf : ∀ k g j u v, ∀ β : Blocks n, β.IsClosed M → ∀ s : ZMod (2 * (M * q)),
      (opposite s).val = k → β.letter q (opposite s) = some g →
        wordCount [β.short q (opposite s) (outward g, u), β.long q s (inner g) j v] 0
          (flat β (.e s (outer g) j)) = D.finish k g j u v)
    (hs : ∀ k g i u v, ∀ β : Blocks n, β.IsClosed M → ∀ s : ZMod (2 * (M * q)), s.val = k →
      β.letter q s = some g → wordCount [β.long q s i (inner g) u, β.short q s (inward g, v)] 0
          (flat β (.e s i (outer g))) = D.start k g i u v)
    (hβ : β.IsClosed M) (s : ZMod (2 * (M * q))) (i j : Fin n) :
    flat β (.e s i j) = D.long q β (monomial β.loopClass) s (longChords Coefficient s)
      (longChords Coefficient (s + 1)) i j := by
  have hm : 0 < M * q := by positivity
  by_cases h1 : ∃ g, β.letter q (opposite s) = some g ∧ i = outer g
  · obtain ⟨g, hg, rfl⟩ := h1
    have hg' := hβ.letter_opposite (by omega) hg
    rw [opposite_opposite] at hg'
    obtain ⟨h2, h3⟩ := hβ.ne_one_of_letter hq hM hg
    rw [opposite_opposite] at h3
    let f : Bool ⊕ Bool × Bool → List (SlicedChord n (M * q)) × (Fin 3 → ℤ)
      | .inl v =>
        ([β.long q s (outer g) j v], β.flatClass (.e s (outer g) j) [β.long q s (outer g) j v])
      | .inr (u, v) => ([β.short q (opposite s) (outward g, u), β.long q s (inner g) j v], 0)
    have hf' : Function.Injective f := by
      rintro (v | ⟨u, v⟩) (v' | ⟨u', v'⟩) h4
      · simpa [f, (injective_long hm s _ _).eq_iff] using congrArg Prod.fst h4
      · simp [f] at h4
      · simp [f] at h4
      · simpa [f, (injective_long hm s _ _).eq_iff, (injective_short hm _ _).eq_iff] using h4
    refine (eq_sum_of_wordCount hf' fun w a hw => ?_).trans ?_
    · obtain ⟨ha, ⟨v, rfl⟩ | ⟨g', u, v, hg'', -, rfl⟩ | ⟨g', u, v, hg'', -⟩⟩ :=
        flat_e_word h.toHasFamilyWords hβ hw
      · exact ⟨.inl v, Prod.ext rfl ha.symm⟩
      · obtain rfl : g = g' := Option.some_injective _ (hg.symm.trans hg'')
        exact ⟨.inr (u, v), Prod.ext rfl (ha.trans (flatClass_e_of_ne_one h3 h2 _ _ _)).symm⟩
      · cases hg'.symm.trans hg''
    · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [f, h.strip_long β hβ, hf _ g j _ _ β hβ s rfl hg, monomial_flatClass_long hβ hM hq]
      rw [sum_strips, long_longChords, hg, hg']
      simp [stripScale_eq_one _ h3 h2]
  by_cases h1' : ∃ g, β.letter q s = some g ∧ j = outer g
  · obtain ⟨g, hg, rfl⟩ := h1'
    have hg' := hβ.letter_opposite (by omega) hg
    obtain ⟨h2, h3⟩ := hβ.ne_one_of_letter hq hM hg
    let f : Bool ⊕ Bool × Bool → List (SlicedChord n (M * q)) × (Fin 3 → ℤ)
      | .inl v =>
        ([β.long q s i (outer g) v], β.flatClass (.e s i (outer g)) [β.long q s i (outer g) v])
      | .inr (u, v) => ([β.long q s i (inner g) u, β.short q s (inward g, v)], 0)
    have hf' : Function.Injective f := by
      rintro (v | ⟨u, v⟩) (v' | ⟨u', v'⟩) h4
      · simpa [f, (injective_long hm s _ _).eq_iff] using congrArg Prod.fst h4
      · simp [f] at h4
      · simp [f] at h4
      · simpa [f, (injective_long hm s _ _).eq_iff, (injective_short hm _ _).eq_iff] using h4
    refine (eq_sum_of_wordCount hf' fun w a hw => ?_).trans ?_
    · obtain ⟨ha, ⟨v, rfl⟩ | ⟨g', u, v, hg'', -⟩ | ⟨g', u, v, hg'', -, rfl⟩⟩ :=
        flat_e_word h.toHasFamilyWords hβ hw
      · exact ⟨.inl v, Prod.ext rfl ha.symm⟩
      · cases hg'.symm.trans hg''
      · obtain rfl : g = g' := Option.some_injective _ (hg.symm.trans hg'')
        exact ⟨.inr (u, v), Prod.ext rfl (ha.trans (flatClass_e_of_ne_one h2 h3 _ _ _)).symm⟩
    · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [f, h.strip_long β hβ, hs _ g i _ _ β hβ s rfl hg, monomial_flatClass_long hβ hM hq]
      rw [sum_strips, long_longChords, hg, hg']
      simp [stripScale_eq_one _ h2 h3]
  let f (v : Bool) : List (SlicedChord n (M * q)) × (Fin 3 → ℤ) :=
    ([β.long q s i j v], β.flatClass (.e s i j) [β.long q s i j v])
  have hf' : Function.Injective f := fun v v' h4 => by
    simpa [f, (injective_long hm s _ _).eq_iff] using congrArg Prod.fst h4
  refine (eq_sum_of_wordCount hf' fun w a hw => ?_).trans ?_
  · obtain ⟨ha, ⟨v, rfl⟩ | ⟨g, u, v, hg, hi, -⟩ | ⟨g, u, v, hg, hj, -⟩⟩ :=
      flat_e_word h.toHasFamilyWords hβ hw
    · exact ⟨v, Prod.ext rfl ha.symm⟩
    · exact absurd ⟨g, hg, hi⟩ h1
    · exact absurd ⟨g, hg, hj⟩ h1'
  · have h5 (g) (hg : β.letter q (opposite s) = some g) : i ≠ outer g := fun h => h1 ⟨g, hg, h⟩
    have h6 (g) (hg : β.letter q s = some g) : j ≠ outer g := fun h => h1' ⟨g, hg, h⟩
    simp only [f, h.strip_long β hβ, monomial_flatClass_long hβ hM hq]
    rw [sum_strips, long_longChords]
    rcases hg : β.letter q (opposite s) with _ | g <;> rcases hg' : β.letter q s with _ | g'
    · simp [stripScale]
    · simp [h6 _ hg', stripScale]
    · simp [h5 _ hg, stripScale]
    · simp [h5 _ hg, h6 _ hg', stripScale]

/-- The flat discs of a short chord between strands at rest. -/
private theorem flat_b_rest (h : IsThinFamily flat half fun _ v => if v then -1 else 1) (hM : 0 < M)
    (hq : 2 ≤ q) (hβ : β.IsClosed M) {s : ZMod (2 * (M * q))} (hs : β.letter q s = none)
    (p : OffDiag (Fin n)) : flat β (.b s p) = FreeAlgebra.ι Coefficient (.a s p) -
      (if s = 1 then ((firstScale (monomial β.loopClass) p.1.1 *
        (firstScale (monomial β.loopClass) p.1.2)⁻¹ : Coefficientˣ) : Coefficient) else 1) •
          FreeAlgebra.ι Coefficient (.a (s + 1) p) := by
  have hm : 0 < M * q := by positivity
  obtain ⟨length, hl⟩ := h.flat_word β hβ
  let f (v : Bool) : List (SlicedChord n (M * q)) × (Fin 3 → ℤ) :=
    ([β.short q s (p, v)], β.flatClass (.b s p) [β.short q s (p, v)])
  have hf : Function.Injective f := fun v v' h4 => by
    simpa [f, (injective_short hm s _).eq_iff] using congrArg Prod.fst h4
  refine (eq_sum_of_wordCount hf fun w a hw => ?_).trans ?_
  · obtain ⟨h1, h2, h3⟩ := hl _ _ _ hw
    obtain ⟨u, rfl⟩ | ⟨g, hg, -⟩ := flat_b_word h1 h3
    · exact ⟨u, Prod.ext rfl h2.symm⟩
    · cases hs.symm.trans hg
  · simp only [f, h.strip_rest β hβ s p _ hs, monomial_flatClass_short hβ hM hq]
    have h1 : β.short q s (p, true) = .a (s + 1) p := by
      simp [Blocks.short, Blocks.renumber_of_none hs, pairMap]
    rw [sum_strips, h1]
    by_cases h2 : s = 1 <;> simp [h2, Blocks.short]

private theorem mem_arc_of_wordCount {s : ZMod (2 * m)} {l : ℕ}
    {p : FreeAlgebra Coefficient (SlicedChord n m)}
    (h : ∀ w a, wordCount w a p ≠ 0 → ∀ y ∈ w, y ∈ arcChords s l) : p ∈ arc Coefficient s l := by
  refine mem_of_wordCount (S := (arc Coefficient s l).toSubmodule.toAddSubgroup) fun w a hw =>
    Subalgebra.smul_mem _ (list_prod_mem fun x hx => ?_) _
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨k, hk, p, rfl⟩ | ⟨k, hk, p, rfl⟩ := h w a hw y hy
  · exact Algebra.subset_adjoin (.inl ⟨k, hk, p, rfl⟩)
  · exact Algebra.subset_adjoin (.inr ⟨k, hk, p, rfl⟩)

private theorem mem_homog_of_wordCount {k : ℕ} {p : FreeAlgebra Coefficient (SlicedChord n m)}
    (h : ∀ w a, wordCount w a p ≠ 0 → (w.map SlicedChord.degree).sum = k) :
    p ∈ homog Coefficient SlicedChord.degree k :=
  mem_of_wordCount (S := (homog Coefficient SlicedChord.degree k).toAddSubgroup) fun w a hw =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, h w a hw, rfl⟩)

/-- On words in short chords derivations with the same values there agree. -/
private theorem signedDer_congr {R : Type*} [CommRing R]
    {d d' : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
    (ha : ∀ s p, d (.a s p) = d' (.a s p))
    (hb : ∀ s p, d (.b s p) = d' (.b s p)) {s : ZMod (2 * m)} {l : ℕ}
    {x : FreeAlgebra R (SlicedChord n m)} (hx : x ∈ arc R s l) :
    signedDer SlicedChord.degree d x = signedDer SlicedChord.degree d' x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, -, p, rfl⟩ | ⟨k, -, p, rfl⟩ := hx
    · rw [signedDer_ι, signedDer_ι, ha]
    · rw [signedDer_ι, signedDer_ι, hb]
  | algebraMap r => rw [signedDer_algebraMap, signedDer_algebraMap]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [signedDer_mul, signedDer_mul, hx, hy]

/-- The half turns of the long chords are flat. -/
private theorem long_half {ε : Option (OffDiag (Fin n)) → Bool → ℤˣ} (h : IsThinFamily flat half ε)
    (hn : 2 ≤ n) (hβ : β.IsClosed M) {D : StepCounts n} {L : Coefficientˣ}
    (he : ∀ s i j, flat β (.e s i j) = D.long q β L s (longChords Coefficient s)
      (longChords Coefficient (s + 1)) i j) (σ : ℤˣ) (s : ZMod (2 * (M * q))) (i j : Fin n)
    {t : ZMod (2 * (M * q))} {l : ℕ} (ht : half β σ (.e s i j) ∈ arc Coefficient t l) :
    D.long q β L s (fun i j => half β σ (.c s i j)) (fun i j => half β σ (.c (s + 1) i j)) i j +
      signedDer SlicedChord.degree (fun x => flat β x + half β 1 x + half β (-1) x)
        (half β σ (.e s i j)) = 0 := by
  obtain ⟨g, hg⟩ := h.turns β hβ
  have ha (σ : ℤˣ) (s p) : half β σ (.a s p) = 0 := half_short h.toHasFamilyWords hβ σ not_false
  have hb (σ : ℤˣ) (s p) : half β σ (.b s p) = 0 := half_short h.toHasFamilyWords hβ σ not_false
  have h0 (k : ℕ) (hk : 0 < k) (hk' : k < 4) : (k : ZMod (2 * n)) ≠ 0 :=
    natCast_ne_zero hk (by omega)
  have h1 := (h.isSemifree β hβ).signedDer_add_signedDer_eq_zero (t := (1 : ZMod (2 * n)))
    (by simpa using h0 1) (by simpa [one_add_one_eq_two] using h0 2)
    (by simpa [one_add_one_eq_two, two_add_one_eq_three] using h0 3) (fun x => (hg x).1)
    (fun σ x => by simpa using (hg x).2 σ) σ (.e s i j)
  rw [he, StepCounts.signedDer_long D q β _ (ha σ)] at h1
  rwa [signedDer_congr (d' := flat β) (fun s p => by rw [ha, ha, add_zero, add_zero])
    (fun s p => by rw [hb, hb, add_zero, add_zero]) ht]

end Counts

variable {flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
  {half : Blocks n → ℤˣ → SlicedChord n (M * q) →
    FreeAlgebra Coefficient (SlicedChord n (M * q))}

/-- **A family of thin knots is thin**: the discs over the steps and over the resting half are
counted by the same integers for all blocks. -/
theorem IsThinFamily.exists_isThin (h : IsThinFamily flat half fun _ v => if v then -1 else 1)
    (hn : 2 ≤ n) (hM : 2 ≤ M) (hq : 3 ≤ q) :
    ∃ (D : StepCounts n) (N : ℤ), D.IsUnital N ∧ ∀ β : Blocks n, β.IsClosed M →
      ∃ X Y ξ η, IsThin D q β (coefficientUnit 2) (coefficientUnit 1)
        (∏ i, coefficientUnit i ^ β.loopClass i) (fun x => flat β x + half β 1 x + half β (-1) x)
        X Y ξ η := by
  have hM' : 0 < M := by omega
  have hq' : 2 ≤ q := by omega
  choose rank z x y hz hb using exists_short h hM' hq'
  choose F hF using exists_finish h.toIsFamilyLocal hM' hq'
  choose S hS using exists_start h.toIsFamilyLocal hM' hq'
  obtain ⟨N, hN⟩ := h.turn
  choose w hα hβ hδ hγ hw using
    exists_turn h.toHasFamilyWords h.toIsFamilyLocal (by positivity) hN
  let D : StepCounts n := ⟨z, F, S, fun b => w (if b then -1 else 1)⟩
  refine ⟨D, N, ⟨fun k g => ⟨rank k g, fun p => ⟨x k g p, y k g p, ?_⟩⟩, fun k g p hp =>
    ⟨x k g p, y k g p, ?_⟩, fun b => hα _, fun b => hβ _, fun b => hδ _, fun b => hγ _⟩, ?_⟩
  · exact Submodule.span_mono (fun _ hx => hx.2) (hz k g p)
  · have h1 := hz k g p
    rw [Submodule.span_eq_bot.2 fun a ha => absurd ha.1 (by tauto), Submodule.mem_bot] at h1
    exact sub_eq_zero.1 h1
  intro β hβ
  have ha (σ : ℤˣ) (s p) : half β σ (.a s p) = 0 := half_short h.toHasFamilyWords hβ σ not_false
  have hb' (σ : ℤˣ) (s p) : half β σ (.b s p) = 0 := half_short h.toHasFamilyWords hβ σ not_false
  have he := flat_e_eq h hM' hq' (D := D) (fun k g j u v => hF k g j u v)
    (fun k g i u v => hS k g i u v) hβ
  have hc (σ : ℤˣ) (s i j) : half β σ (.c s i j) ∈
      arc Coefficient ((if σ = 1 then opposite s else s) - 1) (M * q + 2) :=
    mem_arc_of_wordCount fun w a hw => (h.half_word β hβ σ _ w a hw).2.1
  have he' (σ : ℤˣ) (s i j) : half β σ (.e s i j) ∈
      arc Coefficient ((if σ = 1 then opposite s else s) - 1) (M * q + 3) :=
    mem_arc_of_wordCount fun w a hw => (h.half_word β hβ σ _ w a hw).2.1
  refine ⟨fun s i j => half β (-1) (.c s i j), fun s i j => half β 1 (.c s i j),
    fun s i j => half β (-1) (.e s i j), fun s i j => half β 1 (.e s i j), {
    isSemifree := h.isSemifree β hβ
    b_rest := fun s p hs => by
      rw [hb', hb', add_zero, add_zero, flat_b_rest h hM' hq' hβ hs]
    b := fun s p g hg => by
      rw [hb', hb', add_zero, add_zero]
      exact hb s.val g p β hβ s rfl hg
    c := fun s i j => by
      rw [flat_c h.toHasFamilyWords hβ, zero_add, add_comm]
    e := fun s i j => by
      rw [he, add_right_comm]
    X_mem := fun s i j => by simpa using hc (-1) s i j
    Y_mem := fun s i j => by simpa using hc 1 s i j
    ξ_mem := fun s i j => by simpa using he' (-1) s i j
    η_mem := fun s i j => by simpa using he' 1 s i j
    X_homog := fun s i j => mem_homog_of_wordCount fun w a hw =>
      Nat.succ.inj (h.half_word β hβ _ _ w a hw).2.2
    Y_homog := fun s i j => mem_homog_of_wordCount fun w a hw =>
      Nat.succ.inj (h.half_word β hβ _ _ w a hw).2.2
    ξ_homog := fun s i j => mem_homog_of_wordCount fun w a hw =>
      Nat.succ.inj (h.half_word β hβ _ _ w a hw).2.2
    η_homog := fun s i j => mem_homog_of_wordCount fun w a hw =>
      Nat.succ.inj (h.half_word β hβ _ _ w a hw).2.2
    flat_X := fun s => Matrix.ext fun i j => long_half h hn hβ he (-1) s i j (he' (-1) s i j)
    flat_Y := fun s => Matrix.ext fun i j => long_half h hn hβ he 1 s i j (he' 1 s i j)
    turn_X := Matrix.ext fun i j => ?_
    turn_Y := Matrix.ext fun i j => ?_ }⟩
  · have h1 := hw (-1) β hβ i j
    simp only [restSlice, turnClass] at h1
    change collapse Coefficient (half β (-1) (.c _ i j)) = _
    simpa [StepCounts.halfTurn, D, Fin.prod_univ_three] using h1
  · have h1 := hw 1 β hβ i j
    simp only [restSlice, turnClass] at h1
    change collapse Coefficient (half β 1 (.c _ i j)) = _
    simpa [StepCounts.halfTurn, D, Fin.prod_univ_three] using h1

end KnotContact.Thin

