/-
The series of the gaps above and below a level of a parenthesised diagram.
-/
import Canon.Kontsevich.Combinatorial.Associator
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.Kontsevich.Bracketed.GapMove
import Canon.Lemmas.StrandChord.Between

/-!
# The series of the gaps at the value of a level

The strands through the cut above a level lie among the strands `ι`, and the chords from them to one
more strand `s` are the letters of the series of the gaps.  The value of a move of brackets carries
the series of the gaps of the word below it to those of the word above it.  The value of a crossing
does so too for the gaps outside the crossing, and the series of the gap inside it changes like the
label of a region.

## Main definitions

* `Kontsevich.Bracketed.IsLetters`: the letters are the chords to one strand.
* `Kontsevich.Bracketed.cabledSeries`: the power series of a cabled element.

## Main results

* `Kontsevich.Bracketed.IsLetters.gap_move_mul`: the series of the gaps at a move of brackets.
* `Kontsevich.Bracketed.IsLetters.gap_crossing_mul`: the series of the gaps at a crossing.
-/

open Associator PowerSeries StrandChord
open NonAssocWord (substAt length_substAt length_mul length_coe)
open StrandChord.Diagram (chord)
open StrandChord.ChordAlgebra (of between)
open Kontsevich.Level.Shape (cabling)

noncomputable section

namespace Kontsevich.Bracketed

variable {k : Type*} [CommRing k] [Algebra ℚ k]
  {φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))} (hφ : IsDrinfeldAssociator (1 : k) φ)
  {ι : Type*} [DecidableEq ι] [Fintype ι] {w : ℕ} {f : ι → Option (Fin w)} {e : Fin w → ι} {s : ι}
  {a : ℕ → ChordAlgebra k ι}

/-- The letters `a` are the chords to the strand `s` from the strands `e p` at the places `p`, over
which `f` lies. -/
structure IsLetters (f : ι → Option (Fin w)) (e : Fin w → ι) (s : ι) (a : ℕ → ChordAlgebra k ι) :
    Prop where
  /-- The strand `s` lies over no place. -/
  star : f s = none
  /-- The strand over the place `p` is `e p`. -/
  eq_some : ∀ x p, f x = some p ↔ x = e p
  /-- The letters are chords to `s`. -/
  letter : ∀ p : Fin w, a p = of k ι (chord (e p) s)
  /-- There are no other letters. -/
  zero : ∀ p, w ≤ p → a p = 0

omit [Algebra ℚ k] [Fintype ι] in
/-- The sum of the letters of a word is that of the chords between its strands and `s`. -/
theorem IsLetters.letterSum_eq (h : IsLetters f e s a) {m n : ℕ} (hmn : m + n ≤ w) {T : Finset ι}
    (hT : ∀ x, x ∈ T ↔ ∃ p : Fin w, f x = some p ∧ m ≤ p ∧ p < m + n) :
    letterSum a m n = between k {s} T := by
  rw [between, Finset.sum_singleton, letterSum]
  refine Finset.sum_bij (fun q hq => e ⟨m + q, by have := Finset.mem_range.1 hq; omega⟩) ?_ ?_ ?_ ?_
  · intro q hq
    have := Finset.mem_range.1 hq
    exact (hT _).2 ⟨_, (h.eq_some _ _).2 rfl, by simp, by simpa⟩
  · intro q hq r hr hqr
    have := (h.eq_some _ _).2 hqr.symm
    rw [(h.eq_some _ _).2 rfl] at this
    simpa using this.symm
  · intro x hx
    obtain ⟨p, hp, h1, h2⟩ := (hT x).1 hx
    refine ⟨p - m, Finset.mem_range.2 (by omega), ?_⟩
    rw [(h.eq_some _ _).1 hp]
    congr 1
    ext
    simp [h1]
  · intro q hq
    rw [ChordAlgebra.of_chord_symm]
    exact h.letter ⟨m + q, _⟩

/-- The strands at the `n` places from `m` on. -/
def strandsAt (f : ι → Option (Fin w)) (m n : ℕ) : Finset ι :=
  Finset.univ.filter fun x => ∃ p : Fin w, f x = some p ∧ m ≤ p ∧ p < m + n

omit [DecidableEq ι] in
theorem mem_strandsAt {m n : ℕ} {x : ι} :
    x ∈ strandsAt f m n ↔ ∃ p : Fin w, f x = some p ∧ m ≤ p ∧ p < m + n := by
  simp [strandsAt]

omit [DecidableEq ι] in
theorem disjoint_strandsAt {m n m' n' : ℕ} (h : m + n ≤ m') :
    Disjoint (strandsAt f m n) (strandsAt f m' n') :=
  Finset.disjoint_left.2 fun x hx hx' => by
    obtain ⟨p, hp, h1, h2⟩ := mem_strandsAt.1 hx
    obtain ⟨p', hp', h1', h2'⟩ := mem_strandsAt.1 hx'
    rw [hp] at hp'
    cases hp'
    omega

/-- The strand `s` and the strands at the places of three consecutive words. -/
def cables (f : ι → Option (Fin w)) (s : ι) (i m n l : ℕ) : Fin 4 → Finset ι :=
  ![{s}, strandsAt f i m, strandsAt f (i + m) n, strandsAt f (i + (m + n)) l]

omit [DecidableEq ι] in
theorem pairwise_disjoint_cables (hs : f s = none) (i m n l : ℕ) :
    Pairwise fun j j' => Disjoint (cables f s i m n l j) (cables f s i m n l j') := by
  have h0 : ∀ a b, Disjoint {s} (strandsAt f a b) := fun a b => by
    rw [Finset.disjoint_singleton_left, mem_strandsAt]
    rintro ⟨p, hp, -⟩
    simp [hs] at hp
  have h1 : Disjoint (strandsAt f i m) (strandsAt f (i + m) n) := disjoint_strandsAt le_rfl
  have h2 : Disjoint (strandsAt f i m) (strandsAt f (i + (m + n)) l) :=
    disjoint_strandsAt (by omega)
  have h3 : Disjoint (strandsAt f (i + m) n) (strandsAt f (i + (m + n)) l) :=
    disjoint_strandsAt (by omega)
  intro j j' hj
  fin_cases j <;> fin_cases j' <;>
    first
      | exact absurd rfl hj
      | exact h0 _ _
      | exact (h0 _ _).symm
      | exact h1
      | exact h1.symm
      | exact h2
      | exact h2.symm
      | exact h3
      | exact h3.symm

/-- The value of the associator at the chords between three consecutive words. -/
def moveUnit (f : ι → Option (Fin w)) (i m n l : ℕ) : (PowerSeries (ChordAlgebra k ι))ˣ :=
  evalUnit hφ (between k (strandsAt f i m) (strandsAt f (i + m) n))
    (between k (strandsAt f (i + m) n) (strandsAt f (i + (m + n)) l))

/-- The series of the gaps of the words `P (Q R)` and `(P Q) R` at a leaf, the letters being chords
to one strand. -/
theorem IsLetters.semiconjBy_gap (h : IsLetters f e s a) {t : FreeMagma Unit} {i : ℕ}
    (hi : i < t.length) {P Q R : NonAssocWord Unit}
    (hw : i + (P.length + Q.length + R.length) ≤ w) (q : ℕ) :
    SemiconjBy (moveUnit hφ f i P.length Q.length R.length).val
      (gap φ a (substAt (P * Q * R) t i) q) (gap φ a (substAt (P * (Q * R)) t i) q) := by
  have hC := pairwise_disjoint_cables h.star i P.length Q.length R.length
  set C := cables f s i P.length Q.length R.length
  have h0 : s ∈ C 0 := Finset.mem_singleton_self s
  have hm : ∀ {m n p : ℕ} (hp : p < w), m ≤ p → p < m + n → e ⟨p, hp⟩ ∈ strandsAt f m n :=
    fun hp h1 h2 => mem_strandsAt.2 ⟨_, (h.eq_some _ _).2 rfl, h1, h2⟩
  -- a letter of one of the words
  have key : ∀ {j l m : Fin 4}, 0 ≠ j → 0 ≠ l → j ≠ l → 0 ≠ m → j ≠ m → l ≠ m → ∀ {p : ℕ}
      (hp : p < w), e ⟨p, hp⟩ ∈ C j →
        Commute (a p) (between k (C 0) (C l) + between k (C j) (C l)) ∧
          Commute (a p) (between k (C l) (C m)) := fun h1 h2 h3 h4 h5 h6 p hp hx => by
    rw [h.letter ⟨p, hp⟩, ChordAlgebra.of_chord_symm]
    exact ⟨ChordAlgebra.commute_chord_between_add hC h1 h2 h3 h0 hx,
      ChordAlgebra.commute_chord_between_of_disjoint hC h1 h6 h2 h4 h3 h5 h0 hx⟩
  refine semiconjBy_gap_substAt hφ (u := fun j j' => between k (C j) (C j'))
    (fun _ _ => ChordAlgebra.between_comm k _ _) (fun _ _ _ => ChordAlgebra.between_mul_add hC)
    (fun _ _ _ _ => ChordAlgebra.between_mul_comm hC) hi
    (h.letterSum_eq (by omega) fun x => mem_strandsAt).symm
    (h.letterSum_eq (by omega) fun x => mem_strandsAt).symm
    (h.letterSum_eq (by omega) fun x => mem_strandsAt).symm (fun p hp => ?_) (fun p hp => ?_)
    (fun p hp => ?_) (fun p hp => ?_) q
  · exact key (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
      (hm (by omega) (by omega) (by omega))
  · have hp' : i + (P.length + p) < w := by omega
    have hx : e ⟨_, hp'⟩ ∈ C 2 := hm hp' (by omega) (by omega)
    rw [ChordAlgebra.between_comm k (C 1) (C 2)]
    exact ⟨(key (l := 1) (m := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hp' hx).1, (key (l := 3) (m := 1) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp' hx).1⟩
  · have hp' : i + (P.length + Q.length + p) < w := by omega
    have hx : e ⟨_, hp'⟩ ∈ C 3 := hm hp' (by omega) (by omega)
    rw [ChordAlgebra.between_comm k (C 2) (C 3)]
    exact ⟨(key (l := 1) (m := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hp' hx).2, (key (l := 2) (m := 1) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp' hx).1⟩
  · rcases Nat.lt_or_ge p w with hp' | hp'
    · have hx : ∀ {m n}, p < m ∨ m + n ≤ p → e ⟨p, hp'⟩ ∉ strandsAt f m n := fun h1 h2 => by
        obtain ⟨p', h3, h4, h5⟩ := mem_strandsAt.1 h2
        rw [(h.eq_some _ _).2 rfl] at h3
        cases h3
        simp at h4 h5
        omega
      have hs : ∀ {m n}, s ∉ strandsAt f m n := fun h2 => by
        obtain ⟨p', h3, -⟩ := mem_strandsAt.1 h2
        simp [h.star] at h3
      rw [h.letter ⟨p, hp'⟩]
      have hne : e ⟨p, hp'⟩ ≠ s := fun h1 => by
        have := (h.eq_some _ _).2 h1.symm
        simp [h.star] at this
      have h1 : e ⟨p, hp'⟩ ∉ C 1 ∪ C 2 := by
        rw [Finset.mem_union, not_or]
        exact ⟨hx (by omega), hx (by omega)⟩
      have h2 : e ⟨p, hp'⟩ ∉ C 2 ∪ C 3 := by
        rw [Finset.mem_union, not_or]
        exact ⟨hx (by omega), hx (by omega)⟩
      have h3 : ∀ m n m' n', s ∉ strandsAt f m n ∪ strandsAt f m' n' := fun _ _ _ _ => by
        rw [Finset.mem_union, not_or]
        exact ⟨hs, hs⟩
      exact ⟨ChordAlgebra.commute_chord_between_of_notMem (hC (by decide)) hne h1 (h3 _ _ _ _),
        ChordAlgebra.commute_chord_between_of_notMem (hC (by decide)) hne h2 (h3 _ _ _ _)⟩
    · rw [h.zero p hp']
      exact ⟨Commute.zero_left _, Commute.zero_left _⟩

/-- The power series of a cabled element, as a homomorphism. -/
def cabledSeries {κ : Type*} [DecidableEq κ] (f : ι → Option κ) :
    CompletedChordAlgebra k κ →ₐ[k] PowerSeries (ChordAlgebra k ι) :=
  (Subalgebra.val _).comp (CompletedChordAlgebra.pull k f)

/-- The value of a crossing on strands over its own. -/
theorem IsLetters.cabledSeries_crossing {pos : Bool} {t : FreeMagma Unit} {i : ℕ}
    {hi : i < t.length} {f : ι → Option (Fin (Level.Shape.crossing pos t i (hi := hi)).width)} {e}
    (h : IsLetters f e s a) (Φ : CompletedChordAlgebra k (Fin 3))
    (h1 : i + 1 < (Level.Shape.crossing pos t i (hi := hi)).width) :
    cabledSeries f (Level.Shape.value Φ (.crossing pos t i (hi := hi))) =
      halfExp k (if pos then of k ι (chord (e ⟨i, by omega⟩) (e ⟨i + 1, h1⟩))
        else -of k ι (chord (e ⟨i, by omega⟩) (e ⟨i + 1, h1⟩))) := by
  have hr : Units.map (cabledSeries f).toMonoidHom (CompletedChordAlgebra.rMatrix k ⟨i, by omega⟩
      ⟨i + 1, h1⟩) = halfUnit k (of k ι (chord (e ⟨i, by omega⟩) (e ⟨i + 1, h1⟩))) := by
    refine Units.ext ?_
    have hf : ∀ p, Finset.univ.filter (fun x => f x = some p) = {e p} := fun p => by
      ext x
      simp [h.eq_some]
    refine (CompletedChordAlgebra.coe_pull k f _).trans ?_
    rw [CompletedChordAlgebra.coe_rMatrix, PowerSeries.map_halfExp,
      ChordAlgebra.pull_of_chord k f (by simp), hf, hf, Finset.sum_singleton, Finset.sum_singleton]
    rfl
  rw [Level.Shape.value, dif_pos h1]
  cases pos
  · exact congrArg Units.val ((map_inv _ _).trans (congrArg _ hr))
  · exact congrArg Units.val hr

/-- The value of a move of brackets on strands over its own. -/
theorem cabledSeries_move {rev : Bool} {t : FreeMagma Unit} {i : ℕ} {P Q R : FreeMagma Unit}
    {hi : i < t.length} {f : ι → Option (Fin (Level.Shape.move rev t i P Q R (hi := hi)).width)} :
    cabledSeries f (Level.Shape.value (associatorOfSeries k φ) (.move rev t i P Q R (hi := hi))) =
      (if rev then (moveUnit hφ f i P.length Q.length R.length)⁻¹
        else moveUnit hφ f i P.length Q.length R.length : (PowerSeries (ChordAlgebra k ι))ˣ) := by
  have hΦ := isAssociator_evalChords hφ
  let U : (CompletedChordAlgebra k (Fin 3))ˣ := ⟨_, _, hΦ.mul_permute, hΦ.permute_mul⟩
  set g : Fin (Level.Shape.move rev t i P Q R (hi := hi)).width → Option (Fin 3) :=
    cabling i P.length Q.length R.length with hg
  have hf : Finset.univ.filter (fun x => (f x).bind g = some 0) = strandsAt f i P.length ∧
      Finset.univ.filter (fun x => (f x).bind g = some 1) = strandsAt f (i + P.length) Q.length ∧
      Finset.univ.filter (fun x => (f x).bind g = some 2) =
        strandsAt f (i + (P.length + Q.length)) R.length := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · ext x
      rw [Finset.mem_filter, mem_strandsAt]
      rcases f x with _ | p
      · simp
      · simp only [Finset.mem_univ, true_and, Option.bind_some, Option.some.injEq, exists_eq_left',
          hg, cabling]
        split_ifs <;> simp <;> omega
  have hU : Units.map ((cabledSeries f).comp (CompletedChordAlgebra.pull k g)).toMonoidHom U =
      moveUnit hφ f i P.length Q.length R.length := by
    refine Units.ext ?_
    refine (CompletedChordAlgebra.coe_pull k f _).trans ?_
    refine (congrArg _ (coe_pull_evalChords g rfl rfl)).trans ?_
    rw [map_eval, ChordAlgebra.pull_pull, ChordAlgebra.pull_pull,
      ChordAlgebra.pull_of_chord k _ (by decide), ChordAlgebra.pull_of_chord k _ (by decide), hf.1,
      hf.2.1, hf.2.2]
    rfl
  cases rev
  · exact congrArg Units.val hU
  · exact (congrArg (fun X => cabledSeries f (CompletedChordAlgebra.pull k g X))
      (Ring.inverse_unit U)).trans (congrArg Units.val ((map_inv _ _).trans (congrArg _ hU)))

include hφ in
/-- **The series of the gaps at a move of brackets.** -/
theorem IsLetters.gap_move_mul {l : Level.Shape} {f : ι → Option (Fin l.width)} {e}
    (h : IsLetters f e s a) {rev : Bool} {t : FreeMagma Unit} {i : ℕ} {P Q R : FreeMagma Unit}
    {hi : i < t.length} (hl : l = .move rev t i P Q R (hi := hi)) (q : ℕ) :
    gap φ a l.above q * cabledSeries f (l.value (associatorOfSeries k φ)) =
      cabledSeries f (l.value (associatorOfSeries k φ)) * gap φ a l.below q := by
  subst hl
  have hw : i + (P.length + Q.length + R.length) ≤
      (Level.Shape.move rev t i P Q R (hi := hi)).width := by
    change _ ≤ (substAt (if rev then _ else _) t i).length
    have e1 := length_substAt (Level.Shape.leftWord P Q R) t i hi
    have e2 := length_substAt (Level.Shape.rightWord P Q R) t i hi
    have e3 : (Level.Shape.leftWord P Q R).length = P.length + Q.length + R.length := rfl
    have e4 : (Level.Shape.rightWord P Q R).length = P.length + (Q.length + R.length) := rfl
    split_ifs <;> omega
  have key := h.semiconjBy_gap hφ hi (P := P) (Q := Q) (R := R) hw q
  have hv := cabledSeries_move hφ (rev := rev) (P := P) (Q := Q) (R := R) (hi := hi) (f := f)
  cases rev
  · exact hv ▸ key.symm
  · exact hv ▸ (SemiconjBy.units_inv_symm_left key).symm

include hφ in
/-- **The series of the gaps at a crossing.**  Those outside the crossing keep their places, and the
gap inside it changes like the label of a region. -/
theorem IsLetters.gap_crossing_mul {l : Level.Shape} {f : ι → Option (Fin l.width)} {e}
    (h : IsLetters f e s a) {pos : Bool} {t : FreeMagma Unit} {i : ℕ} {hi : i < t.length}
    (hl : l = .crossing pos t i (hi := hi)) (Φ : CompletedChordAlgebra k (Fin 3))
    {a' : ℕ → ChordAlgebra k ι} (h0 : a' i = a (i + 1)) (h1 : a' (i + 1) = a i)
    (h2 : ∀ p, p ≠ i → p ≠ i + 1 → a' p = a p) :
    (∀ q ≠ i + 1, gap φ a l.above q * cabledSeries f (l.value Φ) =
        cabledSeries f (l.value Φ) * gap φ a' l.below q) ∧
      ∀ u : (PowerSeries (ChordAlgebra k ι))ˣ, u.val = gap φ a l.above (i + 1) →
        (if pos then gap φ a l.above i * ↑u⁻¹ * gap φ a l.above (i + 2)
          else gap φ a l.above (i + 2) * ↑u⁻¹ * gap φ a l.above i) * cabledSeries f (l.value Φ) =
        cabledSeries f (l.value Φ) * gap φ a' l.below (i + 1) := by
  subst hl
  have hw : i + 1 < (Level.Shape.crossing pos t i (hi := hi)).width := by
    have e1 := length_substAt Level.Shape.pair t i hi
    have e2 : Level.Shape.pair.length = 2 := rfl
    change _ < (substAt _ t i).length
    omega
  have hi' : i < (Level.Shape.crossing pos t i (hi := hi)).width := by omega
  obtain ⟨c, hc⟩ : ∃ c, c = of k ι (chord (e ⟨i, hi'⟩) (e ⟨i + 1, hw⟩)) := ⟨_, rfl⟩
  have he : ∀ p p', e p = e p' → p = p' := fun p p' hp =>
    Option.some.inj (((h.eq_some _ _).2 rfl).symm.trans ((h.eq_some _ _).2 hp))
  have hs : ∀ p, e p ≠ s := fun p hp => by
    have := (h.eq_some _ _).2 hp.symm
    simp [h.star] at this
  have hne : e ⟨i, hi'⟩ ≠ e ⟨i + 1, hw⟩ := fun hp => by simpa using he _ _ hp
  have a0 : a i = _ := h.letter ⟨i, hi'⟩
  have a1 : a (i + 1) = _ := h.letter ⟨i + 1, hw⟩
  have hco : ∀ p, p ≠ i → p ≠ i + 1 → Commute c (a p) := fun p hp hp' => by
    rcases Nat.lt_or_ge p (Level.Shape.crossing pos t i (hi := hi)).width with hpw | hpw
    · rw [hc, h.letter ⟨p, hpw⟩]
      exact ChordAlgebra.of_chord_mul_comm hne (hs _)
        (fun hq => hp (by simpa using (he _ _ hq).symm)) (hs _)
        (fun hq => hp' (by simpa using (he _ _ hq).symm)) (hs _)
    · rw [h.zero p hpw]
      exact Commute.zero_right _
  have hx : Commute (c + (a i + a (i + 1))) (a i) := by
    have := ChordAlgebra.commute_sum_chords k (hs ⟨i, hi'⟩) hne (hs ⟨i + 1, hw⟩).symm
    rwa [← hc, ChordAlgebra.of_chord_symm k s, ← a0, ← a1, add_comm _ c] at this
  have hy : Commute (c + (a i + a (i + 1))) (a (i + 1)) := by
    have := ChordAlgebra.commute_sum_chords k (hs ⟨i + 1, hw⟩) hne.symm (hs ⟨i, hi'⟩).symm
    rwa [ChordAlgebra.of_chord_symm k (e ⟨i + 1, hw⟩) (e ⟨i, hi'⟩), ← hc,
      ChordAlgebra.of_chord_symm k s, ← a0, ← a1, add_comm _ c, add_comm (a (i + 1))] at this
  have hcs : Commute c (a i + a (i + 1)) := by
    have := (hx.add_right hy).sub_left (Commute.refl (a i + a (i + 1)))
    rwa [add_sub_cancel_right] at this
  rw [h.cabledSeries_crossing Φ hw, ← hc]
  cases pos
  · exact ⟨fun q hq => gap_pair_mul_halfExp hφ hi h0 h1 h2 (fun p hp hp' => (hco p hp hp').neg_left)
      hcs.neg_left hq, fun u hu => (gap_pair_mid_mul_halfExp hφ hi h0 h1 h2 hco hx hy hu).2⟩
  · exact ⟨fun q hq => gap_pair_mul_halfExp hφ hi h0 h1 h2 hco hcs hq,
      fun u hu => (gap_pair_mid_mul_halfExp hφ hi h0 h1 h2 hco hx hy hu).1⟩

end Kontsevich.Bracketed
