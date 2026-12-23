/-
The holonomy of a picture in the completed algebra of chord diagrams on its edges.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordSplit
import Canon.Lemmas.Kontsevich.Invariance.WordBound
import Canon.Lemmas.Kontsevich.Invariance.WordSeries
import Canon.Lemmas.Kontsevich.Invariance.FormsFlat

/-!
# The holonomy of a picture

The iterated integrals of the words of a picture are the coefficients of a series in the
completed algebra of chord diagrams on the edges of the picture: the holonomy of the
Knizhnik–Zamolodchikov connection along the heights.  Splitting the heights at a level writes
the holonomy as the product of the holonomy of the part of the picture above the level and the
holonomy of the part below.

## Main definitions

* `Picture.listIntegral`: the iterated integral of a word given as a list.
* `Picture.hol`, `Picture.holAbove`, `Picture.holBelow`: the holonomy of a picture and of its
  parts above and below a level.
* `PictureFamily.hol`, `PictureFamily.holAbove`, `PictureFamily.holBelow`,
  `PictureFamily.holBetween`: the same for the pictures of a family.

## Main results

* `Picture.listIntegral_split`: splitting the integral of a word at a level.
* `Picture.hol_eq_holAbove_mul_holBelow`: the holonomy is the product of the holonomies above
  and below a level.
* `Picture.hol_eq_one_of_hi_le_lo`: a picture without heights has holonomy `1`.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Invariance

namespace Picture

variable (M : Picture)

/-- The iterated integral of a word given as a list of pairs of edges. -/
def listIntegral (l : List (Fin M.c × Fin M.c)) : ℂ :=
  M.wordIntegral l.get

/-- Two words of equal lengths that have the same letters, read through the identification of
their index sets, have the same iterated integral. -/
theorem wordIntegral_congr_cast {m n : ℕ} (h : m = n) (w : Fin m → Fin M.c × Fin M.c)
    (w' : Fin n → Fin M.c × Fin M.c) (hw : ∀ i, w i = w' (Fin.cast h i)) :
    M.wordIntegral w = M.wordIntegral w' := by
  subst h
  exact congrArg M.wordIntegral (funext hw)

/-- The iterated integral of a word is the iterated integral of the list of its letters. -/
theorem wordIntegral_eq_listIntegral {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) :
    M.wordIntegral w = M.listIntegral (List.ofFn w) :=
  (M.wordIntegral_congr_cast (List.length_ofFn (f := w)) _ w fun i => List.get_ofFn w i).symm

/-- The integrand of a word of the part of a picture above a level is the integrand of the word
of the picture at the sequences of heights above the level, and zero at the other sequences. -/
theorem wordIntegrand_clipBelow_eq_indicator {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (a : ℝ) :
    (M.clipBelow a).wordIntegrand w =
      indicator {τ : Fin m → ℝ | ∀ j, a < τ j} (M.wordIntegrand w) := by
  classical
  funext τ
  have hal : ∀ e t, (M.clipBelow a).Alive e t ↔ M.Alive e t ∧ a < t := fun e t => by
    simp only [Alive, clipBelow, max_lt_iff]
    tauto
  by_cases hτ : ∀ j, a < τ j
  · rw [indicator_of_mem (by exact hτ)]
    unfold wordIntegrand
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [hal, hτ j, and_true]
    rfl
  · rw [indicator_of_notMem (by exact hτ)]
    obtain ⟨j, hj⟩ := not_forall.1 hτ
    unfold wordIntegrand
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [hal, hj, and_false, if_false]

/-- The integrand of a word of the part of a picture below a level is the integrand of the word
of the picture at the sequences of heights below the level, and zero at the other sequences. -/
theorem wordIntegrand_clipAbove_eq_indicator {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (a : ℝ) :
    (M.clipAbove a).wordIntegrand w =
      indicator {τ : Fin m → ℝ | ∀ j, τ j < a} (M.wordIntegrand w) := by
  classical
  funext τ
  have hal : ∀ e t, (M.clipAbove a).Alive e t ↔ M.Alive e t ∧ t < a := fun e t => by
    simp only [Alive, clipAbove, lt_min_iff]
    tauto
  by_cases hτ : ∀ j, τ j < a
  · rw [indicator_of_mem (by exact hτ)]
    unfold wordIntegrand
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [hal, hτ j, and_true]
    rfl
  · rw [indicator_of_notMem (by exact hτ)]
    obtain ⟨j, hj⟩ := not_forall.1 hτ
    unfold wordIntegrand
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [hal, hj, and_false, if_false]

/-- The integrand of a word of the part of a picture above a level is integrable wherever the
integrand of the word of the picture is. -/
theorem integrableOn_wordIntegrand_clipBelow {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (a : ℝ)
    {s : Set (Fin m → ℝ)} (hs : MeasurableSet s) (h : IntegrableOn (M.wordIntegrand w) s) :
    IntegrableOn ((M.clipBelow a).wordIntegrand w) s := by
  have ht : MeasurableSet {τ : Fin m → ℝ | ∀ j, a < τ j} := by
    have : {τ : Fin m → ℝ | ∀ j, a < τ j} = ⋂ j, (fun τ : Fin m → ℝ => τ j) ⁻¹' Ioi a := by
      ext τ; simp
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_Ioi.preimage (measurable_pi_apply j)
  rw [← integrable_indicator_iff hs] at h ⊢
  rw [wordIntegrand_clipBelow_eq_indicator, indicator_indicator, inter_comm, ← indicator_indicator]
  exact h.indicator ht

/-- The integrand of a word of the part of a picture below a level is integrable wherever the
integrand of the word of the picture is. -/
theorem integrableOn_wordIntegrand_clipAbove {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (a : ℝ)
    {s : Set (Fin m → ℝ)} (hs : MeasurableSet s) (h : IntegrableOn (M.wordIntegrand w) s) :
    IntegrableOn ((M.clipAbove a).wordIntegrand w) s := by
  have ht : MeasurableSet {τ : Fin m → ℝ | ∀ j, τ j < a} := by
    have : {τ : Fin m → ℝ | ∀ j, τ j < a} = ⋂ j, (fun τ : Fin m → ℝ => τ j) ⁻¹' Iio a := by
      ext τ; simp
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_Iio.preimage (measurable_pi_apply j)
  rw [← integrable_indicator_iff hs] at h ⊢
  rw [wordIntegrand_clipAbove_eq_indicator, indicator_indicator, inter_comm, ← indicator_indicator]
  exact h.indicator ht

/-- Splitting at a level, for lists: the iterated integral of a word with an integrable
integrand is the sum, over the ways to cut the word in two, of the integral of the first part
over the heights above the level `a` times the integral of the second part over the heights
below. -/
theorem listIntegral_split (l : List (Fin M.c × Fin M.c)) (a : ℝ)
    (hl : IntegrableOn (M.wordIntegrand l.get) {τ | StrictAnti τ}) :
    M.listIntegral l = ∑ i ∈ Finset.range (l.length + 1),
      (M.clipBelow a).listIntegral (l.take i) * (M.clipAbove a).listIntegral (l.drop i) := by
  rw [listIntegral, M.wordIntegral_eq_sum_clip l.get a hl, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) ≤ l.length := Nat.lt_succ_iff.mp k.is_lt
  have e1 : (l.take k).length = k := List.length_take_of_le hk
  have e2 : (l.drop k).length = l.length - k := List.length_drop
  have h1 : ∀ i, (l.take k).get i = wordTake l.get k (Fin.cast e1 i) := fun i => by
    simp [wordTake, List.getElem_take]
  have h2 : ∀ i, (l.drop k).get i = wordDrop l.get k (Fin.cast e2 i) := fun i => by
    simp [wordDrop, List.getElem_drop]
  exact congrArg₂ (· * ·) ((M.clipBelow a).wordIntegral_congr_cast e1 _ _ h1).symm
    ((M.clipAbove a).wordIntegral_congr_cast e2 _ _ h2).symm

/-- The iterated integral of a nonempty word of a picture without heights vanishes. -/
theorem listIntegral_eq_zero_of_hi_le_lo (h : ∀ e, M.hi e ≤ M.lo e) (q : Fin M.c × Fin M.c)
    (l : List (Fin M.c × Fin M.c)) : M.listIntegral (q :: l) = 0 :=
  M.wordIntegral_eq_zero_of_forall_not_alive _ ⟨0, Nat.succ_pos _⟩ fun _ ht =>
    absurd (ht.1.1.trans ht.1.2) (not_lt.2 (h _))

/-- The iterated integral of the empty word is `1`. -/
theorem listIntegral_nil : M.listIntegral [] = 1 := by
  unfold listIntegral wordIntegral wordIntegrand
  have h1 : {τ : Fin ([] : List (Fin M.c × Fin M.c)).length → ℝ | StrictAnti τ} = univ :=
    eq_univ_of_forall fun τ i => i.elim0
  rw [h1, Measure.restrict_univ]
  simp [Measure.real, volume_pi]

/-- The holonomy of a picture: the series in the completed algebra of chord diagrams on the
edges whose term of degree `m` is the sum, over the words of `m` pairs `e < f` of edges, of the
iterated integral of the word times the product of the chords of its pairs. -/
def hol : StrandChord.CompletedChordAlgebra ℂ (Fin M.c) :=
  wordSeries (chordLetter M.c) M.listIntegral

/-- The holonomy of the part of a picture above the level `b`. -/
def holAbove (b : ℝ) : StrandChord.CompletedChordAlgebra ℂ (Fin M.c) :=
  (M.clipBelow b).hol

/-- The holonomy of the part of a picture below the level `a`. -/
def holBelow (a : ℝ) : StrandChord.CompletedChordAlgebra ℂ (Fin M.c) :=
  (M.clipAbove a).hol

/-- The holonomy of a picture all of whose words have integrable integrands is the holonomy of
its part above a level times the holonomy of its part below. -/
theorem hol_eq_holAbove_mul_holBelow (a : ℝ)
    (hM : ∀ l : List (Fin M.c × Fin M.c),
      IntegrableOn (M.wordIntegrand l.get) {τ | StrictAnti τ}) :
    M.hol = M.holAbove a * M.holBelow a := by
  exact (congrArg (wordSeries (chordLetter M.c))
    (funext fun l => M.listIntegral_split l a (hM l))).trans
      (wordSeries_mul_wordSeries (chordLetter M.c) (M.clipBelow a).listIntegral
        (M.clipAbove a).listIntegral).symm

/-- The holonomy of a picture without heights is `1`. -/
theorem hol_eq_one_of_hi_le_lo (h : ∀ e, M.hi e ≤ M.lo e) : M.hol = 1 := by
  rw [hol, ← wordSeries_unitCoeff (chordLetter M.c)]
  refine congrArg _ (funext fun l => ?_)
  cases l with
  | nil => exact M.listIntegral_nil
  | cons q l => exact M.listIntegral_eq_zero_of_hi_le_lo h q l

end Picture

namespace PictureFamily

variable (Q : PictureFamily)

/-- The holonomy of the picture of the family at the parameter `ξ`. -/
def hol (ξ : ℝ) : StrandChord.CompletedChordAlgebra ℂ (Fin Q.c) :=
  (Q.pic ξ).hol

/-- The holonomy of the part above the level `b` of the picture at the parameter `ξ`. -/
def holAbove (ξ b : ℝ) : StrandChord.CompletedChordAlgebra ℂ (Fin Q.c) :=
  ((Q.pic ξ).clipBelow b).hol

/-- The holonomy of the part below the level `a` of the picture at the parameter `ξ`. -/
def holBelow (ξ a : ℝ) : StrandChord.CompletedChordAlgebra ℂ (Fin Q.c) :=
  ((Q.pic ξ).clipAbove a).hol

/-- The holonomy of the part between the levels `b` and `a` of the picture at the parameter
`ξ`. -/
def holBetween (ξ a b : ℝ) : StrandChord.CompletedChordAlgebra ℂ (Fin Q.c) :=
  (((Q.pic ξ).clipBelow b).clipAbove a).hol

end PictureFamily

end Invariance

end Kontsevich

end
