/-
The holonomy of a slab of a picture is the series of the iterated integrals of its forms.
-/
import Canon.Lemmas.Kontsevich.Invariance.RegularSlab
import Canon.Lemmas.Kontsevich.Invariance.WordSlab
import Canon.Lemmas.Kontsevich.Plat.IterIntBound

/-!
# The holonomy of a slab of a picture

The part of a picture between two heights `b ≤ a` has the holonomy of the connection on the
interval `[b, a]` whose coefficients are the forms of the pairs of edges, extended by zero to
the heights at which one of the two edges does not live: the iterated integral of every word in
this part of the picture is the iterated integral from `b` to `a` of these functions.  This
holds for every picture whose forms are integrable on the slab; no regularity of a family and no
levels are needed.  When all edges live throughout the slab the functions are the forms
themselves.

Iterated integrals are multiplicative in the interval (Chen's formula), and the iterated
integral of one word of a picture splits at two levels into the iterated integrals above the
slab, in the slab and below it.

## Main results

* `Kontsevich.Plat.iterInt_eq_sum_mul`, `Kontsevich.Plat.wordSeries_iterInt_mul`: Chen's
  formula for iterated integrals of integrable functions, word by word and for the series.
* `Kontsevich.Invariance.Picture.holBetween`: the holonomy of the part of a picture between two
  heights.
* `Kontsevich.Plat.listIntegral_clip_eq_iterInt`, `Kontsevich.Plat.holBetween_eq_wordSeries`:
  the iterated integrals and the holonomy of the part of a picture between two heights.
* `Kontsevich.Plat.holBetween_eq_wordSeries_form`: the same when all edges live throughout the
  slab.
* `Kontsevich.Plat.wordIntegral_eq_sum_sum_clip`, `Kontsevich.Plat.listIntegral_eq_sum_sum`: the
  iterated integral of one word with integrable integrand, cut at two levels.  This does not
  need the other words to be integrable, so it applies to the words without isolated chords of
  the picture of a Morse link.
-/

open MeasureTheory Set KZAssociator

noncomputable section

namespace Kontsevich

namespace Plat

open Invariance

section Chen

variable {Q : Type*}

/-- **Chen's formula.**  For functions `g q` that are integrable on `[a, c]` and a height `b`
between `a` and `c`, the iterated integral of a word from `a` to a height `s` of `[b, c]` is the
sum, over the ways to cut the word in two, of the iterated integral of the first part from `b`
to `s` times the iterated integral of the second part from `a` to `b`. -/
theorem iterInt_eq_sum_mul {g : Q → ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hg : ∀ q, IntervalIntegrable (g q) volume a c) (l : List Q) :
    ∀ s ∈ Icc b c, iterInt g l s a =
      ∑ i ∈ Finset.range (l.length + 1), iterInt g (l.take i) s b * iterInt g (l.drop i) b a := by
  induction l with
  | nil =>
    intro s _
    simp [iterInt_nil]
  | cons q w ih =>
    intro s hs
    have hsub1 : uIcc a b ⊆ uIcc a c := by
      rw [uIcc_of_le hab, uIcc_of_le (hab.trans hbc)]
      exact Icc_subset_Icc_right hbc
    have hsub2 : uIcc b s ⊆ uIcc a c := by
      rw [uIcc_of_le hs.1, uIcc_of_le (hab.trans hbc)]
      exact Icc_subset_Icc hab hs.2
    have hI : IntervalIntegrable (fun t => g q t * iterInt g w t a) volume a c :=
      intervalIntegrable_iterInt_cons hg q w
    have hgbs : ∀ q, IntervalIntegrable (g q) volume b s := fun q => (hg q).mono_set hsub2
    rw [iterInt_cons, ← intervalIntegral.integral_add_adjacent_intervals (hI.mono_set hsub1)
      (hI.mono_set hsub2), List.length_cons, Finset.sum_range_succ']
    have h0 : iterInt g ((q :: w).take 0) s b * iterInt g ((q :: w).drop 0) b a =
        ∫ t in a..b, g q t * iterInt g w t a := by
      rw [List.take_zero, List.drop_zero, iterInt_nil, one_mul, iterInt_cons]
    have h1 : ∫ t in b..s, g q t * iterInt g w t a =
        ∑ i ∈ Finset.range (w.length + 1),
          iterInt g ((q :: w).take (i + 1)) s b * iterInt g ((q :: w).drop (i + 1)) b a := by
      have e1 : ∫ t in b..s, g q t * iterInt g w t a = ∫ t in b..s,
          ∑ i ∈ Finset.range (w.length + 1),
            g q t * iterInt g (w.take i) t b * iterInt g (w.drop i) b a := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hs.1] at ht
        show g q t * iterInt g w t a = _
        rw [ih t ⟨ht.1, ht.2.trans hs.2⟩, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
      rw [e1, intervalIntegral.integral_finsetSum fun i _ =>
        (intervalIntegrable_iterInt_cons hgbs q (w.take i)).mul_const _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_mul_const, List.take_succ_cons, List.drop_succ_cons,
        iterInt_cons]
    rw [h0, h1, add_comm]

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [Fintype Q]

/-- **The holonomy is multiplicative.**  For functions `g q` that are integrable on `[a, c]` and
a height `b` between `a` and `c`, the series of the iterated integrals from `a` to `c` is the
product of the series of the iterated integrals from `b` to `c` and the series of the iterated
integrals from `a` to `b`. -/
theorem wordSeries_iterInt_mul (τ : Q → 𝒜 1) {g : Q → ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hg : ∀ q, IntervalIntegrable (g q) volume a c) :
    (wordSeries τ fun l => iterInt g l c a) =
      (wordSeries τ fun l => iterInt g l c b) * wordSeries τ fun l => iterInt g l b a := by
  rw [wordSeries_mul_wordSeries]
  exact congrArg (wordSeries τ) (funext fun l =>
    iterInt_eq_sum_mul hab hbc hg l c ⟨hbc, le_rfl⟩)

end Chen

section Slab

variable (M : Picture)

/-- The holonomy of the part of a picture between the heights `b` and `a`. -/
def _root_.Kontsevich.Invariance.Picture.holBetween (a b : ℝ) :
    StrandChord.CompletedChordAlgebra ℂ (Fin M.c) :=
  ((M.clipBelow b).clipAbove a).hol

/-- The integrand of a word of a picture is integrable if the form of each letter is integrable
over the common heights of the two edges of the letter. -/
theorem integrable_wordIntegrand {m : ℕ} (w : Fin m → Fin M.c × Fin M.c)
    (h : ∀ j, IntegrableOn (M.form (w j)) {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t} volume) :
    Integrable (M.wordIntegrand w) volume := by
  have e : M.wordIntegrand w = fun τ => ∏ j,
      indicator {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t} (M.form (w j)) (τ j) :=
    funext (M.wordIntegrand_eq_prod_indicator w)
  rw [e]
  exact Integrable.fintype_prod fun j =>
    (integrable_indicator_iff (M.isOpen_alive _ _).measurableSet).2 (h j)

/-- An edge of the part of a picture between the heights `b` and `s` lives at the heights
between `b` and `s` at which it lives in the picture. -/
theorem alive_clip_iff (b s : ℝ) (e : Fin M.c) (t : ℝ) :
    ((M.clipBelow b).clipAbove s).Alive e t ↔ M.Alive e t ∧ b < t ∧ t < s := by
  show max (M.lo e) b < t ∧ t < min (M.hi e) s ↔ (M.lo e < t ∧ t < M.hi e) ∧ b < t ∧ t < s
  rw [max_lt_iff, lt_min_iff]
  tauto

/-- The common heights of two edges in the part of a picture between the heights `b` and `s`. -/
theorem setOf_alive_clip (b s : ℝ) (q : Fin M.c × Fin M.c) :
    {t | ((M.clipBelow b).clipAbove s).Alive q.1 t ∧ ((M.clipBelow b).clipAbove s).Alive q.2 t} =
      Ioo b s ∩ {t | M.Alive q.1 t ∧ M.Alive q.2 t} := by
  ext t
  simp only [alive_clip_iff, mem_ofPred_eq, mem_inter_iff, mem_Ioo]
  tauto

variable {M} {a b : ℝ} {g : Fin M.c × Fin M.c → ℝ → ℂ}

/-- The integrands of the words of the part of a picture between two heights are integrable, if
the forms of the picture, extended by zero to the heights at which one of the two edges does not
live, are integrable between the two heights. -/
theorem integrable_wordIntegrand_clip (hg : ∀ q, IntervalIntegrable (g q) volume b a)
    (h : ∀ q, ∀ t ∈ Ioo b a,
      g q t = indicator {t | M.Alive q.1 t ∧ M.Alive q.2 t} (M.form q) t)
    {s : ℝ} (hs : s ∈ Icc b a) {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) :
    Integrable (((M.clipBelow b).clipAbove s).wordIntegrand w) volume := by
  refine integrable_wordIntegrand ((M.clipBelow b).clipAbove s) w fun j => ?_
  rw [setOf_alive_clip]
  have hA : MeasurableSet {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t} :=
    (M.isOpen_alive _ _).measurableSet
  have h1 : IntegrableOn (g (w j)) (Ioo b s) volume :=
    (hg (w j)).1.mono_set fun t ht => ⟨ht.1, ht.2.le.trans hs.2⟩
  have h2 : IntegrableOn
      (indicator {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t} (M.form (w j))) (Ioo b s) volume :=
    h1.congr_fun (fun t ht => h (w j) t ⟨ht.1, ht.2.trans_le hs.2⟩) measurableSet_Ioo
  have h3 := (integrable_indicator_iff hA).1 h2
  rwa [IntegrableOn, Measure.restrict_restrict hA, inter_comm] at h3

/-- **The iterated integrals of a slab of a picture.**  Let `g q` be functions that are
integrable on `[b, a]` and coincide, between `b` and `a`, with the forms of the pairs `q` of
edges of a picture, extended by zero to the heights at which one of the two edges does not
live.  Then the iterated integral of a word in the part of the picture between the heights `b`
and `s`, for `s` in `[b, a]`, is the iterated integral of the word in the functions `g` from `b`
to `s`. -/
theorem listIntegral_clip_eq_iterInt (hg : ∀ q, IntervalIntegrable (g q) volume b a)
    (h : ∀ q, ∀ t ∈ Ioo b a,
      g q t = indicator {t | M.Alive q.1 t ∧ M.Alive q.2 t} (M.form q) t)
    (l : List (Fin M.c × Fin M.c)) :
    ∀ s ∈ Icc b a, ((M.clipBelow b).clipAbove s).listIntegral l = iterInt g l s b := by
  induction l with
  | nil => exact fun s _ => Picture.listIntegral_nil _
  | cons q l ih =>
    intro s hs
    have hint : IntegrableOn (((M.clipBelow b).clipAbove s).wordIntegrand (q :: l).get)
        {τ | StrictAnti τ} := (integrable_wordIntegrand_clip hg h hs _).integrableOn
    refine (Picture.listIntegral_cons ((M.clipBelow b).clipAbove s) q l hint).trans ?_
    rw [iterInt_cons, intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo,
      setOf_alive_clip, ← setIntegral_indicator (M.isOpen_alive _ _).measurableSet]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h1 : (((M.clipBelow b).clipAbove s).clipAbove t).listIntegral l = iterInt g l t b :=
      (Picture.listIntegral_clipAbove_clipAbove (M.clipBelow b) ht.2.le l).trans
        (ih t ⟨ht.1.le, ht.2.le.trans hs.2⟩)
    show indicator {t | M.Alive q.1 t ∧ M.Alive q.2 t} (fun t => M.form q t *
      (((M.clipBelow b).clipAbove s).clipAbove t).listIntegral l) t = g q t * iterInt g l t b
    rw [h q t ⟨ht.1, ht.2.trans_le hs.2⟩]
    by_cases hA : t ∈ {t | M.Alive q.1 t ∧ M.Alive q.2 t}
    · rw [indicator_of_mem hA, indicator_of_mem hA, h1]
    · rw [indicator_of_notMem hA, indicator_of_notMem hA, zero_mul]

/-- **The holonomy of a slab of a picture.**  Let `g q` be functions that are integrable on
`[b, a]` and coincide, between `b` and `a`, with the forms of the pairs `q` of edges of a
picture, extended by zero to the heights at which one of the two edges does not live.  Then the
holonomy of the part of the picture between the heights `b` and `a` is the series of the
iterated integrals of the functions `g` from `b` to `a`. -/
theorem holBetween_eq_wordSeries (hba : b ≤ a) (hg : ∀ q, IntervalIntegrable (g q) volume b a)
    (h : ∀ q, ∀ t ∈ Ioo b a,
      g q t = indicator {t | M.Alive q.1 t ∧ M.Alive q.2 t} (M.form q) t) :
    M.holBetween a b = wordSeries (chordLetter M.c) fun l => iterInt g l a b :=
  congrArg (wordSeries (chordLetter M.c))
    (funext fun l => listIntegral_clip_eq_iterInt hg h l a ⟨hba, le_rfl⟩)

/-- **The holonomy of a slab in which all edges live.**  If every edge of a picture lives at all
heights between `b` and `a` and the forms of the picture are integrable on `[b, a]`, then the
holonomy of the part of the picture between the heights `b` and `a` is the series of the
iterated integrals of the forms from `b` to `a`. -/
theorem holBetween_eq_wordSeries_form (hba : b ≤ a) (hlo : ∀ e, M.lo e ≤ b)
    (hhi : ∀ e, a ≤ M.hi e) (hg : ∀ q, IntervalIntegrable (M.form q) volume b a) :
    M.holBetween a b = wordSeries (chordLetter M.c) fun l => iterInt M.form l a b :=
  holBetween_eq_wordSeries hba hg fun q t ht => by
    have hA : ∀ e, M.Alive e t := fun e =>
      ⟨(hlo e).trans_lt ht.1, ht.2.trans_le (hhi e)⟩
    exact (indicator_of_mem (show t ∈ {t | M.Alive q.1 t ∧ M.Alive q.2 t} from
      ⟨hA _, hA _⟩) _).symm

end Slab

section Three

/-- A strictly decreasing sequence whose first `k` heights are above the level `a` and the
others below it, and whose first `k'` heights are above a level `b ≤ a` and the others below
it, has `k ≤ k'`, its first `k` heights above `a`, the next `k' - k` between `b` and `a` and the
others below `b`. -/
theorem mem_slabSet_of_mem_splitSet {m : ℕ} {a b : ℝ} (hba : b ≤ a) {k k' : Fin (m + 1)}
    {τ : Fin m → ℝ} (h1 : τ ∈ splitSet m a k) (h2 : τ ∈ splitSet m b k') :
    (k : ℕ) ≤ k' ∧ τ ∈ slabSet m b a k (k' - k) := by
  have hkk : (k : ℕ) ≤ k' := by
    by_contra hlt
    have hlt' : (k' : ℕ) < k := not_le.1 hlt
    have hm : (k' : ℕ) < m := lt_of_lt_of_le hlt' (Nat.lt_succ_iff.mp k.is_lt)
    have h3 := h1.2 ⟨k', hm⟩
    have h4 := h2.2 ⟨k', hm⟩
    rw [if_pos (show ((⟨k', hm⟩ : Fin m) : ℕ) < k from hlt')] at h3
    rw [if_neg (show ¬ ((⟨k', hm⟩ : Fin m) : ℕ) < k' from lt_irrefl _)] at h4
    exact absurd (h3.trans h4) (not_lt.2 hba)
  refine ⟨hkk, h1.1, fun j hj => ?_, fun j hj hj' => ?_, fun j hj => ?_⟩
  · have h3 := h1.2 j
    rwa [if_pos hj] at h3
  · have h3 := h1.2 j
    have h4 := h2.2 j
    rw [if_neg (not_lt.2 hj)] at h3
    rw [if_pos (show (j : ℕ) < k' by omega)] at h4
    exact ⟨h4, h3⟩
  · have h4 := h2.2 j
    rwa [if_neg (show ¬ (j : ℕ) < k' by omega)] at h4

/-- Almost every strictly decreasing sequence of heights whose first `k` heights are above the
level `a` and the others below it has, for some `l`, its next `l` heights between a level
`b ≤ a` and `a`, and the others below `b`. -/
theorem ae_eq_iUnion_slabSet (m : ℕ) {a b : ℝ} (hba : b ≤ a) (k : Fin (m + 1)) :
    splitSet m a k =ᵐ[volume] ⋃ l : Fin (m - k + 1), slabSet m b a k l := by
  have hsub : (⋃ l : Fin (m - k + 1), slabSet m b a k l) ⊆ splitSet m a k := by
    refine iUnion_subset fun l τ hτ => ⟨hτ.1, fun j => ?_⟩
    by_cases hj : (j : ℕ) < k
    · rw [if_pos hj]
      exact hτ.2.1 j hj
    · rw [if_neg hj]
      by_cases hj' : (j : ℕ) < k + l
      · exact (hτ.2.2.1 j (not_lt.1 hj) hj').2
      · exact lt_of_lt_of_le (hτ.2.2.2 j (not_lt.1 hj')) hba
  have hdiff : splitSet m a k \ (⋃ l : Fin (m - k + 1), slabSet m b a k l) ⊆
      {τ : Fin m → ℝ | StrictAnti τ} \ ⋃ k' : Fin (m + 1), splitSet m b k' := by
    rintro τ ⟨hτ, hnot⟩
    refine ⟨hτ.1, fun hmem => hnot ?_⟩
    obtain ⟨k', hk'⟩ := mem_iUnion.1 hmem
    obtain ⟨hkk, hslab⟩ := mem_slabSet_of_mem_splitSet hba hτ hk'
    have hlt : (k' : ℕ) - k < m - k + 1 := by
      have := k'.is_lt
      omega
    exact mem_iUnion.2 ⟨⟨k' - k, hlt⟩, hslab⟩
  exact ae_eq_set.2 ⟨measure_mono_null hdiff (ae_eq_set.1 (ae_eq_iUnion_splitSet m b)).1,
    by rw [sdiff_eq_empty.2 hsub, measure_empty]⟩

/-- Sequences with the same number of heights above the upper level and different numbers of
heights between the two levels are different. -/
theorem pairwise_disjoint_slabSet (m : ℕ) (a b : ℝ) (k : Fin (m + 1)) :
    Pairwise (Function.onFun Disjoint fun l : Fin (m - k + 1) => slabSet m b a k l) := by
  have key : ∀ l l' : Fin (m - k + 1), l < l' →
      Disjoint (slabSet m b a k l) (slabSet m b a k l') := by
    intro l l' hll'
    rw [Set.disjoint_left]
    rintro τ ⟨-, -, -, h1⟩ ⟨-, -, h2, -⟩
    have hll : (l : ℕ) < l' := hll'
    have hm : (k : ℕ) + l < m := by
      have := l'.is_lt
      omega
    have h3 := h1 ⟨k + l, hm⟩ le_rfl
    have h4 := (h2 ⟨k + l, hm⟩ (Nat.le_add_right _ _) (Nat.add_lt_add_left hll _)).1
    exact lt_asymm h3 h4
  intro l l' hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key l l' h
  · exact (key l' l h).symm

variable (M : Picture)

/-- **Splitting at two levels.**  If the integrand of a word is integrable over the strictly
decreasing sequences of heights, then, for levels `b ≤ a`, the iterated integral of the word is
the sum, over the numbers `k` of letters above `a` and `l` of letters between `b` and `a`, of
the product of the iterated integrals of the first `k` letters in the part of the picture above
`a`, of the next `l` letters in the part between `b` and `a`, and of the other letters in the
part below `b`.  No integrability of the parts of the word is needed. -/
theorem wordIntegral_eq_sum_sum_clip {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) {a b : ℝ}
    (hba : b ≤ a)
    (hint : IntegrableOn (M.wordIntegrand w) {τ : Fin m → ℝ | StrictAnti τ} volume) :
    M.wordIntegral w = ∑ k : Fin (m + 1), ∑ l : Fin (m - k + 1),
      (M.clipBelow a).wordIntegral (wordTake w k) *
        ((M.clipBelow b).clipAbove a).wordIntegral (wordTake (wordDrop w k) l) *
        (M.clipAbove b).wordIntegral (wordDrop (wordDrop w k) l) :=
  calc M.wordIntegral w = ∫ τ in ⋃ k : Fin (m + 1), splitSet m a k, M.wordIntegrand w τ :=
        setIntegral_congr_set (ae_eq_iUnion_splitSet m a)
    _ = ∑ k : Fin (m + 1), ∫ τ in splitSet m a k, M.wordIntegrand w τ :=
        integral_iUnion_fintype (fun k => measurableSet_splitSet m a k)
          (pairwise_disjoint_splitSet m a) fun _ => hint.mono_set fun _ hτ => hτ.1
    _ = ∑ k : Fin (m + 1), ∑ l : Fin (m - k + 1),
          ∫ τ in slabSet m b a k l, M.wordIntegrand w τ :=
        Finset.sum_congr rfl fun k _ =>
          (setIntegral_congr_set (ae_eq_iUnion_slabSet m hba k)).trans
            (integral_iUnion_fintype (fun l => measurableSet_slabSet m b a k l)
              (pairwise_disjoint_slabSet m a b k) fun _ => hint.mono_set fun _ hτ => hτ.1)
    _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
        M.setIntegral_slabSet w hba k l

/-- **Splitting at two levels, for lists.**  If the integrand of a word is integrable over the
strictly decreasing sequences of heights, then, for levels `b ≤ a`, the iterated integral of the
word is the sum, over the ways to cut the word in three, of the product of the iterated
integrals of the first part in the part of the picture above `a`, of the second part in the part
between `b` and `a`, and of the third part in the part below `b`. -/
theorem listIntegral_eq_sum_sum (l : List (Fin M.c × Fin M.c)) {a b : ℝ} (hba : b ≤ a)
    (hl : IntegrableOn (M.wordIntegrand l.get) {τ | StrictAnti τ}) :
    M.listIntegral l = ∑ i ∈ Finset.range (l.length + 1),
      ∑ j ∈ Finset.range (l.length - i + 1),
        (M.clipBelow a).listIntegral (l.take i) *
          ((M.clipBelow b).clipAbove a).listIntegral ((l.drop i).take j) *
          (M.clipAbove b).listIntegral ((l.drop i).drop j) := by
  rw [Picture.listIntegral, wordIntegral_eq_sum_sum_clip M l.get hba hl, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have t1 : List.ofFn (wordTake l.get k) = l.take k := by
    rw [ofFn_wordTake, List.ofFn_get]
  have t2 : List.ofFn (wordTake (wordDrop l.get k) j) = (l.drop k).take j := by
    rw [ofFn_wordTake, ofFn_wordDrop, List.ofFn_get]
  have t3 : List.ofFn (wordDrop (wordDrop l.get k) j) = (l.drop k).drop j := by
    rw [ofFn_wordDrop, ofFn_wordDrop, List.ofFn_get]
  have e1 := ((M.clipBelow a).wordIntegral_eq_listIntegral (wordTake l.get k)).trans
    (congrArg (M.clipBelow a).listIntegral t1)
  have e2 := (((M.clipBelow b).clipAbove a).wordIntegral_eq_listIntegral
    (wordTake (wordDrop l.get k) j)).trans
      (congrArg ((M.clipBelow b).clipAbove a).listIntegral t2)
  have e3 := ((M.clipAbove b).wordIntegral_eq_listIntegral
    (wordDrop (wordDrop l.get k) j)).trans (congrArg (M.clipAbove b).listIntegral t3)
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) e1 e2) e3

end Three

end Plat

end Kontsevich

end
