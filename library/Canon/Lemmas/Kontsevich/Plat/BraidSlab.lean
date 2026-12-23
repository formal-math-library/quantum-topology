/-
The holonomy of the slab of a braid word in hierarchical position.
-/
import Canon.Lemmas.Kontsevich.Plat.Dilate
import Canon.Lemmas.Kontsevich.Plat.HierEstimates
import Canon.Lemmas.Kontsevich.Plat.LetterSlide
import Canon.Lemmas.Kontsevich.Plat.PictureSlab
import Canon.Lemmas.Kontsevich.Plat.SlabODE
import Canon.Lemmas.Kontsevich.Plat.WordAsymptotic
import Canon.Lemmas.Kontsevich.Plat.WordPathLetter

/-!
# The holonomy of the slab of a braid word

The holonomy of a slab is multiplicative in the heights.  This file cuts the slab of a braid
word, performed between the heights `-1` and `1`, into the windows of its letters and the window
of a letter into its three thirds, a slide, a half turn and a slide back.  For the hierarchical
parameters of scale `ε` the holonomies of the thirds are known up to negligible families; they
combine to the model of the letter and the letters to the model of the word between the
regularising factors, that is, to the braid representation of the Knizhnik–Zamolodchikov
associator between the regularising factors.

## Main definitions

* `Kontsevich.Plat.letterLevel`: the level of the top of the window of a letter.

## Main results

* `Kontsevich.Plat.wordSeries_iterInt_eq_list_prod`: the series of the iterated integrals over
  a chain of levels is the product of the series of the slabs between consecutive levels.
* `Kontsevich.Plat.intervalIntegrable_form_of_wordPath`: the forms of a picture that follows
  the path of a word are integrable.
* `Kontsevich.Plat.asympEq_slabHol_letter`: the holonomy of the window of a letter.
* `Kontsevich.Plat.asympEq_slabHol_wordPath_hier`: the holonomy of the slab of a word.
* `Kontsevich.Plat.asympEq_dilate_holBetween_braidRep`: the holonomy between the heights `-1`
  and `1` of pictures that follow the path of a word in hierarchical position, in terms of the
  braid representation.
-/

open scoped ContDiff

open MeasureTheory Set Filter Topology KZAssociator
open StrandChord StrandChord.ChordAlgebra StrandChord.CompletedChordAlgebra

noncomputable section

namespace Kontsevich

namespace Plat

open Invariance Braid

section Chen

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {Q : Type*} [Fintype Q]

/-- **The holonomy over a chain of levels.**  For levels `h 0 ≥ h 1 ≥ ⋯ ≥ h n` and functions
that are integrable between `h n` and `h 0`, the series of the iterated integrals from `h n` to
`h 0` is the product of the series of the iterated integrals from `h (i + 1)` to `h i`, the
highest slab first. -/
theorem wordSeries_iterInt_eq_list_prod (τ : Q → 𝒜 1) {g : Q → ℝ → ℂ} (h : ℕ → ℝ) (n : ℕ)
    (hh : ∀ i < n, h (i + 1) ≤ h i) (hg : ∀ q, IntervalIntegrable (g q) volume (h n) (h 0)) :
    (wordSeries τ fun l => iterInt g l (h 0) (h n)) =
      ((List.range n).map fun i => wordSeries τ fun l => iterInt g l (h i) (h (i + 1))).prod := by
  induction n with
  | zero => rw [List.range_zero, List.map_nil, List.prod_nil, wordSeries_iterInt_self]
  | succ n ih =>
    have hanti : ∀ i ≤ n, h n ≤ h i := by
      intro i hi
      induction hi using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ k hk ihk => exact ihk.trans (hh k (by omega))
    have h1 : h (n + 1) ≤ h n := hh n (Nat.lt_succ_self n)
    have h2 : h n ≤ h 0 := hanti 0 (Nat.zero_le n)
    have hg' : ∀ q, IntervalIntegrable (g q) volume (h n) (h 0) := fun q =>
      (hg q).mono_set (by
        rw [uIcc_of_le h2, uIcc_of_le (h1.trans h2)]
        exact Icc_subset_Icc_left h1)
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ← ih (fun i hi => hh i (by omega)) hg']
    exact wordSeries_iterInt_mul τ h1 h2 hg

/-- **The holonomy of a slab cut at two heights.**  For heights `a ≤ b ≤ c ≤ d` and functions
that are integrable between `a` and `d`, the series of the iterated integrals from `a` to `d` is
the product of the series of the three slabs, the highest first. -/
theorem wordSeries_iterInt_eq_mul_mul (τ : Q → 𝒜 1) {g : Q → ℝ → ℂ} {a b c d : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hg : ∀ q, IntervalIntegrable (g q) volume a d) :
    (wordSeries τ fun l => iterInt g l d a) =
      (wordSeries τ fun l => iterInt g l d c) * (wordSeries τ fun l => iterInt g l c b) *
        wordSeries τ fun l => iterInt g l b a := by
  have hg' : ∀ q, IntervalIntegrable (g q) volume b d := fun q =>
    (hg q).mono_set (by
      rw [uIcc_of_le (hbc.trans hcd), uIcc_of_le (hab.trans (hbc.trans hcd))]
      exact Icc_subset_Icc_left hab)
  rw [wordSeries_iterInt_mul τ hab (hbc.trans hcd) hg, wordSeries_iterInt_mul τ hbc hcd hg']

/-- The series of the iterated integrals of functions that vanish between the two heights
is `1`. -/
theorem wordSeries_iterInt_eq_one_of_forall_eq_zero (τ : Q → 𝒜 1) {g : Q → ℝ → ℂ} {a b : ℝ}
    (hab : b ≤ a) (hg : ∀ q, ∀ t ∈ Ioo b a, g q t = 0) :
    (wordSeries τ fun l => iterInt g l a b) = 1 := by
  rw [← wordSeries_unitCoeff τ]
  refine congrArg _ (funext fun l => ?_)
  rcases l with _ | ⟨q, l⟩
  · rfl
  · rw [iterInt_cons, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℂ))
        (fun s hs => by rw [hg q s hs, zero_mul]), integral_zero]
    rfl

end Chen

section Path

variable {N : ℕ}

/-- The forms of a picture whose edges follow the path of a word with admissible parameters
between the heights `-1` and `1` are integrable between these heights. -/
theorem intervalIntegrable_form_of_wordPath (up : Fin N → Bool) (lo hi : Fin N → ℝ)
    (pos : Fin N → ℝ → ℂ) {x : Fin N → ℝ} {δ : Fin (N - 1) → ℝ} (hx : IsAdmissible x δ)
    (W : List (Fin (N - 1) × Bool))
    (hpos : ∀ e, ∀ t ∈ Ioo (-1 : ℝ) 1, pos e t = wordPath x δ W e t) (q : Fin N × Fin N) :
    IntervalIntegrable (Picture.form ⟨N, up, lo, hi, pos⟩ q) volume (-1) 1 := by
  have hsm : ∀ j : Fin N, ContDiff ℝ ∞ fun t : ℝ => wordPath x δ W j t := fun j =>
    contDiff_wordPath (X := fun _ : ℝ => x) (D := fun _ : ℝ => δ) (S := fun t : ℝ => t)
      contDiff_const contDiff_const contDiff_id W j
  set G : ℝ → ℂ := fun t =>
    (deriv (wordPath x δ W q.1) t - deriv (wordPath x δ W q.2) t) /
      (wordPath x δ W q.1 t - wordPath x δ W q.2 t) with hG
  have hGc : Continuous G := by
    by_cases hq : q.1 = q.2
    · have : G = fun _ => 0 := funext fun t => by rw [hG]; simp only [hq, sub_self, div_zero]
      rw [this]
      exact continuous_const
    · refine Continuous.div (((hsm q.1).continuous_deriv (by norm_num)).sub
        ((hsm q.2).continuous_deriv (by norm_num))) ((hsm q.1).continuous.sub (hsm q.2).continuous)
        fun t h0 => hq (hx.wordPath_injective W t (sub_eq_zero.1 h0))
  have heq : ∀ t ∈ Ioo (-1 : ℝ) 1, Picture.form ⟨N, up, lo, hi, pos⟩ q t = G t := by
    intro t ht
    have hd : ∀ e : Fin N, deriv (pos e) t = deriv (wordPath x δ W e) t := fun e =>
      Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hpos e s hs)
    show (deriv (pos q.1) t - deriv (pos q.2) t) / (pos q.1 t - pos q.2 t) = G t
    rw [hd, hd, hpos _ t ht, hpos _ t ht]
  refine (hGc.intervalIntegrable (-1) 1).congr_uIoo fun t ht => ?_
  rw [uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  exact (heq t ht).symm

/-- The permutation of the strands of the letters of a word from the letter number `i` on is
the permutation of the later letters after the transposition of the two places of the letter
number `i`. -/
theorem strandPerm_drop (W : List (Fin (N - 1) × Bool)) {i : ℕ} (hi : i < W.length) :
    strandPerm (W.drop i) = strandPerm (W.drop (i + 1)) * BraidGroup.adjSwap N W[i].1 := by
  rw [List.drop_eq_getElem_cons hi, strandPerm_cons]

end Path

section Levels

/-- The level of the top of the window of the letter number `i` of a word of `ℓ` letters
performed between the heights `-1` and `1`. -/
def letterLevel (ℓ i : ℕ) : ℝ := 1 - 2 * i / ℓ

/-- The top of the first window is the height `1`. -/
theorem letterLevel_zero (ℓ : ℕ) : letterLevel ℓ 0 = 1 := by
  simp [letterLevel]

/-- The bottom of the last window is the height `-1`. -/
theorem letterLevel_self {ℓ : ℕ} (hℓ : 0 < ℓ) : letterLevel ℓ ℓ = -1 := by
  have h : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  rw [letterLevel, mul_div_assoc, div_self h]
  norm_num

/-- The height of a window. -/
theorem letterLevel_sub_succ {ℓ : ℕ} (hℓ : 0 < ℓ) (i : ℕ) :
    letterLevel ℓ i - letterLevel ℓ (i + 1) = 2 / ℓ := by
  have h : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  rw [letterLevel, letterLevel]
  push_cast
  field_simp
  ring

/-- The levels of the windows decrease. -/
theorem letterLevel_succ_lt {ℓ : ℕ} (hℓ : 0 < ℓ) (i : ℕ) :
    letterLevel ℓ (i + 1) < letterLevel ℓ i := by
  have h := letterLevel_sub_succ hℓ i
  have h2 : (0 : ℝ) < 2 / ℓ := div_pos two_pos (Nat.cast_pos.2 hℓ)
  linarith

/-- The levels of the windows lie between the heights `-1` and `1`. -/
theorem letterLevel_mem_Icc {ℓ i : ℕ} (hi : i ≤ ℓ) : letterLevel ℓ i ∈ Icc (-1 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [letterLevel]
  · have h : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
    have h1 : (i : ℝ) ≤ ℓ := Nat.cast_le.2 hi
    have h2 : (0 : ℝ) ≤ 2 * i / ℓ := div_nonneg (by positivity) h.le
    have h3 : 2 * (i : ℝ) / ℓ ≤ 2 := by
      rw [div_le_iff₀ h]
      linarith
    rw [letterLevel]
    exact ⟨by linarith, by linarith⟩

/-- The depth of a height in the window of a letter, from the levels of the window. -/
theorem letterLevel_sub_div {ℓ : ℕ} (hℓ : 0 < ℓ) (i : ℕ) (t : ℝ) :
    (letterLevel ℓ i - t) / (letterLevel ℓ i - letterLevel ℓ (i + 1)) = letterDepth ℓ i t := by
  have h : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  rw [letterLevel_sub_succ hℓ, letterLevel, letterDepth]
  field_simp
  ring

end Levels

section Hier

variable {N : ℕ}

/-- The complex logarithm of `2 ε ^ 2` is a tempered function of `ε`. -/
theorem complex_log_two_mul_sq_mem_tempered :
    (fun ε : ℝ => Complex.log (2 * (ε : ℂ) ^ 2)) ∈ tempered := by
  have e : (fun ε : ℝ => Complex.log (2 * (ε : ℂ) ^ 2)) =
      fun ε : ℝ => Complex.log ((2 * ε ^ 2 : ℝ) : ℂ) := funext fun ε => by push_cast; rfl
  rw [e]
  exact log_two_mul_sq_mem_tempered

/-- **The holonomy of the window of a letter in hierarchical position.**  If, between the
heights `t₀ < t₁`, the edges of the pictures of a family follow the move of the letter `a` with
the hierarchical parameters of scale `ε`, the edge `σ k` from the place that the letter
exchanges with the place `k`, then the holonomy of the slab between `t₀` and `t₁`, for the chords
scaled by `1 / (2 π i)`, is asymptotically equal to the model of the letter between the
exponentials of `log ε` times the sums `C_p` above and below the letter. -/
theorem asympEq_slabHol_letter (up : Fin N → Bool) (lo hi : Fin N → ℝ → ℝ)
    (pos : Fin N → ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin N)) (a : Fin (N - 1) × Bool) {t₀ t₁ : ℝ}
    (ht : t₀ < t₁)
    (hpos : ∀ᶠ ε in 𝓝[>] 0, ∀ k : Fin N, ∀ t ∈ Ioo t₀ t₁,
      pos (σ k) ε t = letterMove (hierBase N ε) (hierRadius N ε) a (BraidGroup.adjSwap N a.1 k)
        ((t₁ - t) / (t₁ - t₀)))
    (hint : ∀ᶠ ε in 𝓝[>] 0, ∀ q,
      IntervalIntegrable ((PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q) volume t₀ t₁) :
    AsympEq (degreePart ℂ (Fin N))
      (slabHol (fun q => kzScalar • chordLetter N q)
        (fun q ε => (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q) (fun _ => t₁)
        (fun _ => t₀))
      fun ε => expS (edgeChordSum (σ * BraidGroup.adjSwap N a.1) (lowerPlace a.1))
          (Real.log ε : ℂ) * letterModel σ a.1 a.2 *
        expS (edgeChordSum σ (lowerPlace a.1)) (-(Real.log ε : ℂ)) := by
  have h₁ := asympEq_slabHol_letter_slide_up up lo hi pos σ a ht
    (hpos.mono fun ε h k t ht' => h k t ⟨ht'.1, by linarith [ht'.2]⟩)
  have h₂ := asympEq_slabHol_letter_turn up lo hi pos σ a ht
    (hpos.mono fun ε h k t ht' => h k t ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
  have h₃ := asympEq_slabHol_letter_slide_down up lo hi pos σ a ht
    (hpos.mono fun ε h k t ht' => h k t ⟨by linarith [ht'.1], ht'.2⟩)
  have key := asympEq_letter (edgeChordSum σ (lowerPlace a.1))
    (edgeChordSum (σ * BraidGroup.adjSwap N a.1) (lowerPlace a.1)) (edgePairChord σ a.1)
    (if a.2 then (Real.pi : ℂ) * Complex.I else -((Real.pi : ℂ) * Complex.I))
    (u := fun ε => (ε : ℂ)) (v := fun ε => 2 * (ε : ℂ) ^ 2) log_id_mem_tempered
    complex_log_two_mul_sq_mem_tempered h₁ h₂ h₃
  have hChen : slabHol (fun q => kzScalar • chordLetter N q)
      (fun q ε => (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q) (fun _ => t₁)
      (fun _ => t₀) =ᶠ[𝓝[>] 0] fun ε =>
      slabHol (fun q => kzScalar • chordLetter N q)
          (fun q ε => (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q) (fun _ => t₁)
          (fun _ => t₁ - (t₁ - t₀) / 3) ε *
        slabHol (fun q => kzScalar • chordLetter N q)
          (fun q ε => (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q)
          (fun _ => t₁ - (t₁ - t₀) / 3) (fun _ => t₀ + (t₁ - t₀) / 3) ε *
        slabHol (fun q => kzScalar • chordLetter N q)
          (fun q ε => (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q)
          (fun _ => t₀ + (t₁ - t₀) / 3) (fun _ => t₀) ε := by
    filter_upwards [hint] with ε hε
    exact wordSeries_iterInt_eq_mul_mul _ (by linarith) (by linarith) (by linarith) hε
  refine (AsympEq.of_eventuallyEq hChen).trans (key.trans (AsympEq.of_eventuallyEq ?_))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← Complex.ofReal_log (le_of_lt hε)]
  rfl

/-- **The holonomy of the slab of a braid word in hierarchical position.**  If, between the
heights `-1` and `1`, the edges of the pictures of a family follow the path of the word `W`
with the hierarchical parameters of scale `ε`, then the holonomy of the slab between these
heights, for the chords scaled by `1 / (2 π i)`, is asymptotically equal to the model of the
word between the regularising factors of the placements above and below the word. -/
theorem asympEq_slabHol_wordPath_hier (up : Fin N → Bool) (lo hi : Fin N → ℝ → ℝ)
    (pos : Fin N → ℝ → ℝ → ℂ) (W : List (Fin (N - 1) × Bool))
    (hpos : ∀ᶠ ε in 𝓝[>] 0, ∀ e : Fin N, ∀ t ∈ Ioo (-1 : ℝ) 1,
      pos e ε t = wordPath (hierBase N ε) (hierRadius N ε) W e t) :
    AsympEq (degreePart ℂ (Fin N))
      (slabHol (fun q => kzScalar • chordLetter N q)
        (fun q ε => (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q) (fun _ => 1)
        (fun _ => -1))
      fun ε => expS (regGen (strandPerm W)) (Real.log ε : ℂ) * wordModel W *
        expS (regGen 1) (-(Real.log ε : ℂ)) := by
  have hint : ∀ᶠ ε in 𝓝[>] 0, ∀ q,
      IntervalIntegrable ((PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q) volume (-1) 1 := by
    filter_upwards [hpos, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε hε2
    exact fun q => intervalIntegrable_form_of_wordPath up (fun e => lo e ε) (fun e => hi e ε)
      (fun e => pos e ε) (isAdmissible_hier hε2.1 hε2.2) W hε q
  have hChen : slabHol (fun q => kzScalar • chordLetter N q)
      (fun q ε => (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q) (fun _ => 1)
      (fun _ => -1) =ᶠ[𝓝[>] 0] fun ε => ((List.range W.length).map fun i =>
        slabHol (fun q => kzScalar • chordLetter N q)
          (fun q ε => (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q)
          (fun _ => letterLevel W.length i) (fun _ => letterLevel W.length (i + 1)) ε).prod := by
    rcases Nat.eq_zero_or_pos W.length with h0 | hℓ
    · filter_upwards [hpos] with ε hε
      rw [h0, List.range_zero, List.map_nil, List.prod_nil]
      refine wordSeries_iterInt_eq_one_of_forall_eq_zero _ (by norm_num) fun q t ht => ?_
      have hW : W = [] := List.length_eq_zero_iff.1 h0
      have hd : ∀ e : Fin N, deriv (pos e ε) t = 0 := fun e => by
        have : pos e ε =ᶠ[𝓝 t] fun _ => wordPath (hierBase N ε) (hierRadius N ε) W e t := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          rw [hε e s hs, hW]
          rfl
        rw [this.deriv_eq, deriv_const]
      show (deriv (pos q.1 ε) t - deriv (pos q.2 ε) t) / _ = 0
      rw [hd, hd, sub_zero, zero_div]
    · filter_upwards [hint] with ε hε
      have key := wordSeries_iterInt_eq_list_prod (fun q => kzScalar • chordLetter N q)
        (g := fun q => (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q)
        (letterLevel W.length) W.length (fun i _ => (letterLevel_succ_lt hℓ i).le)
        (by rw [letterLevel_self hℓ, letterLevel_zero]; exact hε)
      rw [letterLevel_zero, letterLevel_self hℓ] at key
      exact key
  refine (AsympEq.of_eventuallyEq hChen).trans (asympEq_wordModel W _ fun i hiW => ?_)
  have hℓ : 0 < W.length := lt_of_le_of_lt (Nat.zero_le i) hiW
  have hlt := letterLevel_succ_lt hℓ i
  have hmem : Icc (letterLevel W.length (i + 1)) (letterLevel W.length i) ⊆ Icc (-1 : ℝ) 1 :=
    Icc_subset_Icc (letterLevel_mem_Icc (Nat.succ_le_of_lt hiW)).1
      (letterLevel_mem_Icc hiW.le).2
  have hletter := asympEq_slabHol_letter up lo hi pos (strandPerm (W.drop (i + 1))) W[i] hlt
    (by
      filter_upwards [hpos] with ε hε k t ht
      have hden : 0 < letterLevel W.length i - letterLevel W.length (i + 1) := sub_pos.2 hlt
      have h0 : 0 ≤ (letterLevel W.length i - t) /
          (letterLevel W.length i - letterLevel W.length (i + 1)) :=
        div_nonneg (by linarith [ht.2]) hden.le
      have h1 : (letterLevel W.length i - t) /
          (letterLevel W.length i - letterLevel W.length (i + 1)) ≤ 1 :=
        (div_le_one hden).2 (by linarith [ht.1])
      have htI : t ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_lt (hmem ⟨le_rfl, hlt.le⟩).1 ht.1,
          lt_of_lt_of_le ht.2 (hmem ⟨hlt.le, le_rfl⟩).2⟩
      rw [letterLevel_sub_div hℓ] at h0 h1 ⊢
      rw [hε _ t htI]
      exact wordPath_eq_letterMove _ _ W hiW k h0 h1)
    (by
      filter_upwards [hint] with ε hε q
      refine (hε q).mono_set ?_
      rw [uIcc_of_le hlt.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact hmem)
  rw [← strandPerm_drop W hiW] at hletter
  exact hletter

/-- **The holonomy of the slab of a braid word and the braid representation.**  If, between
the heights `-1` and `1`, the edges of the pictures of a family follow the path of the word `W`
with the hierarchical parameters of scale `ε`, then the holonomy of the slab between these
heights, for the chords scaled by `1 / (2 π i)`, is asymptotically equal to the element on the
edges got from `D(ε) * X * τ(D(ε)⁻¹)`, where `X` is the part in the completed algebra of the
braid representation of the Knizhnik–Zamolodchikov associator on the braid of the word, `τ` is
the permutation of the braid and `D(ε)` is the regularising factor of the places at `log ε`. -/
theorem asympEq_slabHol_wordPath_braidRep (h : IsAssociator ℂ kzAssociator)
    (up : Fin N → Bool) (lo hi : Fin N → ℝ → ℝ) (pos : Fin N → ℝ → ℝ → ℂ)
    (W : List (Fin (N - 1) × Bool))
    (hpos : ∀ᶠ ε in 𝓝[>] 0, ∀ e : Fin N, ∀ t ∈ Ioo (-1 : ℝ) 1,
      pos e ε t = wordPath (hierBase N ε) (hierRadius N ε) W e t) :
    AsympEq (degreePart ℂ (Fin N))
      (slabHol (fun q => kzScalar • chordLetter N q)
        (fun q ε => (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q) (fun _ => 1)
        (fun _ => -1))
      fun ε => CompletedChordAlgebra.pull ℂ
        (fun e => some (BraidGroup.toPerm N (BraidGroup.mk N (FreeGroup.mk W)) e))
        (expS (regGen (1 : Equiv.Perm (Fin N))) (Real.log ε : ℂ) *
          (braidRep h N (BraidGroup.mk N (FreeGroup.mk W))).left.val *
          permute ℂ (BraidGroup.toPerm N (BraidGroup.mk N (FreeGroup.mk W)))
            (expS (regGen (1 : Equiv.Perm (Fin N))) (-(Real.log ε : ℂ)))) := by
  have e := asympEq_slabHol_wordPath_hier up lo hi pos W hpos
  simp only [regularised_wordModel_eq h W] at e
  exact e

/-- **The holonomy of the braid slab of pictures in hierarchical position.**  Let all the edges
of the pictures of a family live between the heights `-1` and `1` and follow there the path of
the word `W` with the hierarchical parameters of scale `ε`.  Then the holonomy of the pictures
between these heights, dilated by `1 / (2 π i)`, is asymptotically equal to the element on the
edges got from `D(ε) * X * τ(D(ε)⁻¹)`, where `X` is the part in the completed algebra of the
braid representation of the Knizhnik–Zamolodchikov associator on the braid of the word, `τ` is
the permutation of the braid and `D(ε)` is the regularising factor of the places at `log ε`. -/
theorem asympEq_dilate_holBetween_braidRep (h : IsAssociator ℂ kzAssociator)
    (up : Fin N → Bool) (lo hi : Fin N → ℝ → ℝ) (pos : Fin N → ℝ → ℝ → ℂ)
    (W : List (Fin (N - 1) × Bool))
    (hlo : ∀ᶠ ε in 𝓝[>] 0, ∀ e, lo e ε ≤ -1) (hhi : ∀ᶠ ε in 𝓝[>] 0, ∀ e, 1 ≤ hi e ε)
    (hpos : ∀ᶠ ε in 𝓝[>] 0, ∀ e : Fin N, ∀ t ∈ Ioo (-1 : ℝ) 1,
      pos e ε t = wordPath (hierBase N ε) (hierRadius N ε) W e t) :
    AsympEq (degreePart ℂ (Fin N))
      (fun ε => dilate (degreePart ℂ (Fin N)) (2 * (Real.pi : ℂ) * Complex.I)⁻¹
        (PictureFamily.holBetween ⟨N, up, lo, hi, pos⟩ ε 1 (-1)))
      fun ε => CompletedChordAlgebra.pull ℂ
        (fun e => some (BraidGroup.toPerm N (BraidGroup.mk N (FreeGroup.mk W)) e))
        (expS (regGen (1 : Equiv.Perm (Fin N))) (Real.log ε : ℂ) *
          (braidRep h N (BraidGroup.mk N (FreeGroup.mk W))).left.val *
          permute ℂ (BraidGroup.toPerm N (BraidGroup.mk N (FreeGroup.mk W)))
            (expS (regGen (1 : Equiv.Perm (Fin N))) (-(Real.log ε : ℂ)))) := by
  refine (AsympEq.of_eventuallyEq ?_).trans
    (asympEq_slabHol_wordPath_braidRep h up lo hi pos W hpos)
  filter_upwards [hlo, hhi, hpos, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with ε h1 h2 h3 hε
  have hint := fun q => intervalIntegrable_form_of_wordPath up (fun e => lo e ε)
    (fun e => hi e ε) (fun e => pos e ε) (isAdmissible_hier hε.1 hε.2) W h3 q
  have key := holBetween_eq_wordSeries_form (M := PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε)
    (by norm_num : (-1 : ℝ) ≤ 1) h1 h2 hint
  show dilate _ _ ((PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).holBetween 1 (-1)) = _
  rw [key, dilate_wordSeries]
  rfl

end Hier

end Plat

end Kontsevich

end
