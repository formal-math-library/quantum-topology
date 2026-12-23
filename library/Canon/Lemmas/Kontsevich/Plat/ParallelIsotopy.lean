/-
The plat of a closed braid is isotopic to the plat of the word path of its plat word.
-/
import Canon.Lemmas.Kontsevich.Plat.DatumLink
import Canon.Lemmas.Kontsevich.Plat.ParallelSegment
import Canon.Lemmas.Kontsevich.Plat.PassesBelow

/-!
# From the parallel datum to the word datum

The closed braid of a word `w` on `n` strands, with its axis laid down, is the plat of the
parallel datum `Kontsevich.Plat.parallelDatum w` with the linear clock.  This file carries it,
through plat data, to the plat of the word path of the plat word of the reversed word,
`Kontsevich.Plat.wordDatum x δ (platWord w.reverse)`, for any admissible parameters, in two
steps:

* the parallel datum moves along a segment to the word datum with its ascending strands shifted
  to the negative and its descending strands shifted to the positive imaginary side
  (`Datum.segmentFamily`);
* the shift is removed (`Datum.shiftFamily`): in the word path of a plat word the ascending
  strands pass below the descending ones.

Each step is a smooth family of plat data, so the Morse links presented by its two ends are
isotopic.

## Main statements

* `Kontsevich.Plat.DatumFamily.isotopicB_of_eq`: Morse links presented by the two ends of a
  smooth family of plat data, plats at all times, are isotopic.
* `Kontsevich.Plat.isPlat_shift_wordDatum_platWord`: the shifted word datum of a plat word.
* `Kontsevich.Plat.isotopicB_of_presents_parallelDatum_wordDatum`: a Morse link presented by the
  parallel datum of `w` is isotopic to every Morse link presented by the word datum of the plat
  word of the reversed word.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Plat

open Braid LinkInvariance StrandChord.Plat

variable {n k : ℕ}

/-- Morse links presented by the pictures of the two ends `D` and `D'` of a family of plat data
are isotopic, when the data are plats at all times and their configurations, tip heights and
strands are smooth in the time. -/
theorem DatumFamily.isotopicB_of_eq (F : DatumFamily n) (hF : ∀ u, (F.datum u).IsPlat)
    (hx : ∀ j, ContDiff ℝ ∞ (F.x j)) (hH : ∀ s, ContDiff ℝ ∞ (F.H s))
    (hZ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => F.Z j p.1 p.2) {f : Fin k → Fin n}
    {g : Fin n → Fin k} (hf : IsBase F.τ f g) {D D' : Datum n} (h0 : F.datum 0 = D)
    (h1 : F.datum 1 = D') {L L' : Link3 k} (hL : (D.picture f g).Presents L)
    (hL' : (D'.picture f g).Presents L') (hM : L.IsMorse) (hM' : L'.IsMorse) :
    L.IsotopicB L' := by
  subst h0 h1
  exact F.isotopicB isOpen_univ (Set.subset_univ _) (fun u _ => hF u)
    (fun j => (hx j).contDiffOn) (fun s => (hH s).contDiffOn) (fun j => (hZ j).contDiffOn) hf
    hL hL' hM hM'

variable {x : Fin (2 * n) → ℝ} {δ : Fin (2 * n - 1) → ℝ}

/-- The pairs of places of a word datum with admissible parameters are ordered by their real
parts. -/
theorem IsAdmissible.wordDatum_x_re_lt (h : IsAdmissible x δ)
    (W : List (Fin (2 * n - 1) × Bool)) {p q : Fin (2 * n)} (hpq : slot p < slot q) :
    ((wordDatum x δ W).x p).re < ((wordDatum x δ W).x q).re := by
  change ((x p : ℝ) : ℂ).re < ((x q : ℝ) : ℂ).re
  rw [Complex.ofReal_re, Complex.ofReal_re]
  have h2 : (p : ℕ) / 2 < (q : ℕ) / 2 := hpq
  exact h.strictMono (Fin.lt_def.2 (by omega))

/-- **The shifted word datum of a plat word.** The word datum of a plat word with admissible
parameters, with its ascending strands shifted by `-c i` and its descending strands by `c i`,
`c ≥ 0`, is a plat datum: where an ascending and a descending strand of the word path have the
same real part, the ascending one is already below. -/
theorem isPlat_shift_wordDatum_platWord (h : IsAdmissible x δ) (v : List (Fin (n - 1) × Bool))
    {c : ℝ} (hc : 0 ≤ c) : ((wordDatum x δ (platWord v)).shift c).IsPlat :=
  (isPlat_wordDatum h (toPerm_platWord_mod_two v)).shift hc
    (fun _ _ hpq => h.wordDatum_x_re_lt _ hpq)
    fun t _ _ hj hj' hre => h.wordPath_platWord_im_lt v hj hj' t hre

/-- **From the closed braid to the word path.** Let `w` be a braid word on `n` strands and
`(x, δ)` admissible parameters on `2n` places.  Every Morse link presented by the picture of the
parallel datum of `w` with the linear clock is isotopic to every Morse link presented by the
picture of the word datum of the plat word of the reversed word, for the same base pairs. -/
theorem isotopicB_of_presents_parallelDatum_wordDatum (h : IsAdmissible x δ)
    (w : List (Fin (n - 1) × Bool)) {f : Fin k → Fin n} {g : Fin n → Fin k}
    (hf : IsBase (evenPerm (strandPerm w)) f g) {L L' : Link3 k} (hL : L.IsMorse)
    (hL' : L'.IsMorse)
    (hP : ((parallelDatum w (linearClock w.length)).picture f g).Presents L)
    (hP' : ((wordDatum x δ (platWord w.reverse)).picture f g).Presents L') :
    L.IsotopicB L' := by
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  -- the parallel datum, the word datum and its shift
  set D₁ : Datum n := parallelDatum w (linearClock w.length) with hD₁def
  set D₃ : Datum n := wordDatum x δ (platWord w.reverse) with hD₃def
  set c : ℝ := ∑ p, δ p + 1 with hcdef
  have hδc : ∀ p, δ p < c := fun p => by
    have := Finset.single_le_sum (fun q _ => (h.pos q).le) (Finset.mem_univ p)
    rw [hcdef]
    linarith
  have hc0 : 0 ≤ c := by
    have := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => (h.pos q).le
    rw [hcdef]
    linarith
  have hD₁ : D₁.IsPlat :=
    isPlat_parallelDatum w (contDiff_linearClock _) (fun _ ht => linearClock_nonpos _ ht)
      fun _ ht => le_linearClock _ ht
  have hD₃ : D₃.IsPlat := isPlat_wordDatum h (toPerm_platWord_mod_two w.reverse)
  have hshift : ∀ {a : ℝ}, 0 ≤ a → (D₃.shift a).IsPlat := fun ha =>
    isPlat_shift_wordDatum_platWord h w.reverse ha
  have hτ : D₃.τ = evenPerm (strandPerm w) := toPerm_platWord_reverse w
  have hf₃ : IsBase D₃.τ f g := hτ ▸ hf
  -- a Morse link of the shifted word datum
  obtain ⟨L₂, hM₂, hP₂, -⟩ := (D₃.shift c).exists_link (hshift hc0) (f := f) (g := g) hf₃
  -- the segment from the parallel datum to the shifted word datum
  have step₂ : L.IsotopicB L₂ :=
    (D₁.segmentFamily (D₃.shift c)).isotopicB_of_eq
      (fun u => hD₁.segment (hshift hc0) hτ (fun _ _ hpq => parallelDatum_x_re_lt w _ hpq)
        (fun p q hpq => by
          change (D₃.x p + Datum.shiftVec c p).re < (D₃.x q + Datum.shiftVec c q).re
          rw [Complex.add_re, Complex.add_re, Datum.shiftVec_re, Datum.shiftVec_re, add_zero,
            add_zero]
          exact h.wordDatum_x_re_lt _ hpq)
        (fun t j j' hjj a b ha hb hab =>
          h.parallelDatum_sub_shift_wordDatum_ne w hδc t j j' hjj a b ha hb hab) u)
      (fun j => D₁.contDiff_segmentFamily_x _ j) (fun s => D₁.contDiff_segmentFamily_H _ s)
      (fun j => hD₁.contDiff_segmentFamily_Z (hshift hc0) j) hf
      (D₁.segmentFamily_datum_zero _) (D₁.segmentFamily_datum_one hτ) hP hP₂ hL hM₂
  -- the shift is removed
  have step₃ : L₂.IsotopicB L' := by
    have hcu : ContDiff ℝ ∞ fun u : ℝ => c * (1 - Real.smoothTransition u) :=
      contDiff_const.mul (contDiff_const.sub hT)
    refine (D₃.shiftFamily fun u => c * (1 - Real.smoothTransition u)).isotopicB_of_eq
      (fun u => hshift (mul_nonneg hc0 (sub_nonneg.2 (Real.smoothTransition.le_one u))))
      (fun j => D₃.contDiff_shiftFamily_x hcu j) (fun _ => contDiff_const)
      (fun j => hD₃.contDiff_shiftFamily_Z hcu j) hf₃ ?_ ?_ hP₂ hP' hM₂ hL'
    · rw [Datum.shiftFamily_datum, Real.smoothTransition.zero, sub_zero, mul_one]
    · rw [Datum.shiftFamily_datum, Real.smoothTransition.one, sub_self, mul_zero,
        Datum.shift_zero]
  exact step₂.trans step₃

end Plat

end Kontsevich

end
