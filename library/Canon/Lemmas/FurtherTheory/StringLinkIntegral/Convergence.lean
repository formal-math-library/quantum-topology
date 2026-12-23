/-
The convergence of the Kontsevich integral of a string link in Morse position.
-/
import Canon.Lemmas.Kontsevich.Milnor.Bridge
import Canon.Lemmas.Kontsevich.Milnor.FormBound
import Canon.Lemmas.Kontsevich.Milnor.IsolatedFeet
import Canon.Lemmas.Kontsevich.Milnor.StringPictureExists
import Canon.Lemmas.Kontsevich.Milnor.WordIntegrable

/-!
# Convergence of the Kontsevich integral of a Morse string link

For a string link in Morse position the Kontsevich integral takes none of its default values: at
regular levels there are finitely many horizontal chords, and the integral that gives the
coefficient of a chord diagram on the strands converges for every diagram that counts, one that
the deframing does not send to zero. A string picture that presents the string link turns the
integrand into a finite sum of the integrands of words, each of which is integrable.

## Main results

* `FurtherTheory.StringLinkIntegral.finite_isChord`: finitely many chords at a regular level.
* `FurtherTheory.StringLinkIntegral.integrableOn_pairings`: the coefficients converge.
-/

noncomputable section

namespace FurtherTheory.StringLinkIntegral

open Kontsevich Kontsevich.Milnor Kontsevich.Milnor.StringPicture Kontsevich.stringLinkIntegral
open MeasureTheory Set

variable {m : ℕ} {p : Fin m → ℝ} {T : TangleB m 0}

/-- The points of the top face from which the strands of a string link start are distinct. -/
theorem injective_ofReal_points (hT : T.IsStringLink p) :
    Function.Injective fun i => ((p i : ℝ) : ℂ) := by
  intro i j hij
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine (T.arc_injective i j 0 h0 0 h0 ?_).1
  rw [(hT.2 i).1, (hT.2 j).1, Complex.ofReal_injective hij]

/-- A string link in Morse position has finitely many horizontal chords at a regular level. -/
theorem finite_isChord (hT : T.IsStringLink p) (hM : T.IsMorse) {t : ℝ}
    (ht : IsRegularLevel T t) : {q | IsChord T t q}.Finite := by
  obtain ⟨M, hMT, hML⟩ := exists_stringPicture hT hM
  obtain ⟨a, b, hP⟩ := presents_iff.1 hMT
  refine (finite_range fun x : Fin M.c × Fin M.c =>
    (edgePoint M T a b x.1 t, edgePoint M T a b x.2 t)).subset fun q hq => ?_
  obtain ⟨e, f, -, -, -, h⟩ := hP.exists_edgePoint_of_isChord hML.strand_mono hML.strand_surj ht hq
  exact ⟨(e, f), h.symm⟩

/-- The decreasing sequences of regular levels of a string link in Morse position form a measurable
set. -/
theorem measurableSet_levels (hT : T.IsStringLink p) (hM : T.IsMorse) (d : ℕ) :
    MeasurableSet {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)} := by
  obtain ⟨M, hMT, hML⟩ := exists_stringPicture hT hM
  obtain ⟨a, b, hP⟩ := presents_iff.1 hMT
  exact hP.measurableSet_regular hML.strand_surj d

/-- **Convergence.** For a string link in Morse position the sum over the pairings with a given
chord diagram is an integrable function of the decreasing sequences of regular levels, unless the
deframing sends the diagram to zero. -/
theorem integrableOn_pairings (hT : T.IsStringLink p) (hM : T.IsMorse) {d : ℕ}
    {W : Fin m → List (Fin d × Bool)} (hW : deframed W ≠ 0) :
    IntegrableOn (fun τ : Fin d → ℝ =>
      ∑ᶠ P ∈ {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ) |
          (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
        ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j)))
      {τ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)} := by
  obtain ⟨M, hMT, hML⟩ := exists_stringPicture hT hM
  obtain ⟨a, b, hP⟩ := presents_iff.1 hMT
  obtain ⟨C, hC, hform⟩ := hML.exists_hasFormBound (injective_ofReal_points hT)
  have hS := hP.measurableSet_regular hML.strand_surj d
  have hB : ∀ w : Fin d → Fin M.c × Fin M.c, (∀ j, (w j).1 < (w j).2) → M.wordFeet w = W →
      IntegrableOn (M.wordIntegrand w) {τ | StrictAnti τ} volume := fun w hw hwW =>
    hML.integrableOn_wordIntegrand hC.le hform w hw
      (isGuarded_of_deframed_wordFeet_ne_zero (fun e he => hML.up_next e he)
        (fun j => (hw j).ne) (hwW.symm ▸ hW))
  have hsum := integrable_finsetSum Finset.univ fun w _ =>
    PresentsBy.integrableOn_ite_wordIntegrand (T := T) W hB w
  refine IntegrableOn.congr_fun hsum (fun τ hτ => ?_) hS
  exact (hP.finsum_pairings_eq_sum hML.strand_mono hML.strand_surj hτ.1 hτ.2 W).symm

end FurtherTheory.StringLinkIntegral

end
