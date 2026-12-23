/-
The picture of a Morse string link cut off near the ends of its edges: its forms are integrable,
and its edges end as those of the picture.
-/
import Canon.Lemmas.Kontsevich.Milnor.BoundedForms
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Config
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# The cut-off picture of a Morse string link

The form of a pair of edges of a string picture, put equal to zero outside the common heights of
the two edges, is an integrable function of the height as soon as the forms of the picture are
continuous and bounded on the common heights (`StringPicture.HasBoundedForms`).  This holds for
the picture of a Morse string link cut off near the ends of its edges, and it is the analytic
hypothesis of the hierarchy of the Kontsevich integral with marks.  The structural hypotheses of
the hierarchy hold for the cut-off picture as well: its strings, directions and critical points
are those of the picture, and all its edges are shortened by the same amount at both ends.

## Main results

* `StringPicture.HasBoundedForms.integrable_form`: bounded forms are integrable.
* `StringPicture.IsMorseLike.integrable_form_trunc`: the forms of the cut-off picture of a Morse
  string link are integrable.
* `StringPicture.IsMorseLike.trunc_hi_next`, `StringPicture.IsMorseLike.trunc_lo_next`: the
  ends of the two edges of the cut-off picture at a critical point.
* `StringPicture.IsMorseLike.isCutOff_trunc`: the cut-off picture has the properties
  `StringPicture.IsCutOff` that the hierarchy uses.
-/

open MeasureTheory Set Filter

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance

namespace StringPicture

variable {m : ℕ}

open Classical in
/-- In a string picture with bounded forms, the form of a pair of edges, put equal to zero
outside the common heights of the two edges, is integrable. -/
theorem HasBoundedForms.integrable_form {N : StringPicture m} {C : ℝ}
    (hN : N.HasBoundedForms C) (q : Fin N.c × Fin N.c) :
    Integrable (fun s => if N.Alive q.1 s ∧ N.Alive q.2 s then N.form q s else 0) := by
  have hJ : MeasurableSet {t | N.Alive q.1 t ∧ N.Alive q.2 t} :=
    ((isOpen_Ioo (a := N.lo q.1) (b := N.hi q.1)).inter
      (isOpen_Ioo (a := N.lo q.2) (b := N.hi q.2))).measurableSet
  have h1 : (fun s => if N.Alive q.1 s ∧ N.Alive q.2 s then N.form q s else 0) =
      indicator {t | N.Alive q.1 t ∧ N.Alive q.2 t} (N.form q) := by
    funext s
    by_cases hs : N.Alive q.1 s ∧ N.Alive q.2 s
    · rw [if_pos hs, indicator_of_mem (show s ∈ {t | N.Alive q.1 t ∧ N.Alive q.2 t} from hs)]
    · rw [if_neg hs, indicator_of_notMem (show s ∉ {t | N.Alive q.1 t ∧ N.Alive q.2 t} from hs)]
  rw [h1, integrable_indicator_iff hJ]
  have hsub : {t | N.Alive q.1 t ∧ N.Alive q.2 t} ⊆ Ioo (N.lo q.1) (N.hi q.1) := fun t ht => ht.1
  exact ⟨(hN.continuousOn q).aestronglyMeasurable hJ,
    HasFiniteIntegral.restrict_of_bounded C ((measure_mono hsub).trans_lt measure_Ioo_lt_top)
      ((ae_restrict_iff' hJ).2 (Eventually.of_forall fun t ht => hN.norm_le q t ht.1 ht.2))⟩

open Classical in
/-- In the picture of a Morse string link with different end points of the strings, cut off at
the distance `η > 0` from the ends of its edges, the form of a pair of edges, put equal to zero
outside the common heights of the two edges, is integrable. -/
theorem IsMorseLike.integrable_form_trunc {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ}
    (hM : M.IsMorseLike h p) (hp : Function.Injective p) {η : ℝ} (hη : 0 < η)
    (q : Fin M.c × Fin M.c) :
    Integrable (fun s => if (M.trunc η).Alive q.1 s ∧ (M.trunc η).Alive q.2 s then
      (M.trunc η).form q s else 0) := by
  obtain ⟨C, hC⟩ := hM.exists_hasBoundedForms_trunc hp hη
  exact hC.integrable_form q

/-! ### The structure of the cut-off picture -/

section Structure

variable {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ}

/-- In the cut-off picture of a Morse string link the two edges at a maximum have the same
upper end. -/
theorem IsMorseLike.trunc_hi_next (hM : M.IsMorseLike h p) (η : ℝ) {e : Fin M.c}
    (he : (M.trunc η).IsTip e) (hu : (M.trunc η).up e = true) :
    (M.trunc η).hi ((M.trunc η).next e) = (M.trunc η).hi e :=
  congrArg (· - η) (hM.hi_next e he hu)

/-- In the cut-off picture of a Morse string link the two edges at a minimum have the same
lower end. -/
theorem IsMorseLike.trunc_lo_next (hM : M.IsMorseLike h p) (η : ℝ) {e : Fin M.c}
    (he : (M.trunc η).IsTip e) (hu : (M.trunc η).up e = false) :
    (M.trunc η).lo ((M.trunc η).next e) = (M.trunc η).lo e :=
  congrArg (· + η) (hM.lo_next e he hu)

/-- **The cut-off picture has the properties that the hierarchy uses.**  The picture of a Morse
string link with different end points of the strings, cut off at a distance `η > 0` from the
ends of its edges that is at most half the length of the interval of heights of each edge, has
the properties `StringPicture.IsCutOff`. -/
theorem IsMorseLike.isCutOff_trunc (hM : M.IsMorseLike h p) (hp : Function.Injective p) {η : ℝ}
    (hη0 : 0 < η) (hη : ∀ e, 2 * η ≤ M.hi e - M.lo e) : (M.trunc η).IsCutOff where
  strand_mono := hM.strand_mono
  lo_le_hi e := by
    have h1 := hη e
    change M.lo e + η ≤ M.hi e - η
    linarith
  up_next := hM.up_next
  hi_next _ he hu := hM.trunc_hi_next η he hu
  lo_next _ he hu := hM.trunc_lo_next η he hu
  first e he := (hM.first e he).1
  last e he := (hM.last e he).1
  integrable_form e f _ := hM.integrable_form_trunc hp hη0 (e, f)

end Structure

end StringPicture

end Milnor

end Kontsevich

end
