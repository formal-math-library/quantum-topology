/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.DualArtin.SkewForm
import Canon.Published3.Coxeter.SkewForm

/-!
# The skew-symmetric form of a word, twice

`GarsideBaxter.skewForm` is defined by recursion over a word, which need not contain all the simple
reflections.

## Main results

* `Published3.Links.SkewForm.skewForm_apply_eq`: on the vectors supported in a word without
  repetitions it is the official form.
* `Published3.Links.SkewForm.skewForm_eq`: for an order of all the simple reflections the two forms
  are equal.
-/

namespace Published3.Links.SkewForm

open GarsideBaxter (rowForm rowForm_cons skewForm_cons skewForm_congr IsSupported)

variable {B : Type*} [DecidableEq B] (M : CoxeterMatrix B)

/-- The row of a word without repetitions at a simple root of the word. -/
theorem rowForm_single {r : List B} (hr : r.Nodup) (s : B) {t : B} (ht : t ∈ r) :
    rowForm M r s (Pi.single t 1) = M.geometricCartanMatrix s t := by
  induction r with
  | nil => simp at ht
  | cons a r ih =>
    obtain ⟨ha, hr⟩ := List.nodup_cons.1 hr
    rw [rowForm_cons]
    rcases List.mem_cons.1 ht with rfl | h
    · rw [GarsideBaxter.rowForm_congr M (x' := 0) s fun b hb =>
        Pi.single_eq_of_ne (ne_of_mem_of_not_mem hb ha) _, map_zero, Pi.single_eq_same, mul_one,
        add_zero]
    · rw [ih hr h, Pi.single_eq_of_ne (ne_of_mem_of_not_mem h ha).symm, mul_zero, zero_add]

/-- The matrix of the Euler form of a word with one more letter in front, away from that letter. -/
theorem eulerMatrix_cons {a s t : B} (l : List B) (hs : a ≠ s) (ht : a ≠ t) :
    Coxeter.eulerMatrix M (a :: l) s t = Coxeter.eulerMatrix M l s t := by
  simp [Coxeter.eulerMatrix, List.idxOf_cons_ne l hs, List.idxOf_cons_ne l ht]

/-- The form of a word without repetitions at two simple roots of the word. -/
theorem skewForm_single {l : List B} (hl : l.Nodup) {s t : B} (hs : s ∈ l) (ht : t ∈ l) :
    GarsideBaxter.skewForm M l (Pi.single s 1) (Pi.single t 1) =
      Coxeter.eulerMatrix M l s t - Coxeter.eulerMatrix M l t s := by
  induction l with
  | nil => simp at hs
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    have hne {t : B} (ht : t ∈ l) : a ≠ t := (ne_of_mem_of_not_mem ht ha).symm
    have hfirst {t : B} (ht : t ∈ l) :
        GarsideBaxter.skewForm M (a :: l) (Pi.single a 1) (Pi.single t 1) =
          Coxeter.eulerMatrix M (a :: l) a t - Coxeter.eulerMatrix M (a :: l) t a := by
      rw [skewForm_cons, rowForm_single M hl a ht, skewForm_congr M (x' := 0)
        (y' := Pi.single t 1) (fun b hb => Pi.single_eq_of_ne (hne hb).symm _) fun _ _ => rfl]
      simp [Coxeter.eulerMatrix, hne ht, (hne ht).symm, List.idxOf_cons_ne l (hne ht),
        M.geometricCartanMatrix_comm t a]
    obtain hs | hs := List.mem_cons.1 hs <;> obtain ht | ht := List.mem_cons.1 ht
    · have h := GarsideBaxter.skewForm_flip M (a :: l) (Pi.single a 1) (Pi.single a 1)
      rw [hs, ht]
      linarith
    · rw [hs, hfirst ht]
    · rw [ht, GarsideBaxter.skewForm_flip, hfirst hs, neg_sub]
    · rw [skewForm_cons, ih hl hs ht, eulerMatrix_cons M l (hne hs) (hne ht),
        eulerMatrix_cons M l (hne ht) (hne hs), Pi.single_eq_of_ne (hne hs),
        Pi.single_eq_of_ne (hne ht)]
      ring

variable [Fintype B]

/-- On the vectors supported in a word without repetitions the form of the word is the official
one. -/
theorem skewForm_apply_eq {l : List B} (hl : l.Nodup) {x y : B → ℝ} (hx : IsSupported l x)
    (hy : IsSupported l y) : GarsideBaxter.skewForm M l x y = Coxeter.skewForm M l x y := by
  rw [← LinearMap.BilinForm.sum_repr_mul_repr_mul (Pi.basisFun ℝ B) x y,
    ← LinearMap.BilinForm.sum_repr_mul_repr_mul (Pi.basisFun ℝ B) x y]
  have hmem {z : B → ℝ} (hz : IsSupported l z) {b : B}
      (hb : b ∈ ((Pi.basisFun ℝ B).repr z).support) : b ∈ l :=
    by_contra fun h => Finsupp.mem_support_iff.1 hb ((Pi.basisFun_repr ℝ B z b).trans (hz b h))
  refine Finsupp.sum_congr fun s hs => Finsupp.sum_congr fun t ht => ?_
  rw [Pi.basisFun_apply, Pi.basisFun_apply, skewForm_single M hl (hmem hx hs) (hmem hy ht)]
  simp [Coxeter.skewForm, Coxeter.eulerForm]

/-- For an order of all the simple reflections the form of the word is the official one. -/
theorem skewForm_eq {l : List B} (hl : l.Nodup) (hmem : ∀ s, s ∈ l) :
    GarsideBaxter.skewForm M l = Coxeter.skewForm M l :=
  LinearMap.ext₂ fun _ _ => skewForm_apply_eq M hl (fun b hb => absurd (hmem b) hb)
    fun b hb => absurd (hmem b) hb

end Published3.Links.SkewForm
