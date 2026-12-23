import Canon.Lemmas.Diagram.RationalFraction
import Canon.Lemmas.Links2.Proofs.Montesinos.DrawnPicture
import Canon.Lemmas.Links2.Proofs.Montesinos.RowWord
import Canon.Published2.ConwayTangle.Rational

/-!
# Rational tangles and their sums as words

Officially a tangle in space is rational of slope `p / q`, `ConwayTangle.IsRational`, when it is
isotopic to a tangle with the diagram `Diagram.rationalTangle a` of a continued fraction `a` of
value `p / q`; a Montesinos tangle, `ConwayTangle.IsMontesinos`, has a row of such diagrams. The
proofs work with words of slices up to isotopy (`Canon.UnorientedWord.Same`) in place of tangles in
space, and define their slope by a braid. The two descriptions name the same words: a word has the
slope `p / q` exactly when it is isotopic to a word that draws the official diagram.

## Main results

* `Published2.Links.TangleWord.isRational_iff`: rational tangles.
* `Published2.Links.TangleWord.isTangleOf_iff`: rational tangles whose slope is a rational number.
* `Published2.Links.TangleWord.exists_isRowOf_iff`: sums of rational tangles.
-/

open Canon Canon.UnorientedWord UnorientedVirtualTangleDiagram

namespace Published2.Links.TangleWord

open Diagram

/-- Every fraction is the value of a continued fraction. -/
theorem exists_hasValue (p q : ℤ) : ∃ a, HasValue a p q := by
  induction hn : q.natAbs using Nat.strong_induction_on generalizing p q with
  | _ n ih =>
    rcases eq_or_ne q 0 with rfl | hq
    · exact ⟨[], by simp [HasValue, fraction]⟩
    · have h₁ := Int.emod_nonneg p hq
      have h₂ := Int.emod_lt_abs p hq
      rw [Int.abs_eq_natAbs] at h₂
      obtain ⟨l, hl⟩ := ih _ (by omega) q (p % q) rfl
      refine ⟨p / q :: l, ?_⟩
      unfold HasValue at hl ⊢
      have := Int.mul_ediv_add_emod p q
      simp only [fraction]
      linear_combination (fraction l).1 * this - hl

/-- The value of a continued fraction as a reduced fraction, up to a common sign. -/
theorem fraction_eq_or {p q : ℤ} (h : IsCoprime p q) {a : List ℤ} (ha : HasValue a p q) :
    fraction a = (p, q) ∨ fraction a = (-p, -q) := by
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨z, w, hzw⟩ := isCoprime_fraction a
  unfold HasValue at ha
  -- the value is `p / q` with both terms multiplied by a unit
  have h₁ : (fraction a).1 = (x * (fraction a).1 + y * (fraction a).2) * p := by
    linear_combination y * ha - (fraction a).1 * hxy
  have h₂ : (fraction a).2 = (x * (fraction a).1 + y * (fraction a).2) * q := by
    linear_combination -x * ha - (fraction a).2 * hxy
  have hu : IsUnit (x * (fraction a).1 + y * (fraction a).2) := by
    refine IsUnit.of_mul_eq_one (z * p + w * q) ?_
    linear_combination hzw - z * h₁ - w * h₂
  rcases Int.isUnit_iff.1 hu with e | e <;> rw [e] at h₁ h₂
  · exact .inl (Prod.ext (by simpa using h₁) (by simpa using h₂))
  · exact .inr (Prod.ext (by simpa using h₁) (by simpa using h₂))

/-- The pair of a rational word is reduced. -/
theorem isCoprime_of_isRational {p q : ℤ} {A : List UnorientedSlice} (h : IsRational (q, p) A) :
    IsCoprime p q := by
  obtain ⟨w, -, -, -, hv⟩ := h
  have hd := (matrixHom w).det_coe
  rw [Matrix.det_fin_two] at hd
  have hc : IsCoprime (column (matrixHom w)).2 (column (matrixHom w)).1 :=
    ⟨-matrixHom w 0 1, matrixHom w 1 1, by simp only [column]; linear_combination hd⟩
  rcases hv with e | e <;> rw [e] at hc
  · exact hc
  · exact (IsCoprime.neg_neg_iff _ _).1 hc

/-- The diagram of a continued fraction is drawn by a rational word with its value. -/
theorem exists_drawsTangle_isRational {p q : ℤ} (h : IsCoprime p q) {a : List ℤ}
    (ha : HasValue a p q) :
    ∃ B, DrawsTangle (Diagram.rationalTangle a).toUnoriented B ∧ IsRational (q, p) B := by
  obtain ⟨B, hB, hr⟩ := exists_drawsTangle_rationalTangleAux true a
  refine ⟨B, (drawsTangle_iff_isIso hB).2 (isIso_rationalTangleAux_toUnoriented true a), ?_⟩
  rcases fraction_eq_or h ha with e | e <;> rw [e] at hr
  · exact hr
  · simpa using IsRational.neg hr

/-- **Rational words are rational tangles.** A word has the slope `p / q` for the proofs exactly
when `p` and `q` are coprime and it is isotopic to a word that draws the official diagram of a
continued fraction with the value `p / q`: the official definition, with words up to isotopy in
place of tangles in space. -/
theorem isRational_iff {p q : ℤ} {A : List UnorientedSlice} : IsRational (q, p) A ↔
    IsCoprime p q ∧ ∃ a B, HasValue a p q ∧ DrawsTangle (Diagram.rationalTangle a).toUnoriented B ∧
      Same 4 A B := by
  constructor
  · intro h
    have hc := isCoprime_of_isRational h
    obtain ⟨a, ha⟩ := exists_hasValue p q
    obtain ⟨B, hB, hr⟩ := exists_drawsTangle_isRational hc ha
    exact ⟨hc, a, B, ha, hB, h.same hr⟩
  · rintro ⟨hc, a, B, ha, hB, hAB⟩
    obtain ⟨B', hB', hr⟩ := exists_drawsTangle_isRational hc ha
    exact hr.of_same ((same_of_drawsTangle hB' hB).trans hAB.symm)

/-- A word that is the same tangle as a word with four ends has four ends. -/
theorem isPath_of_same {A B : List UnorientedSlice} (h : Same 4 A B) :
    UnorientedSlicedTangle.IsPath 0 A 4 ↔ UnorientedSlicedTangle.IsPath 0 B 4 := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel _ _ h => exact iff_of_true h.1 h.2.1

/-- **Rational words with a rational slope.**  A word is a tangle of the fraction `x` for the proofs
exactly when it is isotopic to a word that draws the official diagram of a continued fraction with
the value `x`. -/
theorem isTangleOf_iff {x : ℚ} {A : List UnorientedSlice} : IsTangleOf x A ↔
    ∃ a B, HasValue a x.num x.den ∧ DrawsTangle (Diagram.rationalTangle a).toUnoriented B ∧
      Same 4 A B := by
  refine (and_congr_right fun _ => isRational_iff).trans ⟨fun h => h.2.2, ?_⟩
  rintro ⟨a, B, ha, hB, hAB⟩
  exact ⟨(isPath_of_same hAB).2 hB.1, Rat.isCoprime_num_den x, a, B, ha, hB, hAB⟩

/-- The diagrams of continued fractions are drawn by tangle words of their values. -/
theorem exists_forall₂_isTangleOf {a : List (List ℤ)} {r : List ℚ}
    (h : List.Forall₂ (fun a x => HasValue a x.num x.den) a r) :
    ∃ As, List.Forall₂ (fun T A => DrawsTangle T.toUnoriented A) (a.map Diagram.rationalTangle) As ∧
      List.Forall₂ IsTangleOf r As := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons ha _ ih =>
    obtain ⟨As, h₁, h₂⟩ := ih
    obtain ⟨A, hA, hr⟩ := exists_drawsTangle_isRational (Rat.isCoprime_num_den _) ha
    exact ⟨A :: As, .cons hA h₁, .cons ⟨hA.1, hr⟩ h₂⟩

/-- **Rows of rational words are Montesinos tangles.**  A word is isotopic to a row of tangles of
the fractions `r` of the proofs exactly when it is isotopic to a word that draws the official row of
the diagrams of continued fractions with the values `r`. -/
theorem exists_isRowOf_iff {r : List ℚ} {A : List UnorientedSlice} :
    (∃ B, IsRowOf r B ∧ Same 4 A B) ↔
      ∃ a B, List.Forall₂ (fun a x => HasValue a x.num x.den) a r ∧
        DrawsTangle (ConwayTangle.row (a.map Diagram.rationalTangle)).toUnoriented B ∧
        Same 4 A B := by
  constructor
  · rintro ⟨B, hB, hAB⟩
    obtain ⟨a, ha⟩ : ∃ a, List.Forall₂ (fun a x => HasValue a x.num x.den) a r := by
      clear hB
      induction r with
      | nil => exact ⟨[], .nil⟩
      | cons x r ih =>
        obtain ⟨a, ha⟩ := ih
        obtain ⟨b, hb⟩ := exists_hasValue x.num x.den
        exact ⟨b :: a, .cons hb ha⟩
    obtain ⟨As, h₁, h₂⟩ := exists_forall₂_isTangleOf ha
    exact ⟨a, rowWord As, ha, (drawsTangle_rowWord_iff h₁).2 (isIso_refl _),
      hAB.trans (hB.same ⟨As, h₂, rfl⟩)⟩
  · rintro ⟨a, B, ha, hB, hAB⟩
    obtain ⟨As, h₁, h₂⟩ := exists_forall₂_isTangleOf ha
    exact ⟨rowWord As, ⟨As, h₂, rfl⟩, hAB.trans
      (same_of_drawsTangle hB ((drawsTangle_rowWord_iff h₁).2 (isIso_refl _)))⟩

end Published2.Links.TangleWord
