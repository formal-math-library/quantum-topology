/-
Orientations of a capping operator and framed problems with its boundary condition.
-/
import Canon.Lemmas.KnotContact.ReversedOrientation
import Canon.Lemmas.KnotContact.SourceCapping.LinkEnds

/-!
# Orientations from framed problems

A framed problem whose boundary condition is joined to that of a capping operator orients the
operator: the equations that carry the orientation have the sign one.  So for a lifted structure
each capping operator of the source orients every capping operator of the chord, and each
orientation comes from one of the source.

## Main results

* `KnotContact.CappingOperator.existsUnique_orientation`: framed problems orient.
* `KnotContact.SourceCapping.existsUnique_corresponds`: capping operators of the source orient.
-/

open Complex (I)
open Supplements

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {c : ReebChord K}

section Problem

variable (h : HasMorseChords K) (C : CappingOperator J c) {P : EndProblem}
  (hP : ∀ Q : Fin (c.degree + 2) → (ℂ → Vec) → ℝ,
    P.IsComparable (endOperator C.frame C.potential Q) (radialVector J c))
include h hP

/-- The sign of a framed problem against a capping operator depends only on the orientation that
the equations carry. -/
theorem CappingOperator.exists_forall_hasSign : ∃ σ : ℤˣ, ∀ Q, C.IsPositive Q →
    P.HasSign (endOperator C.frame C.potential Q) (radialVector J c) σ := by
  obtain ⟨Q₀, hQ₀⟩ := C.exists_isPositive
  have h0 := hQ₀.isCap h
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := h0.exists_realisation
  obtain ⟨σ, hσ, -⟩ := (hP Q₀).existsUnique_hasSign R h0.isFramed
  refine ⟨σ, fun Q hQ => mul_one σ ▸ hσ.trans R h0.isFramed (hQ.isCap h).isFramed
    (hQ₀.isComparable h hQ).isOver (hP Q₀).isOver (hP Q₀).isFramed (hQ₀.hasSign h hQ)⟩

/-- **A framed problem orients** the capping operators with its boundary condition. -/
theorem CappingOperator.existsUnique_orientation :
    ∃! o, ∀ Q, ({ C with orientation := o } : CappingOperator J c).IsPositive Q →
      P.HasSign (endOperator C.frame C.potential Q) (radialVector J c) 1 := by
  obtain ⟨Q₀, hQ₀⟩ := C.exists_isPositive
  obtain ⟨σ, hσ⟩ := C.exists_forall_hasSign h hP
  obtain ⟨σ', hσ'⟩ := CappingOperator.exists_forall_hasSign h
    { C with orientation := -C.orientation } hP
  obtain ⟨b, hb⟩ := C.exists_basis
  have hor (o) : o = C.orientation ∨ o = -C.orientation := hb ▸ b.orientation_eq_or_eq_neg o
  have hu {Q : Fin (c.degree + 2) → (ℂ → Vec) → ℝ}
      (hQ : (endOperator C.frame C.potential Q).IsCap (radialVector J c)) {τ τ' : ℤˣ}
      (h1 : P.HasSign (endOperator C.frame C.potential Q) (radialVector J c) τ)
      (h2 : P.HasSign (endOperator C.frame C.potential Q) (radialVector J c) τ') : τ = τ' := by
    obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := hQ.exists_realisation
    exact ((hP Q).existsUnique_hasSign R hQ.isFramed).unique h1 h2
  have hneg := hQ₀.neg.isCap h
  obtain rfl : σ' = -σ := by
    have h0 := hQ₀.isCap h
    obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := h0.exists_realisation
    refine hu hneg (hσ' _ hQ₀.neg) (mul_neg_one σ ▸ (hσ _ hQ₀).trans R h0.isFramed hneg.isFramed
      (hQ₀.isComparable h hQ₀.neg).isOver (hP Q₀).isOver (hP Q₀).isFramed ?_)
    refine (congrArg (fun f => EndProblem.HasSign ⟨C.frame, C.potential, 0, Fin.elim0,
      c.degree + 2, f⟩ (endOperator C.frame C.potential Q₀) (radialVector J c) (-1))
      (funext₂ fun i ξ => ?_)).mp
        ((EndProblem.hasSign_self R h0.isFramed).neg R (0 : Fin (c.degree + 2)))
    show Function.update Q₀ 0 (fun ξ => -Q₀ 0 ξ) i ξ =
      (((Function.update 1 0 (-1) : Fin (c.degree + 2) → ℤˣ) i : ℤ) : ℝ) * Q₀ i ξ
    by_cases hi : i = 0
    · rw [hi]
      simp
    · simp [hi]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · refine ⟨C.orientation, hσ, fun o ho => (hor o).resolve_right ?_⟩
    rintro rfl
    exact absurd (hu hneg (ho _ hQ₀.neg) (hσ' _ hQ₀.neg)) (by decide)
  · rw [neg_neg] at hσ'
    refine ⟨-C.orientation, hσ', fun o ho => (hor o).resolve_left ?_⟩
    rintro rfl
    exact absurd (hu (hQ₀.isCap h) (ho _ hQ₀) (hσ _ hQ₀)) (by decide)

end Problem

/-- The index of the completed operators at a negative puncture. -/
theorem ReebChord.index_cappingEnds (J : Phase → Phase →L[ℝ] Phase) (c : ReebChord K) :
    (c.cappingEnds J).index = c.degree + 2 := by
  unfold CappingEnds.index cappingEnds degree
  split_ifs <;> simp_all

/-- For a lifted structure the ends of the operators at a chord are those of the source. -/
theorem ReebChord.isStatic_iff (hJ : IsCylindrical J) (hl : IsLifted J) (c : ReebChord K)
    {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec} :
    IsStatic J c F B ↔ (c.cappingEnds J).AreEndsOf F B := by
  refine exists_congr fun R => and_congr_right fun _ => and_congr_right fun _ => forall₃_congr
    fun z hz _ => ?_
  have h : (z.arg * I : ℂ) ∈ endStrip := by
    simpa [endStrip] using ⟨hz, Complex.arg_le_pi z⟩
  have h1 : linearPotential J (chordCylinder c) endStrip (z.arg * I) = 0 :=
    linearPotential_flowCylinder hJ hl (norm_chord_covector c) c.length h
  simp [h1, ContinuousLinearMap.ext_iff]

namespace SourceCapping

variable (S : SourceCapping (c.cappingEnds J))

/-- A completed operator of the source is comparable to every capping operator of the chord. -/
theorem isComparable_cappingOperator (hl : IsLifted J) (h : HasMorseChords K)
    (C : CappingOperator J c) (Q : Fin (c.degree + 2) → (ℂ → Vec) → ℝ) :
    S.completed.IsComparable (endOperator C.frame C.potential Q) (radialVector J c) := by
  obtain ⟨Q₀, hQ₀⟩ := C.exists_isPositive
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := S.isComparable_completed (hQ₀.isCap h)
    ((c.isStatic_iff C.cylindrical hl).1 C.static) (c.index_cappingEnds J).symm
  exact ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩

/-- **Capping operators of the source orient** those of the chord. -/
theorem existsUnique_corresponds (hl : IsLifted J) (h : HasMorseChords K)
    (C : CappingOperator J c) : ∃! o, S.Corresponds { C with orientation := o } :=
  C.existsUnique_orientation h (S.isComparable_cappingOperator hl h C)

/-- **Every orientation** of a capping operator comes from one of the source. -/
theorem _root_.KnotContact.CappingOperator.exists_corresponds (hl : IsLifted J)
    (h : HasMorseChords K) (C : CappingOperator J c) :
    ∃ S : SourceCapping (c.cappingEnds J), S.Corresponds C := by
  obtain ⟨P⟩ := c.nonempty_closingPath C.cylindrical hl h
  obtain ⟨Q₀, hQ₀⟩ := C.exists_isPositive
  obtain ⟨S, hS⟩ := P.exists_hasSign (hQ₀.isCap h) ((c.isStatic_iff C.cylindrical hl).1 C.static)
    (c.index_cappingEnds J).symm 1
  obtain ⟨σ, hσ⟩ := C.exists_forall_hasSign h (S.isComparable_cappingOperator hl h C)
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := (hQ₀.isCap h).exists_realisation
  obtain rfl := ((S.isComparable_cappingOperator hl h C Q₀).existsUnique_hasSign R
    (hQ₀.isCap h).isFramed).unique hS (hσ Q₀ hQ₀)
  exact ⟨S, hσ⟩

end SourceCapping

end KnotContact

end
