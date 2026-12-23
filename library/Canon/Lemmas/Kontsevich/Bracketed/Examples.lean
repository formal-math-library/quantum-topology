import Canon.Lemmas.Kontsevich.Bracketed.DiagramIntegral
import Canon.Lemmas.Kontsevich.Bracketed.PausedTwist
import Canon.Lemmas.Kontsevich.Bracketed.SmallDiagrams
import Canon.Lemmas.Kontsevich.Bracketed.TwistIntegral

/-!
# Diagrams of vertical strands and of full twists

The diagram without a crossing is one of vertical strands, and the diagram with two crossings of
one type is one of a full twist.  Strands that turn around each other and pause at half their
height, so that the height is constant along a piece of each of them, have the same diagram as the
full twist.  The integrals of the diagrams are in `Canon.Lemmas.Kontsevich.Bracketed.TwistIntegral`.

## Main results

* `FurtherNotions.BracketedIntegral.isStringLinkDiagram_verticalStrands`,
  `isStringLinkDiagram_twoHelix`, `isStringLinkDiagram_pausedTwist`: the diagrams.
-/

open FiniteTypeFoundations Kontsevich Set TangleB
open scoped Real

noncomputable section

namespace FurtherNotions.BracketedIntegral

variable {m : ℕ}

/-- A string link has the diagrams of the string links that are isotopic to it with fixed ends. -/
theorem IsStringLinkDiagram.of_fixedEndIsotopic {b : NonAssocWord Unit} {T T' : TangleB m 0}
    {w : Fin m → ℤ} {D : QTangleDecomposition (Fin m)} (h : IsStringLinkDiagram b T w D)
    (hT : T'.FixedEndIsotopic T) (h0 : ∀ i, T.arc i 0 = T'.arc i 0) :
    IsStringLinkDiagram b T' w D := by
  obtain ⟨h1, h2, h3, S, hS, hS0, hD⟩ := h
  exact ⟨h1, h2, h3, S, hT.trans hS, fun i => (hS0 i).trans (h0 i), hD⟩

/-- **Vertical strands** have the diagram without a crossing, with all brackets. -/
theorem isStringLinkDiagram_verticalStrands {b : NonAssocWord Unit} (hb : b.length = m) {w h : ℝ}
    (hw : 0 < w) (hh : 0 < h) {p : Fin m → ℝ} (hp : StrictMono p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) :
    IsStringLinkDiagram b (verticalStrands w h hw hh p hp.injective hpw) 0 (straight b hb) :=
  ⟨unsigned_fallingWord b, unsigned_fallingWord b, fun _ => rfl, _, .refl _, fun _ => rfl,
    draws_straight hb hw hh hp hpw⟩

/-- **The full twist** of two strands has the diagram with two crossings of one type. -/
theorem isStringLinkDiagram_twoHelix {h a : ℝ} (hh : 0 < h) (ha : Real.sin a = 0) {p : Bool}
    (hp : a = if p then -(2 * π) else 2 * π) :
    IsStringLinkDiagram (.of () * .of ()) (twoHelix h hh a ha) 0 (fullTwist p) := by
  obtain ⟨T, hT⟩ : ∃ T, T = twoHelix h hh a ha := ⟨_, rfl⟩
  have hturn : Turns p (2 * π) T := hT ▸ turns_twoHelix hh ha hp
  have hpi := Real.pi_pos
  have hl0 : ∀ t ∈ Icc (0 : ℝ) (1 / 8), InOrder T [0, 1] t := fun t ht =>
    hturn.inOrder (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
  have hl1 : InOrder T [1, 0] (1 / 2) := by
    refine ⟨by decide, ?_⟩
    simp only [List.pairwise_cons, hturn _ _, show 2 * π * (1 / 2) = π by ring, Real.cos_pi]
    norm_num [twoHelixRadius]
  have hl2 : ∀ t ∈ Icc (7 / 8 : ℝ) 1, InOrder T [0, 1] t := fun t ht => by
    refine hturn.inOrder ?_
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hc : ∀ t ∈ Icc (0 : ℝ) (1 / 2), Real.cos (2 * π * t) = 0 ↔ t = 1 / 4 := fun t ht => by
    rw [← Real.cos_pi_div_two, Real.injOn_cos.eq_iff ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      ⟨by linarith, by linarith⟩, ← mul_right_inj' Real.two_pi_pos.ne' (b := t)]
    ring_nf
  have hslab : ∀ j : Fin 2, levelSlab (fullTwist p).levels[j] =
      some ⟨[], .box (p, true, true), []⟩ := fun j => by fin_cases j <;> cases p <;> rfl
  have hw0 := hturn.isWordIn_crossing Real.two_pi_pos (s := 1 / 8) (t₀ := 1 / 4) (s' := 1 / 2)
    (u := 1) (v := 0) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (fun t ht => hc t ⟨by linarith [ht.1], ht.2⟩)
    (by norm_num [twoHelixRadius, show 2 * π * (1 / 4) = π / 2 by ring])
  have hw1 := hturn.isWordIn_crossing Real.two_pi_pos (s := 1 / 2) (t₀ := 3 / 4) (s' := 7 / 8)
    (u := 0) (v := 1) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (fun t ht => by
      rw [← Real.cos_two_pi_sub, show 2 * π - 2 * π * t = 2 * π * (1 - t) by ring,
        hc _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      constructor <;> intro h <;> linarith)
    (by
      rw [show 2 * π * (3 / 4) = π / 2 + π by ring, Real.sin_add_pi]
      norm_num [twoHelixRadius])
  refine ⟨rfl, rfl, by cases p <;> decide, T, hT ▸ .refl T, fun _ => hT ▸ rfl, hturn.falls.draws
    (fun _ => rfl) (τ := fun j => 1 / 8 + 3 / 8 * j) (fun i j hij => by simpa using hij)
    (by norm_num) (by norm_num [fullTwist]) (fun t ht => ⟨_, hl0 t (by simpa using ht)⟩)
    (fun t ht => ⟨_, hl2 t (by norm_num [fullTwist] at ht ⊢; exact ht)⟩) (fun j => ?_)
    (l := fun j => if j = 1 then [1, 0] else [0, 1]) (fun j hj => ?_) (by cases p <;> decide)
    (by cases p <;> decide)⟩
  · rw [show levelSlab (fullTwist p).levels[j] = _ from hslab j, Option.toList_some]
    match j with
    | ⟨0, _⟩ => norm_num at hw0 ⊢; exact hw0
    | ⟨1, _⟩ => norm_num at hw1 ⊢; exact hw1
  · match j with
    | 0 => exact hl0 _ (by norm_num)
    | 1 => norm_num at hl1 ⊢; exact hl1
    | 2 => exact hl2 _ (by norm_num)
    | j + 3 => exact absurd (show j + 3 ≤ 2 from hj) (by omega)

/-- **A string link with level stretches**: a full twist that pauses has the diagram of the full
twist. -/
theorem isStringLinkDiagram_pausedTwist :
    IsStringLinkDiagram (.of () * .of ()) pausedTwist 0 (fullTwist false) := by
  refine (isStringLinkDiagram_twoHelix one_pos Real.sin_two_pi rfl).of_fixedEndIsotopic
    (fixedEndIsotopic_twistAlong _) fun i => (?_ : _ = twistStrand pause i 0)
  rw [twoHelix_arc, (twistStrand_ends isTwistDepth_pause i).1]
  fin_cases i <;> norm_num [twoHelixRadius]

end FurtherNotions.BracketedIntegral
