/-
Signs, positions, slopes and chord forms of the points of a link on the edges of a link picture.
-/
import Canon.Lemmas.Kontsevich.Link.EdgePoint
import Canon.Lemmas.Kontsevich.Invariance.EdgeForms

/-!
# Signs and forms of the chords of a link in terms of a link picture

Let the link picture `M` present the link `L`.  At a height `t` of the edge `e`, the point of
the link on the arc of `e` has the sign of the direction of `e`, the position `M.pos e t` and
the slope `deriv (M.pos e) t`: these are the facts for the picture of the component of `e`.
Hence the signed form of the chord of two edges at a common height is the product of the signs
of the edges and of the form of the pair of edges in the picture, and the signed product of the
chord forms of the pairing of a word is the sign of the word times its integrand.

## Main statements

* `LinkPicture.PresentsBy.sign_edgePoint`, `LinkPicture.PresentsBy.planar_edgePoint`,
  `LinkPicture.PresentsBy.slope_edgePoint`: the sign, the position and the slope of the point of
  an edge.
* `LinkPicture.PresentsBy.sign_mul_sign_mul_chordForm_edgeChord`: the signed form of the chord
  of two edges.
* `LinkPicture.PresentsBy.prod_sign_mul_sign_mul_chordForm_edgeChord`: the signed product of the
  chord forms of the pairing of a word.
-/

open Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

namespace LinkPicture.PresentsBy

variable {L : Link3 k} {M : LinkPicture k} {P : Fin k → Picture}
  {φ : (Σ i, Fin (P i).c) ≃ Fin M.c} {s : ∀ i, Fin ((P i).c + 1) → ℝ}

/-- The sign of the point of an edge at one of its heights is the direction of the edge. -/
theorem sign_edgePoint (hP : M.PresentsBy L P φ s) {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    integral.sign L (edgePoint L P φ s e t) = if M.up e then 1 else -1 := by
  have h := (hP.presents (φ.symm e).1).sign_edgePoint ((hP.alive_iff e t).1 ht)
  rw [← hP.assembly.up, Equiv.apply_symm_apply] at h
  exact h

/-- The complex coordinate of the point of an edge at one of its heights is the position of the
edge at that height. -/
theorem planar_edgePoint (hP : M.PresentsBy L P φ s) {e : Fin M.c} {t : ℝ}
    (ht : M.Alive e t) :
    integral.planar L (edgePoint L P φ s e t).1 (edgePoint L P φ s e t).2 = M.pos e t := by
  have h := (hP.presents (φ.symm e).1).planar_edgePoint ((hP.alive_iff e t).1 ht)
  rw [← hP.assembly.pos, Equiv.apply_symm_apply] at h
  exact h

/-- The slope of the link at the point of an edge at one of its heights is the derivative of
the position of the edge at that height. -/
theorem slope_edgePoint (hP : M.PresentsBy L P φ s) {e : Fin M.c} {t : ℝ}
    (ht : M.Alive e t) :
    integral.slope L (edgePoint L P φ s e t) = deriv (M.pos e) t := by
  have h := (hP.presents (φ.symm e).1).slope_edgePoint ((hP.alive_iff e t).1 ht)
  rw [← hP.assembly.pos, Equiv.apply_symm_apply] at h
  exact h

/-- The signed form of the chord joining the points of two edges is the signed form of the pair
of edges in the picture. -/
theorem sign_mul_sign_mul_chordForm_edgeChord (hP : M.PresentsBy L P φ s)
    {e f : Fin M.c} {t : ℝ} (he : M.Alive e t) (hf : M.Alive f t) :
    integral.sign L (edgeChord L P φ s (e, f) t).1 *
        integral.sign L (edgeChord L P φ s (e, f) t).2 *
        integral.chordForm L (edgeChord L P φ s (e, f) t) =
      ((if M.up e then 1 else -1) * (if M.up f then 1 else -1)) * M.form (e, f) t := by
  have key : ∀ q : (Fin k × ℝ) × (Fin k × ℝ),
      q = (edgePoint L P φ s e t, edgePoint L P φ s f t) ∨
        q = (edgePoint L P φ s f t, edgePoint L P φ s e t) →
      integral.sign L q.1 * integral.sign L q.2 * integral.chordForm L q =
        ((if M.up e then 1 else -1) * (if M.up f then 1 else -1)) * M.form (e, f) t := by
    rintro q (rfl | rfl)
    · simp only [integral.chordForm, Picture.form, hP.sign_edgePoint he, hP.sign_edgePoint hf,
        hP.planar_edgePoint he, hP.planar_edgePoint hf, hP.slope_edgePoint he,
        hP.slope_edgePoint hf]
    · simp only [integral.chordForm, Picture.form, hP.sign_edgePoint he, hP.sign_edgePoint hf,
        hP.planar_edgePoint he, hP.planar_edgePoint hf, hP.slope_edgePoint he,
        hP.slope_edgePoint hf]
      rw [← neg_sub (deriv (M.pos e) t), ← neg_sub (M.pos e t), neg_div_neg_eq]
      ring
  exact key _ (edgeChord_eq_or L P φ s e f t)

/-- The signed product of the chord forms of the pairing of a word, at heights at which all the
edges of the word live, is the sign of the word times the integrand of the word. -/
theorem prod_sign_mul_sign_mul_chordForm_edgeChord (hP : M.PresentsBy L P φ s)
    {m : ℕ} {τ : Fin m → ℝ} (w : Fin m → Fin M.c × Fin M.c)
    (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) :
    ∏ j, (integral.sign L (edgeChord L P φ s (w j) (τ j)).1 *
        integral.sign L (edgeChord L P φ s (w j) (τ j)).2 *
          integral.chordForm L (edgeChord L P φ s (w j) (τ j))) =
      wordSign M.up w * M.wordIntegrand w τ := by
  have h1 : ∀ j, integral.sign L (edgeChord L P φ s (w j) (τ j)).1 *
      integral.sign L (edgeChord L P φ s (w j) (τ j)).2 *
        integral.chordForm L (edgeChord L P φ s (w j) (τ j)) =
      (((bif M.up (w j).1 then 1 else -1) * (bif M.up (w j).2 then 1 else -1) : ℤ) : ℂ) *
        M.form (w j) (τ j) := by
    intro j
    rw [sign_mul_sign_mul_chordForm_edgeChord hP (ha j).1 (ha j).2]
    cases M.up (w j).1 <;> cases M.up (w j).2 <;> simp
  rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, wordSign,
    Picture.wordIntegrand, Int.cast_prod, Finset.prod_congr rfl fun j _ => if_pos (ha j)]

end LinkPicture.PresentsBy

end LinkInvariance

end Kontsevich

end
