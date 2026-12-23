import Canon.Lemmas.FloerAnalysis.GLUA.Pregluing
import Canon.Published2.Pregluing

/-!
# Preglued sections

The proofs preglue two sections over `S × ℝ` by moving them apart by the times `-T` and `T`, cutting
them off and adding them, `FloerAnalysis.GLUA.preglue`. The official
`Published2.Pregluing.preglue` moves them to any two times `a` and `b`. The first is the case
`a = -T`, `b = T` of the second, and up to a translation of time this is no restriction.

## Main results

* `Published2.Links.FloerAnalysis.preglue_eq`: the pregluing of the proofs is the official one.
* `Published2.Links.FloerAnalysis.official_preglue_eq`: every official pregluing is a translate of
  one of the proofs.
-/

namespace Published2.Links.FloerAnalysis

open _root_.FloerAnalysis.GLUA (timeShift)

variable {S E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The pregluings agree.** The pregluing of two sections with the parameter `T` is the official
one with the times `-T` and `T`. -/
theorem preglue_eq (β γ : ℝ → ℝ) (T : ℝ) (ξ η : S × ℝ → E) :
    _root_.FloerAnalysis.GLUA.preglue β γ T ξ η = Pregluing.preglue β γ (-T) T ξ η := by
  funext q
  rw [_root_.FloerAnalysis.GLUA.preglue, Pregluing.preglue, sub_neg_eq_add, sub_eq_add_neg]

/-- The official pregluing with the times `a` and `b` is that of the proofs with `T = (b - a) / 2`,
all of it being translated by the time `(a + b) / 2`. -/
theorem official_preglue_eq (β γ : ℝ → ℝ) (a b : ℝ) (ξ η : S × ℝ → E) :
    Pregluing.preglue β γ a b ξ η =
      _root_.FloerAnalysis.GLUA.preglue (fun t => β (t + (a + b) / 2)) (fun t => γ (t + (a + b) / 2))
        ((b - a) / 2) ξ η ∘ timeShift (-((a + b) / 2)) := by
  funext q
  have h1 : q.2 + -((a + b) / 2) + (b - a) / 2 = q.2 - a := by ring
  have h2 : q.2 + -((a + b) / 2) + -((b - a) / 2) = q.2 - b := by ring
  simp only [_root_.FloerAnalysis.GLUA.preglue, Pregluing.preglue, Function.comp_apply, timeShift,
    neg_add_cancel_right, h1, h2]

end Published2.Links.FloerAnalysis
