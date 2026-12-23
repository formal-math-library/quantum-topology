import Canon.Lemmas.FloerAnalysis.GLUA.SplicedClose
import Canon.Published2.Pregluing

/-!
# Spliced sections on the strip

The proofs put two sections on a strip together with fixed cutoff functions. This is the official
pregluing with these cutoff functions and the times `-T` and `T`.

## Main results

* `Published2.Links.FloerAnalysis.preSection_eq`: the two notions agree for all sections.
-/

namespace Published2.Links.FloerAnalysis

open _root_.FloerAnalysis.GLUA (leftCutoff rightCutoff preSection)

/-- **The spliced section is a pregluing.** For all sections `ξ₁` and `ξ₂` with values in a real
vector space and all `T`, the spliced section of the proofs is the official pregluing of `ξ₁`, moved
to the time `-T`, and `ξ₂`, moved to the time `T`; the first cutoff function is one up to the time
`-2` and zero from `-1` on, the second zero up to `1` and one from `2` on. -/
theorem preSection_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (T : ℝ) (ξ₁ ξ₂ : ℝ × ℝ → V) :
    preSection T ξ₁ ξ₂ = Pregluing.preglue leftCutoff rightCutoff (-T) T ξ₁ ξ₂ := by
  funext q
  simp only [preSection, Pregluing.preglue, Prod.add_def, add_zero, sub_eq_add_neg, neg_neg]

end Published2.Links.FloerAnalysis
