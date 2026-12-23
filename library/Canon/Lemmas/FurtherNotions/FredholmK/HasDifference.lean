import Canon.Lemmas.FurtherNotions.FredholmK.Support
import Canon.Lemmas.FurtherNotions.FredholmK.ToKaroubi

/-!
# The difference of the gradations of a Fredholm family

If a triple is the difference of the two gradations of a Fredholm family, the family has the class
of the triple in Karoubi's group.

## Main results

* `FurtherNotions.TwistedFredholm.HasDifference.toKaroubi_mk`: the classes agree.
-/

noncomputable section

open KTheory

namespace FurtherNotions

/-- **The class of a Fredholm family in Karoubi's group is that of the difference of its
gradations.** -/
theorem TwistedFredholm.HasDifference.toKaroubi_mk {τ : EquivariantTwist} [CompactSpace τ.space]
    [T2Space τ.space] [τ.kernel.FiniteIndex] {P : TwistedFredholm τ} {T : GradationTriple τ}
    (h : P.HasDifference T) : FredholmK.toKaroubi (.mk P) = KaroubiK.mk T := by
  obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  rw [FredholmK.toKaroubi_mk]
  refine TwistedHilbertBundle.SecondGradation.IsSupport.bandClass_eq (ψ := ψ)
    ⟨h₁, h₂, h₃, h₄, fun x v => ?_, fun x w hw => ?_⟩ _
  · rw [P.operator.turned_id]
    exact h₅ x v
  · rw [TwistedHilbertBundle.SecondGradation.diff_apply, P.operator.turned_id]
    exact sub_eq_zero.2 (h₆ x w hw)

end FurtherNotions

end
