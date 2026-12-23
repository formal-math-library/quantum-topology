import Canon.FundamentalGroup.FreeLoop
import Canon.Other.Proofs.Skein.LoopClass

/-!
# The elements of the fundamental group that represent a closed curve

`FundamentalGroup.RepresentsLoop` takes a closed curve as a continuous map from the unit circle, and
`Canon.LoopRepresents` takes it as a map from the real line, of which only the values on the unit
interval count. For two descriptions of one curve the same elements of the fundamental group
represent it.

## Main results

* `Published.Links.FreeLoops.loopRepresents_iff`: the two relations agree.
-/

namespace Published.Links.FreeLoops

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- `Canon.LoopRepresents` agrees with `FundamentalGroup.RepresentsLoop`: if `γ` runs on the unit
interval once around the circle map `c`, an element of the fundamental group is represented by `γ`
exactly when it represents `c`. -/
theorem loopRepresents_iff {γ : ℝ → X} {c : C(Circle, X)}
    (h : ∀ t : unitInterval, γ t = c (Circle.exp (2 * Real.pi * t))) (g : FundamentalGroup X x₀) :
    Canon.LoopRepresents γ g ↔ FundamentalGroup.RepresentsLoop g c := by
  have h0 : γ 0 = c 1 := by simpa using h 0
  have key : ∀ (x₁ : X) (ℓ : Path x₁ x₁) (p : Path x₀ x₁) (hx : x₁ = c 1),
      (∀ t : unitInterval, ℓ t = c (Circle.exp (2 * Real.pi * t))) →
      (g = FundamentalGroup.fromPath (.mk ((p.trans ℓ).trans p.symm)) ↔
        FundamentalGroup.fundamentalGroupMulEquivOfPath (p.cast rfl hx.symm) g =
          FundamentalGroup.fromPath (.mk (FundamentalGroup.circleLoop c))) := by
    rintro x₁ ℓ p rfl hℓ
    obtain rfl : ℓ = FundamentalGroup.circleLoop c := Path.ext (funext hℓ)
    rw [← MulEquiv.eq_symm_apply, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
    rfl
  constructor
  · rintro ⟨ℓ, p, hℓ, hg⟩
    exact ⟨p.cast rfl h0.symm, (key _ ℓ p h0 fun t => (hℓ t).trans (h t)).1 hg⟩
  · rintro ⟨q, hq⟩
    exact ⟨(FundamentalGroup.circleLoop c).cast h0 h0, q.cast rfl h0, fun t => (h t).symm,
      (key _ _ _ h0 fun _ => rfl).2 hq⟩

end Published.Links.FreeLoops
