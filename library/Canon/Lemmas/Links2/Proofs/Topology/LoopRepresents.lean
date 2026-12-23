/-
The two relations between classes of the fundamental group and closed curves.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Other.Proofs.Skein.LoopClass

/-!
# Classes of the fundamental group and closed curves

`Canon.LoopRepresents γ g` relates a class to a closed curve on the real line, of period one, and
the official `FundamentalGroup.RepresentsLoop g c` to a map from the circle.  They are the same
relation: `Published2.Links.Topology.loopRepresents_iff_representsLoop`.
-/

open CategoryTheory

namespace Published2.Links.Topology

/-- A class is represented by a map from the circle exactly when it is represented by the closed
curve of period one that runs along this map. -/
theorem loopRepresents_iff_representsLoop {X : Type*} [TopologicalSpace X] {x₀ : X} {γ : ℝ → X}
    {c : C(Circle, X)} (hc : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) = γ s)
    {g : FundamentalGroup X x₀} :
    Canon.LoopRepresents γ g ↔ FundamentalGroup.RepresentsLoop g c := by
  have key : ∀ {a : X} (q : Path x₀ a) (ℓ : Path a a),
      FundamentalGroup.fundamentalGroupMulEquivOfPath q g =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) ↔
        g = FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((q.trans ℓ).trans q.symm)) := by
    intro a q ℓ
    rw [← (FundamentalGroup.fundamentalGroupMulEquivOfPath q).injective.eq_iff]
    refine Eq.congr_right ?_
    have e : FundamentalGroup.toArrow (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((q.trans ℓ).trans q.symm))) =
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q) ≫
          FundamentalGroup.toArrow (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))) ≫
          Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q)) := rfl
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_comp, e]
    show FundamentalGroup.toArrow (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) = _
    simp
  have h0 : γ 0 = c 1 := by simpa using (hc 0).symm
  have step : ∀ {a : X} (_ : γ 0 = a) (ℓ' : Path a a) (_ : ∀ t : unitInterval, ℓ' t = γ t),
      Canon.LoopRepresents γ g ↔ ∃ q : Path x₀ a,
        FundamentalGroup.fundamentalGroupMulEquivOfPath q g =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ') := by
    rintro a rfl ℓ' hℓ'
    constructor
    · rintro ⟨ℓ, p, hℓ, hg⟩
      obtain rfl : ℓ = ℓ' := Path.ext (funext fun t => (hℓ t).trans (hℓ' t).symm)
      exact ⟨p, (key p ℓ).2 hg⟩
    · rintro ⟨q, hq⟩
      exact ⟨ℓ', q, hℓ', (key q ℓ').1 hq⟩
  exact step h0 (FundamentalGroup.circleLoop c) fun t => hc t

end Published2.Links.Topology
