/-
Heights of a real class under the action of the deck group.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Deck
import Mathlib.Topology.Covering.Quotient

/-!
# Heights and the action of the deck group

On a universal cover each element of the deck group changes all heights of a class by one constant.
A real lift of a map to the circle changes by an integer.

## Main results

* `FurtherTheorems.FibredClass.exists_forall_isHeight_smul`
* `FurtherTheorems.FibredClass.exists_int_forall_smul`
-/

open Manifold3
open scoped Real

namespace FurtherTheorems.FibredClass

variable {N Y Γ : Type*} [TopologicalSpace N] [TopologicalSpace Y] [Group Γ] [MulAction Γ Y]

/-- **The period of a deck transformation.**  It changes every height of a class by the same
constant at every point. -/
theorem exists_forall_isHeight_smul [PathConnectedSpace N] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] {x₀ : N} {p : C(Y, N)} (hp : IsQuotientCoveringMap p Γ)
    (v : RealFirstCohomology N x₀) :
    ∃ u : Γ → ℝ, ∀ h, IsHeight p v h → ∀ (g : Γ) y, h (g • y) = h y + u g := by
  have := hp.toContinuousConstSMul
  obtain ⟨c, -, hc⟩ := exists_deck_class hp.isCoveringMap x₀
  exact ⟨fun g => v (.ofMul (c (Homeomorph.smul g))), fun h hh g y =>
    sub_eq_iff_eq_add'.1 (hc v h hh (Homeomorph.smul g) (fun _ => hp.map_smul g) y)⟩

/-- A real lift of a map to the circle changes by an integer under each deck transformation. -/
theorem exists_int_forall_smul [PreconnectedSpace Y] {p : Y → N} (hp : IsQuotientCoveringMap p Γ)
    {k : N → Circle} {L : C(Y, ℝ)} (hL : ∀ y, Circle.exp (2 * π * L y) = k (p y)) :
    ∃ n : Γ → ℤ, ∀ g y, L (g • y) = L y + n g := by
  have := hp.toContinuousConstSMul
  have h : ∀ (g : Γ) y, ∃ n : ℤ, (n : ℝ) = L (g • y) - L y := fun g y => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
      ((hL (g • y)).trans ((congrArg k (hp.map_smul g)).trans (hL y).symm))
    exact ⟨n, mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [mul_sub, hn]; ring)⟩
  choose n hn using h
  have hc : ∀ g, Continuous (n g) := fun g =>
    Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2
      (Continuous.congr (f := fun y => L (g • y) - L y) (by fun_prop) fun y => (hn g y).symm)
  rcases isEmpty_or_nonempty Y with _ | ⟨⟨y₀⟩⟩
  · exact ⟨0, fun _ y => isEmptyElim y⟩
  · exact ⟨(n · y₀), fun g y => sub_eq_iff_eq_add'.1 <| (hn g y).symm.trans <|
      congrArg Int.cast (PreconnectedSpace.constant inferInstance (hc g))⟩

end FurtherTheorems.FibredClass
