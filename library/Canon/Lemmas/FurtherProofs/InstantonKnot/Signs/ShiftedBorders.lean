/-
Transport of signs along operators and borders which are moved in time.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv

/-!
# Borders moved in time

The sign of a trajectory compares two pairs of borders which stand at different times, by transport
along operators between them.  If the operators and all borders are moved by the same time, then the
sign stays.

## Main definitions

* `FurtherProofs.InstantonKnot.IsTimeShift τ`: the maps `τ c` are a linear action of the times.
* `FurtherProofs.InstantonKnot.switchTime`: the switch from complex linear operators to the
  linearised equations.

## Main results

* `FurtherProofs.InstantonKnot.IsTimeShift.transportSign`: transport along moved operators.
* `FurtherProofs.InstantonKnot.IsTimeShift.transportSign_iff`: only two borders are far away.
-/

open FarTopology.InstantonClosed (BorderEquiv)
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The operators are complex linear early and linearised equations late. -/
def switchTime : EReal → ℝ :=
  EReal.rec (motive := fun _ => ℝ) 1 (fun t => Real.smoothTransition (-t)) 0

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The maps `τ c` are a linear action of the real numbers. -/
structure IsTimeShift (τ : ℝ → X → X) : Prop where
  isLinearMap (c : ℝ) : IsLinearMap ℝ (τ c)
  add (a b : ℝ) (v : X) : τ a (τ b v) = τ (a + b) v
  zero (v : X) : τ 0 v = v

namespace IsTimeShift

variable {τ : ℝ → X → X} (hτ : IsTimeShift τ) {U : Submodule ℝ X} {Q₀ : Set (X → ℝ)}
  {D D' : ℝ → X → X} {b c f g : Border X X} {s : ℤ}
include hτ

/-- The move by the time `c` is an equivalence. -/
private def equiv (c : ℝ) : X ≃ₗ[ℝ] X :=
  { (hτ.isLinearMap c).mk' with
    invFun := τ (-c)
    left_inv v := by simp [hτ.add, hτ.zero]
    right_inv v := by simp [hτ.add, hτ.zero] }

/-- Two borders, one after the other, are moved in time. -/
private theorem append_eq (f g : Border X X) (a b c : ℝ) :
    (⟨_, _, fun j => τ c
        (((f.transport (τ a) (τ (-a))).append (g.transport (τ b) (τ (-b)))).ψ j),
      fun u => ((f.transport (τ a) (τ (-a))).append (g.transport (τ b) (τ (-b)))).Q (τ (-c) u),
      ((f.transport (τ a) (τ (-a))).append (g.transport (τ b) (τ (-b)))).M⟩ : Border X X) =
      (f.transport (τ (c + a)) (τ (-(c + a)))).append
        (g.transport (τ (c + b)) (τ (-(c + b)))) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := g
  have h1 : (fun j => τ c (Fin.append (fun j => τ a (ψ j)) (fun j => τ b (ψ' j)) j)) =
      Fin.append (fun j => τ (c + a) (ψ j)) (fun j => τ (c + b) (ψ' j)) :=
    funext fun j => Fin.addCases (fun j => by simp [hτ.add]) (fun j => by simp [hτ.add]) j
  have h2 : (fun u => Fin.append (Q (τ (-a) (τ (-c) u))) (Q' (τ (-b) (τ (-c) u)))) =
      fun u => Fin.append (Q (τ (-(c + a)) u)) (Q' (τ (-(c + b)) u)) :=
    funext fun u => by simp only [hτ.add, neg_add_rev]
  show (⟨m + m', n + n', _, _, _⟩ : Border X X) = ⟨m + m', n + n', _, _, _⟩
  rw [← h1, ← h2]
  rfl

/-- **Transport along moved operators.** -/
theorem transportSign (hU : ∀ c, ∀ v ∈ U, τ c v ∈ U)
    (hQ₀ : ∀ q ∈ Q₀, ∀ c, (fun v => q (τ c v)) ∈ Q₀) (r : ℝ)
    (hD : ∀ x v, D' x (τ r v) = τ r (D x v)) {a₁ a₂ a₃ a₄ : ℝ}
    (h : TransportSign D U U Q₀
      ((b.transport (τ a₁) (τ (-a₁))).append (f.transport (τ a₂) (τ (-a₂))))
      ((c.transport (τ a₃) (τ (-a₃))).append (g.transport (τ a₄) (τ (-a₄)))) s) :
    TransportSign D' U U Q₀
      ((b.transport (τ (r + a₁)) (τ (-(r + a₁)))).append
        (f.transport (τ (r + a₂)) (τ (-(r + a₂)))))
      ((c.transport (τ (r + a₃)) (τ (-(r + a₃)))).append
        (g.transport (τ (r + a₄)) (τ (-(r + a₄))))) s := by
  have hm (v : X) : τ r v ∈ U ↔ v ∈ U := by
    refine ⟨fun hv => ?_, hU r v⟩
    rw [← hτ.zero v, ← neg_add_cancel r, ← hτ.add]
    exact hU (-r) _ hv
  let e : BorderEquiv (U : Set X) (U : Set X) Q₀ (U : Set X) (U : Set X) Q₀ :=
    { unknown := hτ.equiv r
      rhs := hτ.equiv r
      mem_unknown := hm
      mem_rhs := hm
      mem_form := fun q => by
        refine ⟨fun h => ?_, fun h => hQ₀ q h (-r)⟩
        convert hQ₀ _ h r using 2 with v
        exact congrArg q ((hτ.equiv r).symm_apply_apply v).symm }
  rw [← hτ.append_eq, ← hτ.append_eq]
  exact e.transportSign_push (fun _ hw _ hw' => sub_mem hw hw') U.zero_mem hD h

/-- **Transport after a change of time.**  Only one of the two borders in each pair stays far
away. -/
theorem transportSign_iff (hU : ∀ c, ∀ v ∈ U, τ c v ∈ U)
    (hQ₀ : ∀ q ∈ Q₀, ∀ c, (fun v => q (τ c v)) ∈ Q₀) {T : ℝ}
    (hD : ∀ x v, D' x (τ (-T) v) = τ (-T) (D x v)) :
    TransportSign D U U Q₀
        ((b.transport (τ T) (τ (-T))).append (f.transport (τ (-T)) (τ T)))
        ((c.transport (τ (-T)) (τ T)).append (g.transport (τ T) (τ (-T)))) s ↔
      TransportSign D' U U Q₀
        ((b.transport (τ 0) (τ (-0))).append (f.transport (τ (-(2 * T))) (τ (2 * T))))
        ((c.transport (τ (-(2 * T))) (τ (2 * T))).append (g.transport (τ 0) (τ (-0)))) s := by
  have h0 : -T + T = 0 := neg_add_cancel T
  have h1 : -T + -T = -(2 * T) := by ring
  have h2 : T + -(2 * T) = -T := by ring
  constructor <;> intro h
  · have h3 := hτ.transportSign hU hQ₀ (-T) hD (a₁ := T) (a₂ := -T) (a₃ := -T) (a₄ := T)
      (by rwa [neg_neg])
    rwa [h0, h1, neg_neg] at h3
  · have h3 := hτ.transportSign hU hQ₀ T (D' := D) (fun x v => ?_) (a₁ := 0) (a₂ := -(2 * T))
      (a₃ := -(2 * T)) (a₄ := 0) (by rwa [neg_neg])
    · rwa [h2, add_zero, neg_neg] at h3
    · have h4 := hD x (τ T v)
      rw [hτ.add, h0, hτ.zero] at h4
      rw [h4, hτ.add, add_neg_cancel, hτ.zero]

end IsTimeShift

end FurtherProofs.InstantonKnot
