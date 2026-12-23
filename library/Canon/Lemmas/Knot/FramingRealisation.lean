/-
Every system of integers is the system of self-linking numbers of some framing of a link.
-/
import Canon.Lemmas.Knot.BlackboardRepresentative
import Canon.Lemmas.Knot.FramedComponent
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Knot.SelfLinking

/-!
# Realisation of self-linking numbers

Every link in `ℝ³` carries some framing, and twisting the field about a component changes the
self-linking number of that component by any prescribed integer.

## Main result

* `Knot.FramedLink.exists_toLink_eq_isSelfLinkingNumber`.
-/

open scoped Manifold InnerProductSpace

noncomputable section

namespace Knot.FramedLink

variable {n : ℕ}

/-- For any link in `ℝ³` and any integers `k i` some framing of the link, normal to it, gives the
component `i` self-linking number `k i`. -/
theorem exists_toLink_eq_isSelfLinkingNumber
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (k : Fin n → ℤ) :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) n,
      K.toLink = L ∧ (∀ i t, ⟪K.framing i t, deriv (L i) t⟫_ℝ = 0) ∧
        ∀ i, (K.component i).IsSelfLinkingNumber (k i) := by
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨G, hG, -⟩ := (Braid.upright L₁ hbr).exists_isotopic_of_link_isotopic (L' := L) h01.symm
  obtain ⟨m, ε₀, hε₀, h⟩ := G.exists_int_forall_linkingIntegral_pushoff
  obtain ⟨ε₁, hε₁, h'⟩ := G.exists_pos_forall_linkingIntegral_pushoff_twist fun i => k i - m i
  refine ⟨G.twist fun i => k i - m i, hG, fun i t => ?_, fun i => ?_⟩
  · subst hG
    rw [twist_framing]
    exact inner_turnedField_deriv G _ i t
  obtain ⟨ε₂, hε₂, h''⟩ := (G.twist fun i => k i - m i).exists_pos_forall_link_pushoff i
    (z := k i) (lt_min hε₀ hε₁) fun ε hε hle => by
      show Knot.linkingIntegral (G.toFun i) _ = _
      rw [h' ε hε (hle.trans (min_le_right _ _)) i, (h ε hε (hle.trans (min_le_left _ _)) i).1]
      push_cast
      ring
  refine ⟨ε₂, hε₂, fun ε hε hle => ?_⟩
  obtain ⟨P, hP0, hP1, hlk⟩ := h'' ε hε hle
  exact ⟨P, hP0, hP1, hlk⟩

end Knot.FramedLink
