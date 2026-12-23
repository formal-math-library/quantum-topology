/-
Every framed link is the closure of a braid with the blackboard framing.
-/
import Canon.Braid.BlackboardClosure
import Canon.Lemmas.Braid.UprightTwist
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.FramedTwist

/-!
# Framed links as closures of braids

Alexander's theorem for framed oriented links in `ℝ³`.

## Main results

* `Braid.exists_isBlackboardClosure_of_framedLink`: every framed link is the closure of a braid,
  with the blackboard framing.
-/

namespace Braid

/-- Every framed oriented link in `ℝ³` is the closure of a braid, with the blackboard framing. -/
theorem exists_isBlackboardClosure_of_framedLink {m : ℕ}
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ (n : ℕ) (β : BraidGroup n), IsBlackboardClosure β L := by
  obtain ⟨L₁, h₁, hb⟩ := L.toLink.exists_isotopic_braided
  obtain ⟨K₁, rfl, hK₁⟩ := L.exists_isotopic_of_link_isotopic h₁
  have hb₁ : IsBraided K₁.toLink := hb
  obtain ⟨k, hk⟩ := K₁.exists_isotopic_twist (upright K₁.toLink hb₁) fun _ _ => rfl
  obtain ⟨K₂, hb₂, hK₂⟩ := hb₁.exists_upright_isotopic_twist k
  obtain ⟨n, w, K₃, hK₃, hw, h₃⟩ := hb₂.exists_isClosedBraid_upright_isotopic
  exact ⟨n, _, w, upright K₃ hK₃, rfl, hw, isBlackboard_upright K₃ hK₃,
    (hK₁.trans (hk.trans (hK₂.symm.trans h₃))).symm⟩

end Braid
