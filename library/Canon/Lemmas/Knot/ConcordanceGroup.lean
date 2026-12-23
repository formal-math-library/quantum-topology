/-
Rasmussen's invariant on the knot concordance group.
-/
import Canon.Lemmas.Knot.ConcordanceGroup.Basic
import Canon.Lemmas.Knot.RasmussenInvariantSum

/-!
# Rasmussen's invariant on the concordance group

* `Knot.IsConcordanceGroup.exists_addMonoidHom_rasmussenInvariant`: Rasmussen's invariant is a
  homomorphism from the concordance group to the integers.
* `Knot.IsConcordanceGroup.nsmul_map_torusKnot_three_two_ne_zero`: the trefoil has infinite order.
-/

open scoped Manifold
open Metric

namespace Knot.IsConcordanceGroup

variable {G : Type*} [AddCommGroup G]
  {c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G}

/-- **Rasmussen's invariant is a homomorphism of the concordance group**: there is a
homomorphism from the concordance group to the integers whose value on the class of a knot is
Rasmussen's invariant of the knot. -/
theorem exists_addMonoidHom_rasmussenInvariant (h : IsConcordanceGroup G c) :
    ∃ φ : G →+ ℤ, ∀ K, φ (c K) = rasmussenInvariant K :=
  (h.existsUnique_addMonoidHom rasmussenInvariant (fun _ _ hc => hc.rasmussenInvariant_eq)
    fun _ _ _ hK => hK.rasmussenInvariant_eq).exists

/-- **The trefoil has infinite order in the concordance group**: no nonzero multiple of the
class of the torus knot `T(3, 2)` is zero. -/
theorem nsmul_map_torusKnot_three_two_ne_zero (h : IsConcordanceGroup G c)
    (hg : Int.gcd 3 2 = 1) {n : ℕ} (hn : n ≠ 0) : n • c (torusKnot 3 2 hg) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := h.exists_addMonoidHom_rasmussenInvariant
  intro h0
  have e := congrArg φ h0
  rw [map_nsmul, hφ, rasmussenInvariant_torusKnot_three_two, map_zero] at e
  simp at e
  exact hn e

end Knot.IsConcordanceGroup
