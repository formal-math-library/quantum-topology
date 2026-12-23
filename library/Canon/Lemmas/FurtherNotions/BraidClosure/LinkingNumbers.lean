import Canon.Lemmas.FurtherNotions.BraidClosure.SphereClosure
import Canon.Lemmas.ReshetikhinTuraev.ClosedBraidLinking

/-!
# Linking numbers of closures of braids in the 3-sphere

The crossings between the strands of two components of a closed braid count twice their linking
number.

* `FurtherNotions.BraidClosure.crossingCount_eq_two_mul_sphereLinkingNumber`.
-/

open Braid Export ReshetikhinTuraev
open scoped Manifold
open Metric (sphere)

namespace FurtherNotions.BraidClosure

variable {n m : ℕ} {β : BraidGroup n} {g : Fin n → Fin m}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **Linking numbers of a closure.** The crossings of two components count twice their linking
number in the 3-sphere. -/
theorem crossingCount_eq_two_mul_sphereLinkingNumber (h : IsBraidClosureThrough β g L)
    {p q : Fin n} (hpq : g p ≠ g q) :
    crossingCount β g s(g p, g q) = 2 * L.sphereLinkingNumber (g p) (g q) := by
  have hg := apply_eq_iff h
  obtain ⟨w, f, L₀, rfl, hB, hiso, hcyc⟩ := h
  have hmk : ∀ p, Component.mk w (f (g p)) = Component.mk w p := fun p =>
    (Component.mk_eq_mk_iff w _ _).2 ((sameCycle_strandPerm_iff rfl _ _).2 (hcyc p))
  rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso,
    linkingNumber_eq_linkingMatrix hB hpq, hmk, hmk,
    two_mul_linkingMatrix_eq_crossingCount w (fun x y => ?_) hpq]
  rw [hg, Component.mk_eq_mk_iff, sameCycle_strandPerm_iff rfl]

/-- **The Hopf link.** The two components of the closure of two positive crossings of two strands
have linking number one. -/
theorem sphereLinkingNumber_hopf {g : Fin 2 → Fin m}
    (h : IsBraidClosureThrough (BraidGroup.σ (n := 2) 0 * BraidGroup.σ 0) g L) :
    L.sphereLinkingNumber (g 0) (g 1) = 1 := by
  have hne : g 0 ≠ g 1 := fun h' => by
    have h1 := (apply_eq_iff h 0 1).1 h'
    rw [show BraidGroup.toPerm 2 (BraidGroup.σ (n := 2) 0 * BraidGroup.σ 0) = 1 by
      rw [map_mul, BraidGroup.toPerm_σ]; exact Equiv.swap_mul_self _ _,
      Equiv.Perm.sameCycle_one] at h1
    exact absurd h1 (by decide)
  have hw : BraidGroup.mk 2 (FreeGroup.mk [(0, true), (0, true)]) =
      BraidGroup.σ (n := 2) 0 * BraidGroup.σ 0 := by
    rw [← BraidGroup.mk_of, ← map_mul]
    rfl
  have h2 := crossingCount_eq_two_mul_sphereLinkingNumber h hne
  rw [← hw, crossingCount_mk_eq, weightedExponent_cons, weightedExponent_cons,
    weightedExponent_nil] at h2
  dsimp only at h2
  simp only [if_true] at h2
  split_ifs at h2 with h3 h4
  exacts [by omega, absurd Sym2.eq_swap h4, absurd rfl h3, absurd rfl h3]

end FurtherNotions.BraidClosure
