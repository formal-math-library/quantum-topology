/-
Links of the 3-sphere whose components are linked alike.
-/
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.Parallels

/-!
# Parallels of a great circle

The parallels of a great circle framed `k` link each other `k` times.

## Main results

* `Knot.Link.exists_sphereLinkingNumber_eq`: a link with `n` components that are linked `k` times
  in pairs.
-/

open Metric
open scoped Manifold ContDiff

namespace Knot.Link

/-- The 3-sphere has a link with `n` components any two of which have the linking number `k`. -/
theorem exists_sphereLinkingNumber_eq (n : ℕ) (k : ℤ) :
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      ∀ i j, i ≠ j → L.sphereLinkingNumber i j = k := by
  obtain ⟨L, hL⟩ := (SphereTube.tube k).exists_constLink (fun l : Fin n => ((l : ℕ) : ℂ) / n)
    fun i j h => by
      have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
      exact Fin.ext (by exact_mod_cast (div_left_inj' hn).1 h)
  have key : ∀ i j, i < j → L.sphereLinkingNumber i j = k := fun i j hij =>
    (Kirby.ExoticTrace.sphereLinkingNumber_constPoints (SphereTube.tube k) hL hij).trans
      (SphereTube.sphereLinkingNumber_corePair_tube k)
  refine ⟨L, fun i j hij => ?_⟩
  rcases hij.lt_or_gt with h | h
  · exact key i j h
  · rw [sphereLinkingNumber_symm, key j i h]

end Knot.Link
