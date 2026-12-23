import Canon.KZ.Holonomy
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Transport

/-!
# Iterated integrals

The iterated integrals in the proof of the invariance of the Kontsevich integral are the official
ones with the functions in the opposite order: there the first function stands at the latest time,
in `KZ.iteratedIntegral` at the earliest.

## Main results

* `Published2.Links.Kontsevich.iterIntegral_eq`
* `Published2.Links.Kontsevich.iteratedIntegral_eq`
-/

namespace Published2.Links.Kontsevich

/-- For all functions `g 0, …, g (k - 1)` and all limits, the iterated integral with `g 0`
outermost, at the latest time, is the official iterated integral of the functions in reverse
order, `g (k - 1), …, g 0`, whose last function is outermost. -/
theorem iterIntegral_eq (t₀ : ℝ) : ∀ {k : ℕ} (g : Fin k → ℝ → ℂ) (t : ℝ),
    Canon.Kontsevich.iterIntegral t₀ g t = KZ.iteratedIntegral k (g ∘ Fin.rev) t₀ t
  | 0, _, _ => rfl
  | k + 1, g, t => by
    rw [Canon.Kontsevich.iterIntegral, KZ.iteratedIntegral]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have h : Fin.init (g ∘ Fin.rev) = Fin.tail g ∘ Fin.rev := funext fun i ↦ by
      simp [Fin.init, Fin.tail, Fin.rev_castSucc]
    simp only [h, iterIntegral_eq t₀ (Fin.tail g) x, Function.comp_apply, Fin.rev_last]
    exact mul_comm _ _

/-- The official iterated integral of `f 0, …, f (k - 1)` is the iterated integral of the proof,
of the functions in reverse order. -/
theorem iteratedIntegral_eq {k : ℕ} (f : Fin k → ℝ → ℂ) (t₀ t : ℝ) :
    KZ.iteratedIntegral k f t₀ t = Canon.Kontsevich.iterIntegral t₀ (f ∘ Fin.rev) t := by
  rw [iterIntegral_eq, Function.comp_assoc, Fin.rev_involutive.comp_self, Function.comp_id]

end Published2.Links.Kontsevich
