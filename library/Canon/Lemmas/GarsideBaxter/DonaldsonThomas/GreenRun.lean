import Canon.Cluster.ExchangeMatrix
import Canon.Lemmas.Cluster.GreenRun

/-!
# Green mutations of tropical seeds

When the doubled matrix of a seed is a skew-symmetric form on its vectors, this holds again after
a green mutation.

## Main statements

* `arrows_eq_max`: the arrows are the positive parts of the entries.
* `matrixMutation_green`: one mutation.
-/

open Cluster

namespace GarsideBaxter.DonaldsonThomas

variable {I L : Type*} [DecidableEq I] [AddCommGroup L] {η : L →+ L →+ ℤ} {ε : Matrix I I ℤ}
  {c : I → L}

omit [DecidableEq I] in
/-- The arrows of a seed whose doubled matrix is the form. -/
theorem arrows_eq_max (hη : ∀ a b, η b a = -η a b) (hc : ∀ a b, η (c a) (c b) = 2 * ε a b)
    (k i : I) : GreenRun.arrows (-η) c k i = max 0 (ε i k) := by
  have h := hη (c i) (c k)
  rw [hc, hc] at h
  simp only [GreenRun.arrows, AddMonoidHom.neg_apply, hc]
  omega

/-- The form on a seed after a green mutation is the doubled mutated matrix. -/
theorem matrixMutation_green (hη : ∀ a b, η b a = -η a b)
    (hc : ∀ a b, η (c a) (c b) = 2 * ε a b) (k a b : I) :
    η (GreenRun.step (-η) c k a) (GreenRun.step (-η) c k b) =
      2 * matrixMutation id ε k a b := by
  have hs : ∀ i j, ε j i = -ε i j := fun i j => by
    have h := hη (c i) (c j)
    rw [hc, hc] at h
    omega
  have hkk : ε k k = 0 := by have := hs k k; omega
  by_cases ha : a = k <;> by_cases hb : b = k
  · simp [ha, hb, hc, matrixMutation, hkk]
  · simp [ha, hc, matrixMutation, hkk, GreenRun.step_of_ne _ _ hb]
  · simp [hb, hc, matrixMutation, hkk, GreenRun.step_of_ne _ _ ha]
  · simp only [matrixMutation, id, Matrix.of_apply, ha, hb, or_self, if_false,
      GreenRun.step_of_ne _ _ ha, GreenRun.step_of_ne _ _ hb, map_add, map_zsmul,
      AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul, hc,
      arrows_eq_max hη hc, hkk]
    rw [hs b k]
    rcases le_total (ε a k) 0 with h1 | h1 <;> rcases le_total (ε b k) 0 with h2 | h2 <;>
      simp only [max_eq_left, max_eq_right, h1, h2, abs_neg, abs_of_nonpos, abs_of_nonneg] <;>
      ring_nf <;> omega

end GarsideBaxter.DonaldsonThomas
