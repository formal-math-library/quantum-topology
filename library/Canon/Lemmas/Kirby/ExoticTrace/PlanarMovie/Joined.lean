/-
The levels of the movie of a planar surface are joined.
-/
import Canon.Lemmas.Knot.Concordance.JoinedMaxima

/-!
# The levels of the movie of a planar surface are joined

The slab map of a planar surface has, above its last level, one maximum for each hole, with
pairwise different heights.  So the levels below are joined through the slabs and the signed
count of the critical points between them is minus the number of holes.

## Main results

* `Kirby.ExoticTrace.isJoined_and_euler_eq`: this statement.
-/

open Set Knot

noncomputable section

namespace Kirby.ExoticTrace

/-- For a slab map with Morse height, one critical point in each slab, none below the first
level and `m` maxima of different heights above the last one, whose first level is one circle
and whose last level has at most one circle in each component above it, the levels are joined
and the signed count of the critical points is `-m`. -/
theorem isJoined_and_euler_eq {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {S : Set ℝ}
    (hF : IsSlabMap F S) {N m : ℕ} {t : Fin (N + 1) → ℝ} (hS : Icc (t 0) (t (Fin.last N)) ⊆ S)
    (hM : IsMorseHeight fun p => (F p).2) (ht : StrictMono t) (h0 : 0 < t 0)
    (h1 : t (Fin.last N) < 1)
    (hreg : ∀ j p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ≠ t j) {c : Fin N → ℝ × ℝ}
    (hc : ∀ i, fderiv ℝ (fun p => (F p).2) (c i) = 0 ∧
      (F (c i)).2 ∈ Ioo (t i.castSucc) (t i.succ) ∧
      ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ∈ Icc (t i.castSucc) (t i.succ) →
        ∃ k : ℤ, p = c i + deck k)
    (hbelow : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → ¬ (F p).2 < t 0)
    (q : Fin m → ℝ × ℝ)
    (hq : ∀ j, IsMaxAt (fun p => (F p).2) (q j) ∧ t (Fin.last N) < (F (q j)).2)
    (hinj : Function.Injective fun j => (F (q j)).2)
    (hsurj : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → t (Fin.last N) < (F p).2 →
      ∃ j k, p = q j + deck k)
    (hbot : ∀ p p', (F p).2 = t 0 → (F p').2 = t 0 →
      SlabJoined (fun p => (F p).2) (t 0) (t 0) p p')
    (htop : ∀ p p', (F p).2 = t (Fin.last N) → (F p').2 = t (Fin.last N) →
      SlabJoined (fun p => (F p).2) (t (Fin.last N)) 1 p p' →
      SlabJoined (fun p => (F p).2) (t (Fin.last N)) (t (Fin.last N)) p p') :
    IsSlabChain.IsJoined (fun _ => F) t c ∧
      IsSlabChain.euler (fun _ => F) c = -(m : ℤ) := by
  have hbelow' : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → t 0 ≤ (F p).2 :=
    fun p hp => not_lt.1 (hbelow p hp)
  have hinj' : ∀ j j' (k : ℤ), q j = q j' + deck k → j = j' :=
    fun j j' k h => hinj (by simp only [h, hF.isAnnulusHeight.apply_add_deck])
  exact ⟨hM.isJoined_of_maxima_above hF hS ht h0 h1 hreg hc hbelow' q hq hinj' hsurj hbot htop,
    hM.euler_of_maxima_above hF.isAnnulusHeight ht h0 h1 hreg hc hbelow' q hq hinj' hsurj⟩

end Kirby.ExoticTrace
