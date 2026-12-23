/-
A group-like series of chord diagrams is fixed by its unframed part and its term of degree one.
-/
import Canon.Kontsevich.Framed
import Canon.Lemmas.ChordDiagram.SplitDeframe
import Canon.Lemmas.Kontsevich.FramedTerms

/-!
# The splitting of the framing off a group-like series

A group-like series `G` of chord diagrams on `k` circles is the lift of its unframed part with
`exp (x_c Θ)` joined to every circle `c`, where `x_c` is the coefficient in degree one of the
chord with both feet on `c`. So a framed integral may be recognised from the unframed integral
and the term of degree one.

## Main results

* `Kontsevich.eq_foldr_expTheta_toFramed`: the splitting.
* `Kontsevich.eq_framedIntegral_of_comul`: recognition of the framed integral of a link.
-/

open scoped Manifold TensorProduct
open Finset

noncomputable section

namespace Kontsevich

open ChordDiagram

/-- The exponential series of the diagram with one chord turns sums into products. -/
theorem framedIntegral.expTheta_add (a b : ℂ) :
    framedIntegral.expTheta (a + b) = framedIntegral.expTheta a * framedIntegral.expTheta b := by
  funext n
  apply Subtype.ext
  rw [Space.Completed.mul_apply]
  change ((a + b) ^ n / (n.factorial : ℂ)) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ n
    = ∑ p ∈ antidiagonal n,
        ((a ^ p.1 / (p.1.factorial : ℂ)) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ p.1)
          * ((b ^ p.2 / (p.2.factorial : ℂ))
            • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ p.2)
  have h : ∀ p ∈ antidiagonal n,
      ((a ^ p.1 / (p.1.factorial : ℂ)) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ p.1)
          * ((b ^ p.2 / (p.2.factorial : ℂ))
            • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ p.2)
        = ((n.choose p.1 : ℂ) * a ^ p.1 * b ^ p.2 / (n.factorial : ℂ))
            • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ n := by
    rintro ⟨p, q⟩ hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    subst hp
    rw [smul_mul_smul_comm, ← pow_add, Nat.cast_add_choose]
    congr 1
    have h1 : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
    have h2 : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
    have h3 : ((p + q).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (p + q).factorial_ne_zero
    field_simp
  rw [Finset.sum_congr rfl h, ← Finset.sum_smul, ← Finset.sum_div]
  congr 2
  rw [(Commute.all a b).add_pow', Finset.sum_congr rfl fun p _ => ?_]
  rw [nsmul_eq_mul, mul_assoc]

/-- **Splitting off the framing.** A series of chord diagrams with coproduct `G ⊗ G` that begins
with the diagram without chords is the lift of its unframed part with `exp (x c Θ)` joined to
every circle `c`, where `x c` is the coefficient in degree one of the chord on `c`. -/
theorem eq_foldr_expTheta_toFramed {k : ℕ} (G : Space.Completed ℂ k)
    (h0 : (G 0 : Space ℂ k) = Space.ofWords ℂ fun _ => [])
    (hG : ∀ n, comul ℂ k (G n : Space ℂ k)
      = ∑ p ∈ antidiagonal n, (G p.1 : Space ℂ k) ⊗ₜ[ℂ] (G p.2 : Space ℂ k))
    (x : Fin k → ℂ) (hx : ∀ c, onlyOn ℂ c (fun _ => (1 : ℂ)) (G 1 : Space ℂ k) = x c) :
    G = (List.finRange k).foldr
      (fun c y => Space.Completed.connectedSum c (framedIntegral.expTheta (x c)) y)
      (framedIntegral.toFramed (Space.Completed.toReduced ℂ k G)) := by
  have hlift : framedIntegral.toFramed (Space.Completed.toReduced ℂ k G)
      = (List.finRange k).foldr
          (fun c y => Space.Completed.connectedSum c (framedIntegral.expTheta (-x c)) y) G := by
    funext n
    apply Subtype.ext
    refine (unframedSection_toReduced ℂ (G n : Space ℂ k)).trans ?_
    refine deframe_apply_of_comul G h0 hG x hx (fun c => framedIntegral.expTheta (-x c))
      (fun c m => ?_) n
    change ((-x c) ^ m / (m.factorial : ℂ)) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ m
      = (x c ^ m / (m.factorial : ℂ)) •
          (-Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide))) ^ m
    rw [← neg_one_smul ℂ (Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide))), smul_pow, smul_smul,
      neg_pow]
    congr 1
    ring
  rw [hlift, ← Space.Completed.foldr_connectedSum_mul]
  have h1 : ∀ c, framedIntegral.expTheta (x c) * framedIntegral.expTheta (-x c) = 1 := fun c => by
    rw [← framedIntegral.expTheta_add, add_neg_cancel]
    funext d
    apply Subtype.ext
    rw [Space.Completed.one_apply]
    change ((0 : ℂ) ^ d / (d.factorial : ℂ))
      • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d = _
    rcases d with _ | d
    · rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, if_pos rfl]
    · rw [zero_pow (Nat.succ_ne_zero d), zero_div, zero_smul, if_neg (Nat.succ_ne_zero d)]
  simp only [h1]
  induction List.finRange k with
  | nil => rfl
  | cons c l ih => rw [List.foldr_cons, ← ih, Space.Completed.connectedSum_one]

/-- **Recognition of the framed integral.** A series with coproduct `G ⊗ G` that begins with the
diagram without chords, whose unframed part is the Kontsevich integral of `L` and in whose term
of degree one the chord on the circle `c` has the coefficient `w c / 2`, is the framed integral
of `L` with the framing numbers `w`. -/
theorem eq_framedIntegral_of_comul {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (w : Fin k → ℤ) (G : Space.Completed ℂ k)
    (h0 : (G 0 : Space ℂ k) = Space.ofWords ℂ fun _ => [])
    (hG : ∀ n, comul ℂ k (G n : Space ℂ k)
      = ∑ p ∈ antidiagonal n, (G p.1 : Space ℂ k) ⊗ₜ[ℂ] (G p.2 : Space ℂ k))
    (hw : ∀ c, onlyOn ℂ c (fun _ => (1 : ℂ)) (G 1 : Space ℂ k) = (w c : ℂ) / 2)
    (hL : Space.Completed.toReduced ℂ k G = integral L) :
    G = framedIntegral L w := by
  rw [framedIntegral, ← hL]
  exact eq_foldr_expTheta_toFramed G h0 hG _ hw

end Kontsevich

end
