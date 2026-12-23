import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.HalfPlaneBraids
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.PairMotions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ProductLinks

/-!
# The half turn of a small pair

A half turn of two close points of the symmetric configuration brings a bundle of small spheres back
to itself and changes its grading by one.

## Main results

* `SeidelSmith.eventually_linkedAlong_turn`
-/

open Set Function EmbeddedKahler SymplecticKhovanov FurtherProofs.SeidelSmith Filter Topology
open FurtherTheory.SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

variable {n : ℕ}

/-- The half turn of a pair in the symmetric configuration. -/
theorem turn_insertPair (b : Bool) (η : ℝ) :
    turn (insertPair (symmetricPoints n) (-η) η) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ b =
      fun s => movingPair (fun _ k => (symmetricPoints n k : ℂ)) (fun _ => 1)
        (fun s => if b then -s else s) (s, η) := by
  have h (s : ℝ) : pairVector (fun _ => 1) (fun s => if b then -s else s) s =
      Real.cos (Real.pi * s) - (if b then 1 else -1) * Real.sin (Real.pi * s) * Complex.I := by
    rw [pairVector, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    cases b
    · simp
    · simp [Real.sin_neg, Real.cos_neg]
      ring
  funext s k
  simp only [turn, movingPair, Fin.ext_iff, h, insertPair]
  split_ifs <;> first | omega | (simp; ring) | simp

/-- **The half turn of the pair.** -/
theorem eventually_linkedAlong_turn (hn : 1 ≤ n) (b : Bool) {A : Set (Slice n)} {a : Slice n → ℝ}
    (hA : IsExactPath (2 * n) (fun _ => fibre n fun k => (symmetricPoints n k : ℂ)) A fun _ => id)
    (ha : IsGrading (fibreVolume n) A a) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {x : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {h : Path x x},
      HasTrace (turn (insertPair (symmetricPoints n) (-η) η) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ b) h →
      ∀ {b₀ : Slice (n + 1) → ℝ} {α : ℝ},
      IsSumGrading (fun k => (symmetricPoints n k : ℂ)) η A a α b₀ →
        LinkedAlong h (productSphere (fun k => (symmetricPoints n k : ℂ)) η A) b₀
          (productSphere (fun k => (symmetricPoints n k : ℂ)) η A)
          fun y => b₀ y + if b then -1 else 1 := by
  have hs : Injective fun k => (symmetricPoints n k : ℂ) :=
    Complex.ofReal_injective.comp (strictMono_symmetricPoints n).injective
  have hs0 : ∀ k, (symmetricPoints n k : ℂ) ≠ 0 := fun k h => by
    have h1 := one_le_sq_symmetricPoints k
    rw [Complex.ofReal_eq_zero.1 h] at h1
    norm_num at h1
  filter_upwards [eventually_linkedAlong_pairVector (ρ := fun _ => 1)
    (φ := fun s => if b then -s else s) hn contDiff_const (fun _ _ => ⟨hs, hs0⟩) contDiff_const
    (fun _ _ => one_ne_zero) (by cases b; exacts [contDiff_id, contDiff_neg])
    (areJoined_self hA ha)] with η H x h hh b₀ α hb
  have h0 : pairVector (fun _ => 1) (fun s => if b then -s else s) 0 = 1 := by simp [pairVector]
  have h1 : pairVector (fun _ => 1) (fun s => if b then -s else s) 1 = -1 := by
    rw [pairVector, Circle.coe_exp]
    cases b <;> simp [Complex.exp_neg]
  rw [turn_insertPair] at hh
  rw [h0, h1, mul_one, mul_neg_one, productSphere_neg] at H
  obtain ⟨b', ⟨c, q, Φ, f, θ, h2, h3, h4, h5, h6, h7, h8, h9⟩, hb'⟩ := H (p := h) hh hb
  refine ⟨c, q, Φ, f, θ, h2, h3, h4, h5, h6, h7, h8, fun y hy => ?_⟩
  rw [← h9 y hy]
  obtain ⟨Q, hQ, N, hN, ht, hN', h10⟩ := h8 ▸ mem_image_of_mem _ hy
  have h11 := hb'.2 Q hQ (-N) hN.neg (by rw [Matrix.trace_neg, ht, neg_zero]) (by
    rw [neg_mul_neg, hN'])
  rw [smul_neg, neg_smul, neg_neg] at h11
  beta_reduce
  rw [h10, h11, hb.2 Q hQ N hN ht hN']
  simp [add_assoc]

end SeidelSmith
