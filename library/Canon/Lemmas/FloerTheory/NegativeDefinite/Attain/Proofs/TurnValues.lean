/-
Lemmas only: turn values do not depend on the angles and are congruent along one class.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.TurnLifts

/-!
# Turn values along one class

The turn value of a point of the first and third tori depends on the angle on the one turning
circle of the third family only.  Triangles at one top with joined first vertices have turn values
that differ by a multiple of the degree on the one turning circle of the middle family, and a
change that is small beside the degree on that of the third family is none.

## Main results

* `FloerTheory.NegativeDefinite.turnValue_eq_of_angles`: the value of a point.
* `FloerTheory.NegativeDefinite.exists_turnValue_congr`: the values of triangles.
* `FloerTheory.NegativeDefinite.eq_zero_of_turns_le`: a small change is none.
* `FloerTheory.NegativeDefinite.turns_ne_zero`: the turning circle turns.
-/

open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Orientation Manifold3 FarFloer.Signs
open scoped Real unitInterval

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x x' θ v v' : SymmetricProductSpace S d}

omit [RiemannSurface S] [Nonempty S] in
/-- **The value of a point.**  Angles of the same vertices, with one angle on `c l`, give one
value. -/
theorem turnValue_eq_of_angles (ha : IsCurveFamily a) (hc : IsCurveFamily c) (f : C(S, Circle))
    {F H : Fin d → C(ℝ, ℝ)} (hF : ∀ k w, Circle.exp (F k w) = f (a k (Circle.exp w)))
    (hH : ∀ k w, Circle.exp (H k w) = f (c k (Circle.exp w))) (l : Fin d)
    (ha0 : ∀ k, Circle.degree (f.comp ⟨a k, ha.continuous k⟩) = 0)
    (hc0 : ∀ k, k ≠ l → Circle.degree (f.comp ⟨c k, hc.continuous k⟩) = 0)
    {s s' r r' : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) =
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (s' k))))
    (hr : SymmetricProductSpace.mk (fun k => c k (Circle.exp (r k))) =
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (r' k))))
    (hl : r l = r' l) : ∑ k, (F k (s k) - H k (r k)) = ∑ k, (F k (s' k) - H k (r' k)) := by
  choose n hn using exists_turns_of_mk_eq ha hs
  choose n' hn' using exists_turns_of_mk_eq hc hr
  refine Finset.sum_congr rfl fun k _ => ?_
  have eF : F k (s k) = F k (s' k) := by
    rw [hn k, Circle.lift_add_int_mul (f := f.comp ⟨a k, ha.continuous k⟩) (F k).continuous
      (hF k), ha0 k]
    simp
  rcases eq_or_ne k l with rfl | hk
  · rw [eF, hl]
  · rw [eF, hn' k, Circle.lift_add_int_mul (f := f.comp ⟨c k, hc.continuous k⟩)
      (H k).continuous (hH k), hc0 k hk]
    simp

/-- **The values of triangles at joined first vertices** differ by a multiple of the degree on
`b l`. -/
theorem exists_turnValue_congr (ha : IsCurveFamily a) (hb : IsCurveFamily b) (f : C(S, Circle))
    {F H : Fin d → C(ℝ, ℝ)} (hF : ∀ k w, Circle.exp (F k w) = f (a k (Circle.exp w))) (l : Fin d)
    (ha0 : ∀ k, Circle.degree (f.comp ⟨a k, ha.continuous k⟩) = 0)
    (hb0 : ∀ k, k ≠ l → Circle.degree (f.comp ⟨b k, hb.continuous k⟩) = 0)
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x')
    (A : Path x v) (B : Path x θ) (C : Path θ v) (hA : ∀ r, A r ∈ torus (range ∘ a))
    (hB : ∀ r, B r ∈ torus (range ∘ b))
    (A' : Path x' v') (B' : Path x' θ) (C' : Path θ v') (hA' : ∀ r, A' r ∈ torus (range ∘ a))
    (hB' : ∀ r, B' r ∈ torus (range ∘ b))
    (hsum : Circle.displacement (ClassExistence.productMap f) A =
      Circle.displacement (ClassExistence.productMap f) B +
        Circle.displacement (ClassExistence.productMap f) C)
    (hsum' : Circle.displacement (ClassExistence.productMap f) A' =
      Circle.displacement (ClassExistence.productMap f) B' +
        Circle.displacement (ClassExistence.productMap f) C')
    {sx sv sv' e r r' : Fin d → ℝ}
    (hsx : SymmetricProductSpace.mk (fun k => a k (Circle.exp (sx k))) = x)
    (hsv : SymmetricProductSpace.mk (fun k => a k (Circle.exp (sv k))) = v)
    (hsv' : SymmetricProductSpace.mk (fun k => a k (Circle.exp (sv' k))) = v')
    (hCu : Circle.displacement (ClassExistence.productMap f) C =
      (∑ k, (H k (r k) - H k (e k))) / (2 * π))
    (hCu' : Circle.displacement (ClassExistence.productMap f) C' =
      (∑ k, (H k (r' k) - H k (e k))) / (2 * π)) :
    ∃ n : ℤ, ∑ k, (F k (sv' k) - H k (r' k)) - ∑ k, (F k (sv k) - H k (r k)) =
      n * Circle.degree (f.comp ⟨b l, hb.continuous l⟩) * (2 * π) := by
  induction φ using Quot.ind with
  | mk w =>
  obtain ⟨p, q, hp, hq, h⟩ := exists_paths_of_disc w.2
  obtain ⟨n, hn⟩ := exists_turns_of_loop hb (B.symm.trans (q.trans B'))
    (mem_trans (mem_symm hB) (mem_trans hq hB'))
  refine ⟨n l, ?_⟩
  have e₁ := hn f
  rw [Circle.displacement_trans, Circle.displacement_symm, Circle.displacement_trans,
    ← Circle.displacement_homotopic _ h] at e₁
  push_cast at e₁
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l) fun k _ hk => by
    rw [hb0 k hk, Int.cast_zero, mul_zero]] at e₁
  have eA := displacement_eq_of_degree_eq_zero ha f hF ha0 A hA hsx hsv
  have eA' := displacement_eq_of_degree_eq_zero ha f hF ha0 (p.trans A') (mem_trans hp hA')
    hsx hsv'
  rw [Circle.displacement_trans, hsum', hCu'] at eA'
  rw [hsum, hCu] at eA
  simp only [Finset.sum_sub_distrib, sub_div] at eA eA' ⊢
  field_simp at eA eA'
  linear_combination (-1 : ℝ) * eA' + eA + (2 * π) * e₁

/-- **A small change is none.**  If the degree `Q` is within `R / π` of `μ N`, with `N` beyond
`8 R + 8`, whole multiples of `Q` that the twist can explain are `0`. -/
theorem eq_zero_of_turns_le {μ N Q j : ℤ} {R : ℝ} (hμ : μ ≠ 0) (hR : 0 ≤ R)
    (hN : (N : ℝ) < -(8 * R + 8)) (hQ : |(Q : ℝ) - μ * N| * π ≤ R)
    (hj : |(j : ℝ) * Q * (2 * π)| ≤ 2 * π * |(μ : ℝ)| * (-N * (3 / 4)) + 2 * R) : j = 0 := by
  by_contra hne
  have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hμ1 : (1 : ℝ) ≤ |(μ : ℝ)| := by exact_mod_cast Int.one_le_abs hμ
  have hN0 : (N : ℝ) < 0 := by linarith
  have h2 := abs_sub_abs_le_abs_sub ((μ : ℝ) * N) Q
  rw [abs_mul, abs_of_neg hN0, abs_sub_comm] at h2
  rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos] at hj
  have h3 : 2 * (|(Q : ℝ)| * π) ≤ |(j : ℝ)| * |(Q : ℝ)| * (2 * π) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg (abs_nonneg (Q : ℝ)) Real.pi_pos.le)]
  have h4 := mul_le_mul_of_nonneg_right h2 Real.pi_pos.le
  have h5 : (8 * R + 8) * π ≤ |(μ : ℝ)| * -(N : ℝ) * π := by
    refine mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le
    nlinarith [mul_le_mul_of_nonneg_right hμ1 (neg_pos.2 hN0).le]
  have h6 : 8 * R + 8 ≤ (8 * R + 8) * π :=
    le_mul_of_one_le_right (by linarith) (by linarith [Real.two_le_pi])
  linarith

/-- A degree within `R / π` of `μ N` is not zero. -/
theorem turns_ne_zero {μ N Q : ℤ} {R : ℝ} (hμ : μ ≠ 0) (hR : 0 ≤ R)
    (hN : (N : ℝ) < -(8 * R + 8)) (hQ : |(Q : ℝ) - μ * N| * π ≤ R) : Q ≠ 0 := by
  rintro rfl
  refine one_ne_zero (eq_zero_of_turns_le (j := 1) hμ hR hN hQ ?_)
  have hN0 : 0 ≤ -(N : ℝ) := by linarith
  rw [Int.cast_zero, mul_zero, zero_mul, abs_zero]
  positivity

end FloerTheory.NegativeDefinite

end
