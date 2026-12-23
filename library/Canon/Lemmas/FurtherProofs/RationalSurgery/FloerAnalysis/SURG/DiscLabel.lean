/-
The label identity of a disc with its domain.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.PolygonLabel

/-!
# Labels of generators and jumps of the domain of a disc

Along the boundary of a disc the changes of the cut lifts on its two families and the degrees
times the jumps of its domain at the cuts add up to zero.

## Main results

* `FloerAnalysis.Surgery.disc_label_identity`: the identity.
-/

open Set Metric HeegaardFloer
open scoped Real Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- **The identity for discs.**  For a domain of a class from `x` to `y` the changes of the cut
lifts along the two families and the degrees times the jumps at the cuts balance. -/
theorem disc_label_identity {a b : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) {x y : SymmetricProductSpace S d}
    {ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {g : S → ℤ}
    (hg : FloerAnalysis.IsDomain (range ∘ a) (range ∘ b) ψ g) (f : C(S, Circle))
    {Ha Hb : Fin d → ℝ → ℝ} (hHa : ∀ k, IsCircleLift f (a k) (Ha k))
    (hHb : ∀ k, IsCircleLift f (b k) (Hb k)) {na nb : Fin d → ℤ}
    (hna : ∀ k θ, Ha k (θ + 2 * π) = Ha k θ + na k * (2 * π))
    (hnb : ∀ k θ, Hb k (θ + 2 * π) = Hb k θ + nb k * (2 * π))
    (θa θb : Fin d → ℝ) (ja jb : Fin d → ℤ)
    (haoff : ∀ k, na k ≠ 0 → ∀ l, a k (Circle.exp (θa k)) ∉ range (b l))
    (hboff : ∀ k, nb k ≠ 0 → ∀ l, b k (Circle.exp (θb k)) ∉ range (a l))
    (hja : ∀ k, na k ≠ 0 → HasJump g (a k) (θa k) (ja k))
    (hjb : ∀ k, nb k ≠ 0 → HasJump g (b k) (θb k) (jb k)) :
    pointSum a (fun k => cutLift (Ha k) (na k) (θa k)) y -
        pointSum a (fun k => cutLift (Ha k) (na k) (θa k)) x +
      (pointSum b (fun k => cutLift (Hb k) (nb k) (θb k)) x -
        pointSum b (fun k => cutLift (Hb k) (nb k) (θb k)) y) +
      ∑ k, ((na k * ja k : ℤ) + (nb k * jb k : ℤ) : ℝ) * (2 * π) = 0 := by
  classical
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  have hball : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  set time : ℕ → ℝ := fun i => -(π / 2) + i * π with htime
  have h0 : time 0 = -(π / 2) := by simp [htime]
  have h1 : time 1 = π / 2 := by simp only [htime, Nat.cast_one]; ring
  have h2 : time 2 = 3 * π / 2 := by simp only [htime, Nat.cast_ofNat]; ring
  have hπ := Real.pi_pos
  obtain ⟨va, hva⟩ := exists_isBoundaryLift ha (u := u) (t₀ := -(π / 2)) (t₁ := π / 2)
    fun t ht => by
      rw [diskExtension, dif_pos (hball t)]
      exact hu.2.2.1 ⟨_, hball t⟩ (Complex.norm_exp_ofReal_mul_I t)
        (by rw [Complex.exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht)
  obtain ⟨vb, hvb⟩ := exists_isBoundaryLift hb (u := u) (t₀ := π / 2) (t₁ := 3 * π / 2)
    fun t ht => by
      rw [diskExtension, dif_pos (hball t)]
      refine hu.2.2.2 ⟨_, hball t⟩ (Complex.norm_exp_ofReal_mul_I t) ?_
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  have hI : diskExtension u Complex.I = y := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.2.1 _ rfl
  have hmI : diskExtension u (-Complex.I) = x := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.1 _ rfl
  let c : ℕ → Fin d → Circle → S := fun i => if i = 0 then a else b
  let v : ℕ → Fin d → ℝ → ℝ := fun i => if i = 0 then va else vb
  let H : ℕ → Fin d → ℝ → ℝ := fun i => if i = 0 then Ha else Hb
  let n : ℕ → Fin d → ℤ := fun i => if i = 0 then na else nb
  let θ₀ : ℕ → Fin d → ℝ := fun i => if i = 0 then θa else θb
  let j : ℕ → Fin d → ℤ := fun i => if i = 0 then ja else jb
  have key := sum_cutLift_add_jump_eq_zero f (m := 2) le_rfl (t := time)
    (fun i _ => by simp only [htime, Nat.cast_add, Nat.cast_one]; linarith)
    (by rw [h2, h0]; ring) (c := c)
    (fun i hi => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [ha, hb])
    (v := v) (fun i hi => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simpa only [c, v, if_true, h0, zero_add, h1] using hva
      · simpa only [c, v, one_ne_zero, if_false, h1, h2] using hvb)
    (φ := g) (fun w hw => hasWindingAt_of_isDomain hu hg (hw 0 (by omega)) (hw 1 (by omega)))
    (H := H) (fun i hi k => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [hHa k, hHb k]) n θ₀ j
    (fun i hi k hk i' hi' hne l => by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 ∨ i = 1 ∧ i' = 0 := by omega
      exacts [haoff k hk l, hboff k hk l])
    (fun i hi k hk => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [hja k hk, hjb k hk])
  rw [pointSum_eq ha.injective ha.disjoint (fun k => periodic_cutLift (hna k) (θa k))
      (s := fun k => va k (π / 2))
      ((hva.2 _ ⟨by linarith, le_rfl⟩).trans (by rw [ModelDisk.exp_pi_div_two_mul_I', hI])),
    pointSum_eq ha.injective ha.disjoint (fun k => periodic_cutLift (hna k) (θa k))
      (s := fun k => va k (-(π / 2)))
      ((hva.2 _ ⟨le_rfl, by linarith⟩).trans (by rw [ModelDisk.exp_neg_pi_div_two_mul_I, hmI])),
    pointSum_eq hb.injective hb.disjoint (fun k => periodic_cutLift (hnb k) (θb k))
      (s := fun k => vb k (3 * π / 2))
      ((hvb.2 _ ⟨by linarith, le_rfl⟩).trans (by rw [ModelDisk.exp_three_pi_div_two_mul_I, hmI])),
    pointSum_eq hb.injective hb.disjoint (fun k => periodic_cutLift (hnb k) (θb k))
      (s := fun k => vb k (π / 2))
      ((hvb.2 _ ⟨le_rfl, by linarith⟩).trans (by rw [ModelDisk.exp_pi_div_two_mul_I', hI]))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, H, n, θ₀, j, v, if_true,
    one_ne_zero, if_false, h0, h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Int.cast_mul, add_mul] at key ⊢
  linarith

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
