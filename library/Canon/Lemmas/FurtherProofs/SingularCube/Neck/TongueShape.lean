/-
The shape of a tongue which leaves a ball.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The shape of a tongue

The tongue is bounded by a paraboloid.  Outside a ball it is seen from a point far out, and near the
ball it is simply connected.

## Main results

* `FurtherProofs.SingularCube.exists_starConvex_tongue`: the tongue outside the ball.
* `FurtherProofs.SingularCube.exists_lens`: the tongue near the ball.
* `FurtherProofs.SingularCube.contractibleSpace_lens`: this part is contractible.
-/

open Metric Set
open scoped Pointwise

noncomputable section

namespace FurtherProofs.SingularCube

variable {m L ρ : ℝ}

/-- A star-shaped compact set has star-shaped neighbourhoods. -/
private theorem exists_isOpen_starConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K U : Set E} (hK : IsCompact K) {x₀ : E} (hs : StarConvex ℝ x₀ K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ S K', IsOpen S ∧ K ⊆ S ∧ StarConvex ℝ x₀ S ∧ IsCompact K' ∧ S ⊆ K' ∧ K' ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨K + ball 0 δ, cthickening δ K, isOpen_ball.add_left, ?_, ?_, hK.cthickening, ?_, hδU⟩
  · rw [add_ball_zero]
    exact self_subset_thickening hδ K
  · have h := hs.add ((convex_ball (0 : E) δ).starConvex (mem_ball_self hδ))
    rwa [add_zero] at h
  · rw [add_ball_zero]
    exact thickening_subset_cthickening δ K

private theorem norm_sq_three (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- Points of the tongue outside the ball. -/
private theorem sub_one_lt_neg {p : EuclideanSpace ℝ (Fin 3)} (hm : 1 < m) (hρ : m < ρ)
    (hp : ρ ≤ ‖p‖) (h0 : p 1 ≤ 0) (h : p 0 ^ 2 + p 2 ^ 2 + p 1 ≤ m) : m - 1 < -p 1 := by
  have h1 := pow_le_pow_left₀ (by linarith) hp 2
  rw [norm_sq_three] at h1
  nlinarith

/-- **The tongue outside the ball** has a star-shaped neighbourhood. -/
theorem exists_starConvex_tongue (hm : 1 < m) (hρ : m < ρ) (hL : 0 < L)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (h : ∀ p : EuclideanSpace ℝ (Fin 3), ρ ≤ ‖p‖ → p 1 ≤ 0 → p 0 ^ 2 + p 2 ^ 2 ≤ m + L →
      p 0 ^ 2 + p 2 ^ 2 + p 1 ≤ m → p ∈ U) :
    ∃ S K x₀, IsOpen S ∧ x₀ ∈ S ∧ StarConvex ℝ x₀ S ∧ IsCompact K ∧ S ⊆ K ∧ K ⊆ U ∧ x₀ 1 < -L ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), ρ ≤ ‖p‖ → p 1 ≤ 0 → -L ≤ p 1 → p 0 ^ 2 + p 2 ^ 2 + p 1 ≤ m →
        p ∈ S := by
  set t := ρ ^ 2 / (m - 1) + L
  have hm' : 0 < m - 1 := sub_pos.2 hm
  have ht : ρ ^ 2 ≤ t * (m - 1) := by
    rw [add_mul, div_mul_cancel₀ _ hm'.ne']
    nlinarith
  have hρt : ρ ≤ t := by nlinarith
  let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (-t)
  have hx₀ : ‖x₀‖ = t := by
    rw [PiLp.norm_single, norm_neg, Real.norm_of_nonneg (by linarith)]
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | p 0 ^ 2 + p 2 ^ 2 ≤ m + L ∧ p 0 ^ 2 + p 2 ^ 2 + p 1 ≤ m ∧ -t ≤ p 1 ∧ p 1 ≤ 0 ∧ ρ ≤ ‖p‖}
  have hK : IsCompact K := by
    have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 2 ^ 2 ≤ m + L} :=
      isClosed_le (by fun_prop) continuous_const
    have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 2 ^ 2 + p 1 ≤ m} :=
      isClosed_le (by fun_prop) continuous_const
    have h3 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | -t ≤ p 1} :=
      isClosed_le continuous_const (by fun_prop)
    have h4 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | p 1 ≤ 0} :=
      isClosed_le (by fun_prop) continuous_const
    have h5 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | ρ ≤ ‖p‖} :=
      isClosed_le continuous_const continuous_norm
    refine isCompact_of_isClosed_isBounded (h1.inter (h2.inter (h3.inter (h4.inter h5))))
      (isBounded_iff_forall_norm_le.2 ⟨m + L + t ^ 2 + 1, fun p hp => ?_⟩)
    obtain ⟨h1, -, h2, h3, -⟩ := hp
    have h4 := norm_sq_three p
    nlinarith [norm_nonneg p]
  have hx₀K : x₀ ∈ K := by
    refine ⟨?_, ?_, ?_, ?_, hρt.trans_eq hx₀.symm⟩ <;> simp [x₀] <;> linarith
  have hs : StarConvex ℝ x₀ K := by
    intro p hp a b ha hb hab
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp
    have h6 := sub_one_lt_neg hm hρ h5 h4 h2
    have h7 (i : Fin 3) : (a • x₀ + b • p) i = a * x₀ i + b * p i := rfl
    have h8 : x₀ 0 = 0 := by simp [x₀]
    have h9 : x₀ 1 = -t := by simp [x₀]
    have h10 : x₀ 2 = 0 := by simp [x₀]
    obtain rfl : a = 1 - b := by linarith
    have h11 : b * b ≤ b := by nlinarith
    have h12 : 0 ≤ p 0 ^ 2 + p 2 ^ 2 := by positivity
    have h13 : b * b * (p 0 ^ 2 + p 2 ^ 2) ≤ b * (p 0 ^ 2 + p 2 ^ 2) := by gcongr
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [h7, h8, h10]
      nlinarith
    · simp only [h7, h8, h9, h10]
      nlinarith
    · simp only [h7, h9]
      nlinarith
    · simp only [h7, h9]
      nlinarith
    · refine (sq_le_sq₀ (by linarith) (norm_nonneg _)).1 ?_
      have h14 := norm_sq_three p
      have h15 := pow_le_pow_left₀ (by linarith) h5 2
      have h16 : ρ ^ 2 ≤ t * -p 1 := ht.trans (by gcongr)
      have h17 := pow_le_pow_left₀ (by linarith) hρt 2
      rw [norm_sq_three]
      simp only [h7, h8, h9, h10]
      have h18 : (1 - b) ^ 2 * ρ ^ 2 ≤ (1 - b) ^ 2 * t ^ 2 := by gcongr
      have h19 : b ^ 2 * ρ ^ 2 ≤ b ^ 2 * ‖p‖ ^ 2 := by gcongr
      have h20 : 2 * (1 - b) * b * ρ ^ 2 ≤ 2 * (1 - b) * b * (t * -p 1) := by gcongr
      rw [h14] at h19
      linarith
  obtain ⟨S, K', hS, hKS, hSs, hK', hSK, hKU⟩ := exists_isOpen_starConvex hK hs hU fun p hp =>
    h p hp.2.2.2.2 hp.2.2.2.1 hp.1 hp.2.1
  have hLt : L < t := lt_add_of_pos_left L (div_pos (by nlinarith) hm')
  exact ⟨S, K', x₀, hS, hKS hx₀K, hSs, hK', hSK, hKU, by simpa [x₀] using hLt, fun p h1 h2 h3 h4 =>
    hKS ⟨by linarith, h4, by linarith, h2, h1⟩⟩

/-- **The tongue near the ball**: a neighbourhood of a part of a sphere contains a lens. -/
theorem exists_lens (hm : 1 < m) (hρ : m < ρ) {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsOpen S)
    (h : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = ρ → p 1 ≤ 0 → p 0 ^ 2 + p 2 ^ 2 + p 1 ≤ m → p ∈ S) :
    ∃ κ > 0, ∃ δ > 0, (∀ p : EuclideanSpace ℝ (Fin 3), ρ - δ < ‖p‖ → ‖p‖ < ρ + δ → p 1 < -κ →
        p ∈ S) ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), ρ ≤ ‖p‖ → p 1 ≤ 0 → p 0 ^ 2 + p 2 ^ 2 + p 1 ≤ m →
        p 1 < -κ := by
  set τ := √(ρ ^ 2 - m + 1 / 4) - 1 / 2
  have hρm : m < ρ ^ 2 := by nlinarith
  have hτ : τ ^ 2 + τ = ρ ^ 2 - m := by
    have := Real.sq_sqrt (show 0 ≤ ρ ^ 2 - m + 1 / 4 by linarith)
    simp only [τ]
    linarith
  have hτ0 : 0 < τ := by
    have := Real.sqrt_lt_sqrt (by norm_num) (show (1 / 2) ^ 2 < ρ ^ 2 - m + 1 / 4 by linarith)
    rw [Real.sqrt_sq (by norm_num)] at this
    exact sub_pos.2 this
  have h1 {p : EuclideanSpace ℝ (Fin 3)} (hp : ρ ≤ ‖p‖) (h0 : p 1 ≤ 0)
      (h : p 0 ^ 2 + p 2 ^ 2 + p 1 ≤ m) : τ ≤ -p 1 := by
    have h2 := pow_le_pow_left₀ (by linarith) hp 2
    rw [norm_sq_three] at h2
    nlinarith
  let f (p : EuclideanSpace ℝ (Fin 3)) : ℝ := max |‖p‖ - ρ| (p 1 + τ)
  obtain ⟨δ, hδ, hδS⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (ρ + 1)).diff
    hS).exists_forall_le' (f := f) (a := 0) (by fun_prop) fun p hp => by
      by_contra! h2
      have h3 := (le_max_left _ _).trans h2
      have h4 := (le_max_right _ _).trans h2
      refine hp.2 (h p (sub_eq_zero.1 (abs_nonpos_iff.1 h3)) (by linarith) ?_)
      have h5 := norm_sq_three p
      rw [sub_eq_zero.1 (abs_nonpos_iff.1 h3)] at h5
      nlinarith
  refine ⟨τ - min (τ / 2) (δ / 2), ?_, min (δ / 2) 1, by positivity, fun p h2 h3 h4 => ?_,
    fun p h2 h3 h4 => ?_⟩
  · linarith [min_le_left (τ / 2) (δ / 2)]
  · by_contra hpS
    have h5 := hδS p ⟨mem_closedBall_zero_iff.2 (by linarith [min_le_right (δ / 2) 1]), hpS⟩
    refine h5.not_gt (max_lt (abs_lt.2 ⟨?_, ?_⟩) ?_)
    · linarith [min_le_left (δ / 2) 1]
    · linarith [min_le_left (δ / 2) 1]
    · linarith [min_le_right (τ / 2) (δ / 2)]
  · have h5 : 0 < min (τ / 2) (δ / 2) := by positivity
    linarith [h1 h2 h3 h4]

/-- **A lens is contractible.** -/
theorem contractibleSpace_lens {a b κ : ℝ} (hκ : 0 < κ) (hκb : κ < b) (hab : a < b) :
    ContractibleSpace {p : EuclideanSpace ℝ (Fin 3) | a < ‖p‖ ∧ ‖p‖ < b ∧ p 1 < -κ} := by
  let g (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[p 0, κ, p 2]
  have hg (p : EuclideanSpace ℝ (Fin 3)) : ‖g p‖ ^ 2 = p 0 ^ 2 + κ ^ 2 + p 2 ^ 2 := norm_sq_three _
  let D : Set (EuclideanSpace ℝ (Fin 3)) := {p | a < p 1 ∧ p 1 < b ∧ ‖g p‖ < p 1}
  have hD : Convex ℝ D := fun p hp q hq s t hs ht hst => by
    have h1 : g (s • p + t • q) = s • g p + t • g q := by
      ext i
      fin_cases i <;> simp [g, ← add_mul, hst]
    have h2 := convex_Ioi (0 : ℝ) (sub_pos.2 hp.2.2) (sub_pos.2 hq.2.2) hs ht hst
    have h3 := norm_add_le (s • g p) (t • g q)
    rw [norm_smul_of_nonneg hs, norm_smul_of_nonneg ht] at h3
    refine ⟨convex_Ioi a hp.1 hq.1 hs ht hst, convex_Iio b hp.2.1 hq.2.1 hs ht hst, ?_⟩
    rw [h1]
    simp at h2 ⊢
    linarith
  let r (p : EuclideanSpace ℝ (Fin 3)) : ℝ := √(p 1 ^ 2 - p 0 ^ 2 - p 2 ^ 2)
  have hr {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ D) :
      κ < r p ∧ ‖!₂[p 0, -r p, p 2]‖ = p 1 := by
    have h1 := pow_lt_pow_left₀ hp.2.2 (norm_nonneg _) two_ne_zero
    rw [hg] at h1
    have h2 : r p ^ 2 = p 1 ^ 2 - p 0 ^ 2 - p 2 ^ 2 := Real.sq_sqrt (by nlinarith)
    refine ⟨lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by linarith), ?_⟩
    refine (pow_left_inj₀ (norm_nonneg _) ((norm_nonneg _).trans_lt hp.2.2).le two_ne_zero).1 ?_
    rw [norm_sq_three]
    simp
    linarith
  have : ContractibleSpace D := by
    obtain ⟨c, hc, hcb⟩ := exists_between (max_lt hab hκb)
    refine hD.contractibleSpace ⟨!₂[0, c, 0], (le_max_left _ _).trans_lt hc, hcb, ?_⟩
    refine lt_of_pow_lt_pow_left₀ 2 (hκ.trans ((le_max_right _ _).trans_lt hc)).le ?_
    rw [hg]
    simpa using pow_lt_pow_left₀ ((le_max_right _ _).trans_lt hc) hκ.le two_ne_zero
  let e : {p : EuclideanSpace ℝ (Fin 3) | a < ‖p‖ ∧ ‖p‖ < b ∧ p 1 < -κ} ≃ₜ D :=
    { toFun p := ⟨!₂[p.1 0, ‖p.1‖, p.1 2], p.2.1, p.2.2.1, by
        refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
        rw [hg]
        simp [norm_sq_three]
        nlinarith [p.2.2.2]⟩
      invFun p := ⟨!₂[p.1 0, -r p, p.1 2], (hr p.2).2 ▸ p.2.1, (hr p.2).2 ▸ p.2.2.1,
        neg_lt_neg (hr p.2).1⟩
      left_inv p := by
        have h1 : r !₂[p.1 0, ‖p.1‖, p.1 2] = -p.1 1 := by
          have h2 := p.2.2.2
          refine (congrArg Real.sqrt ?_).trans (Real.sqrt_sq (by linarith))
          simp [norm_sq_three]
          ring
        ext i
        fin_cases i <;> simp [h1]
      right_inv p := by
        ext i
        fin_cases i <;> simp [hr p.2]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.contractibleSpace

end FurtherProofs.SingularCube
