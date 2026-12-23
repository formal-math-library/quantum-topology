/-
Linear equations for the angles of ideal tetrahedra.
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Linear equations for the angles of ideal tetrahedra

The angles of ideal tetrahedra form a bounded convex set.  If a linear equation for them has
solutions for all right-hand sides in a box, then for the centre of the box it has a solution that
stays away from the boundary of this set.

## Main result

* `FurtherTheorems.StateIntegral.exists_mem_tetrahedronAngles`
-/

open scoped Matrix Real

namespace FurtherTheorems.StateIntegral

variable {ι : Type*} [Fintype ι]

/-- Two angles of each of some ideal tetrahedra. -/
def tetrahedronAngles (ι : Type*) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | ∀ j, 0 < p.1 j ∧ 0 < p.2 j ∧ p.1 j + p.2 j < π}

omit [Fintype ι] in
theorem convex_tetrahedronAngles : Convex ℝ (tetrahedronAngles ι) := by
  intro p hp q hq s t hs ht hst j
  have h {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < s * u + t * v :=
    convex_Ioi (0 : ℝ) hu hv hs ht hst
  obtain ⟨h1, h2, h3⟩ := hp j
  obtain ⟨h4, h5, h6⟩ := hq j
  refine ⟨h h1 h4, h h2 h5, ?_⟩
  have := h (sub_pos.2 h3) (sub_pos.2 h6)
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination this + π * hst

/-- **Angles far from the ends.**  If a linear equation in the angles of some tetrahedra has
solutions for all right-hand sides near a given one, then for this one it has a solution whose
angles are not too small. -/
theorem exists_mem_tetrahedronAngles (Q : Matrix ι ι ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ N : ℕ, ∀ {κ : ℝ} {c : ι → ℝ}, 0 < κ →
      (∀ s : ι → ℤ, (∀ j, |s j| ≤ N) →
        ∃ p ∈ tetrahedronAngles ι, Q *ᵥ p.1 + p.2 = c + κ • fun j => (s j : ℝ)) →
      ∃ p : (ι → ℝ) × (ι → ℝ), Q *ᵥ p.1 + p.2 = c ∧
        ∀ j, κ * M < p.1 j ∧ κ * M < p.2 j ∧ p.1 j + p.2 j + κ * M < π := by
  classical
  have hπ := Real.pi_pos
  set R : ℝ := π * (1 + ∑ i, ∑ j, |Q i j|) with hR
  have hR₀ : π ≤ R := by
    rw [hR]
    nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (Q i j)]
  have hL {p q : (ι → ℝ) × (ι → ℝ)} (hp : p ∈ tetrahedronAngles ι) (hq : q ∈ tetrahedronAngles ι)
      (j : ι) : |(Q *ᵥ p.1 + p.2 - (Q *ᵥ q.1 + q.2)) j| ≤ R := by
    have h1 (k : ι) : |p.1 k - q.1 k| ≤ π := by
      rw [abs_le]
      constructor <;> linarith [(hp k).1, (hp k).2.1, (hp k).2.2, (hq k).1, (hq k).2.1, (hq k).2.2]
    have h2 : |p.2 j - q.2 j| ≤ π := by
      rw [abs_le]
      constructor <;> linarith [(hp j).1, (hp j).2.1, (hp j).2.2, (hq j).1, (hq j).2.1, (hq j).2.2]
    have h3 : (Q *ᵥ p.1 + p.2 - (Q *ᵥ q.1 + q.2)) j =
        ∑ k, Q j k * (p.1 k - q.1 k) + (p.2 j - q.2 j) := by
      simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, mul_sub,
        Finset.sum_sub_distrib]
      ring
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    have h4 : |∑ k, Q j k * (p.1 k - q.1 k)| ≤ π * ∑ i, ∑ k, |Q i k| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun i => ∑ k, |Q i k|)
          (fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ j)) hπ.le))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, mul_comm π]
      exact mul_le_mul_of_nonneg_left (h1 k) (abs_nonneg _)
    rw [hR]
    linarith
  refine ⟨⌈6 * (M + 1) * R / π⌉₊, fun {κ c} hκ h => ?_⟩
  set N := ⌈6 * (M + 1) * R / π⌉₊ with hN
  have hN₀ : 6 * (M + 1) * R ≤ N * π := (div_le_iff₀ hπ).1 (Nat.le_ceil _)
  obtain ⟨p₀, hp₀, e₀⟩ := h 0 fun j => by simp
  replace e₀ : Q *ᵥ p₀.1 + p₀.2 = c := by
    rw [e₀]
    funext j
    simp
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
  · exact ⟨p₀, e₀, fun j => hι.elim j⟩
  -- the parameter is small
  have hκ₁ : κ * N ≤ R := by
    obtain ⟨p, hp, e⟩ := h (Pi.single j₀ N) fun j => by
      rw [Pi.single_apply]
      split_ifs <;> simp
    have h1 := (le_abs_self _).trans (hL hp hp₀ j₀)
    rw [e, e₀, add_sub_cancel_left] at h1
    simpa using h1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 3 * κ * M / π := ⟨_, rfl⟩
  have hε₀ : 0 ≤ ε := by rw [hε]; positivity
  have hε₁ : ε ≤ 1 / 2 := by
    rw [hε, div_le_iff₀ hπ]
    have h1 : 6 * (M + 1) * κ ≤ π := by
      by_contra! h2
      have h3 : 6 * (M + 1) * R * κ ≤ N * π * κ := mul_le_mul_of_nonneg_right hN₀ hκ.le
      nlinarith
    nlinarith
  -- the box lies in the set of right-hand sides
  have hbox {σ : ι → ℝ} (hσ : ∀ j, |σ j| ≤ N) :
      ∃ p ∈ tetrahedronAngles ι, Q *ᵥ p.1 + p.2 = c + κ • σ := by
    have h1 : Convex ℝ {σ : ι → ℝ | ∃ p ∈ tetrahedronAngles ι, Q *ᵥ p.1 + p.2 = c + κ • σ} := by
      rintro σ ⟨p, hp, e⟩ τ ⟨q, hq, e'⟩ s t hs ht hst
      refine ⟨s • p + t • q, convex_tetrahedronAngles hp hq hs ht hst, ?_⟩
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Matrix.mulVec_add,
        Matrix.mulVec_smul]
      obtain rfl : s = 1 - t := by linarith
      linear_combination (norm := module) (1 - t) • e + t • e'
    have h2 : σ ∈ convexHull ℝ (Set.univ.pi fun _ : ι => ({-(N : ℝ), (N : ℝ)} : Set ℝ)) := by
      rw [convexHull_pi]
      intro j _
      rw [convexHull_pair, segment_eq_Icc (by linarith [Nat.cast_nonneg (α := ℝ) N])]
      exact abs_le.1 (hσ j)
    refine convexHull_min (fun τ hτ => ?_) h1 h2
    have h3 (j : ι) : ∃ n : ℤ, |n| ≤ N ∧ (n : ℝ) = τ j := by
      rcases hτ j trivial with h | h
      · exact ⟨-N, by simp, by rw [h]; simp⟩
      · exact ⟨N, by simp, by rw [h]; simp⟩
    choose s hs hs' using h3
    obtain rfl : (fun j => (s j : ℝ)) = τ := funext hs'
    exact h s hs
  have hc : ((fun _ => π / 3, fun _ => π / 3) : (ι → ℝ) × (ι → ℝ)) ∈ tetrahedronAngles ι := fun j =>
    ⟨by positivity, by positivity, by dsimp only; linarith⟩
  set q : (ι → ℝ) × (ι → ℝ) := (fun _ => π / 3, fun _ => π / 3) with hq
  set w := c - (Q *ᵥ q.1 + q.2) with hw
  have hw' (j : ι) : |w j| ≤ R := by
    have := hL hp₀ hc j
    rwa [e₀] at this
  obtain ⟨p, hp, e⟩ := hbox (σ := (ε / ((1 - ε) * κ)) • w) fun j => by
    have h1 : ε / ((1 - ε) * κ) = 3 * M / (π * (1 - ε)) := by
      have : 1 - ε ≠ 0 := by linarith
      rw [hε]
      field_simp
    have h2 : 0 < π * (1 - ε) := mul_pos hπ (by linarith)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, h1, abs_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ h2]
    have h3 := mul_le_mul_of_nonneg_left (hw' j) (by positivity : 0 ≤ 3 * M)
    have h4 : (N : ℝ) * π * (1 / 2) ≤ N * (π * (1 - ε)) := by
      rw [mul_assoc]
      gcongr
      linarith
    nlinarith
  refine ⟨(1 - ε) • p + ε • q, ?_, fun j => ?_⟩
  · have h1 : (1 - ε) * (κ * (ε / ((1 - ε) * κ))) = ε := by
      have : 1 - ε ≠ 0 := by linarith
      field_simp
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Matrix.mulVec_add,
      Matrix.mulVec_smul]
    have h2 : (1 - ε) • (κ • (ε / ((1 - ε) * κ)) • w) = ε • w := by
      rw [smul_smul, smul_smul, mul_assoc, h1]
    rw [hw] at e h2
    linear_combination (norm := module) (1 - ε) • e + h2
  · obtain ⟨h1, h2, h3⟩ := hp j
    have h4 : ε * (π / 3) = κ * M := by
      rw [hε]
      field_simp
    have h5 : 0 < 1 - ε := by linarith
    have h6 := mul_pos h5 h1
    have h7 := mul_pos h5 h2
    have h8 := mul_pos h5 (sub_pos.2 h3)
    simp only [hq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, h4]
    refine ⟨by linarith, by linarith, ?_⟩
    linear_combination h8 - 3 * h4

end FurtherTheorems.StateIntegral
