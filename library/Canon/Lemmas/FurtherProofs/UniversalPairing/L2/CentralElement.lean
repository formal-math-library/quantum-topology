/-
Square summable cocycles of a group with a central element of infinite order.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Isotropy
import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-!
# Cocycles of a group with a central element of infinite order

Let a group `L` act on the square summable functions on a group `X` by right translation along a
homomorphism `L → X`, and let a central element of `L` have an image of infinite order.  Then every
cocycle is a limit of coboundaries, by the mean ergodic theorem, so the pairing of two cocycles
over a two-cycle of `L` is zero.  For the boundary of a three-manifold this says that boundary
tori contribute nothing.

## Main results

* `Canon.ProfiniteBoundary.tendsto_length_average`: averages over an element of infinite order
  tend to zero.
* `Canon.ProfiniteBoundary.linearCombination_tsum_subtype_eq_zero`: the pairing over a stable set
  is zero.
-/

open Filter Topology

noncomputable section

namespace Canon.ProfiniteBoundary

variable {X : Type*} [Group X]

section Ergodic

theorem summable_sq_coe {U : Type*} (u : lp (fun _ : U => ℝ) 2) : Summable fun x => u x ^ 2 := by
  simpa using (lp.memℓp u).summable (by norm_num)

theorem norm_eq_length_coe {U : Type*} (u : lp (fun _ : U => ℝ) 2) : ‖u‖ = length u :=
  norm_eq_length (summable_sq_coe u)

theorem summable_sq_comp_mul_right {v : X → ℝ} (hv : Summable fun x => v x ^ 2) (τ : X) :
    Summable fun x => v (x * τ) ^ 2 :=
  hv.comp_injective (mul_left_injective τ)

/-- Right translation of square summable functions. -/
def rightTranslation (τ : X) : lp (fun _ : X => ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : X => ℝ) 2 where
  toFun v := ⟨fun x => v (x * τ), memℓp_of_summable_sq
    (summable_sq_comp_mul_right (summable_sq_coe v) τ)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    rw [norm_eq_length_coe, norm_eq_length_coe]
    exact congrArg Real.sqrt ((Equiv.mulRight τ).tsum_eq fun x => v x ^ 2)

/-- **The averages of a square summable function over an element of infinite order tend to
zero.** -/
theorem tendsto_length_average {v : X → ℝ} (hv : Summable fun x => v x ^ 2) {τ : X}
    (hτ : ∀ n : ℕ, n ≠ 0 → τ ^ n ≠ 1) :
    Tendsto (fun n : ℕ => length fun x => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, v (x * τ ^ k)) atTop
      (𝓝 0) := by
  let T := (rightTranslation τ).toContinuousLinearMap
  let v' : lp (fun _ : X => ℝ) 2 := ⟨v, memℓp_of_summable_sq hv⟩
  have hT : ∀ (k : ℕ) x, T^[k] v' x = v (x * τ ^ k) := fun k => by
    induction k with
    | zero => simp [v']
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', pow_succ', ← mul_assoc]
      exact ih (x * τ)
  obtain ⟨w, hw, hlim⟩ : ∃ w : lp (fun _ : X => ℝ) 2, T w = w ∧
      Tendsto (birkhoffAverage ℝ T _root_.id · v') atTop (𝓝 w) :=
    ⟨_, LinearMap.mem_eqLocus.1 (Submodule.coe_mem _),
      T.tendsto_birkhoffAverage_orthogonalProjection
        (rightTranslation τ).norm_toContinuousLinearMap_le v'⟩
  -- a square summable function which is invariant under the translation is zero
  have hw0 : w = 0 := by
    have h1 : ∀ x, w (x * τ) = w x := fun x =>
      congrFun (congrArg (fun u : lp (fun _ : X => ℝ) 2 => (u : X → ℝ)) hw) x
    have h2 : ∀ (k : ℕ) x, w (x * τ ^ k) = w x := fun k => by
      induction k with
      | zero => simp
      | succ k ih => exact fun x => by rw [pow_succ, ← mul_assoc, h1, ih]
    refine lp.ext (funext fun x => ?_)
    have hinj : Function.Injective fun k : ℕ => x * τ ^ k := fun m n h => by
      have h := mul_left_cancel h
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hmn | hmn
      · exact hτ (n - m) (Nat.sub_ne_zero_of_lt hmn) (by rw [pow_sub _ hmn.le, ← h, mul_inv_cancel])
      · exact hτ (m - n) (Nat.sub_ne_zero_of_lt hmn) (by rw [pow_sub _ hmn.le, h, mul_inv_cancel])
    have hc := ((summable_sq_coe w).comp_injective hinj).tendsto_atTop_zero
    simp only [Function.comp_def, h2] at hc
    exact pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique tendsto_const_nhds hc)
  rw [hw0] at hlim
  have hn := hlim.norm
  rw [norm_zero] at hn
  refine hn.congr fun n => ?_
  have hcoe : (fun x => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, v (x * τ ^ k)) =
      birkhoffAverage ℝ T _root_.id n v' := by
    funext x
    rw [birkhoffAverage, birkhoffSum, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum,
      Finset.sum_apply, smul_eq_mul]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => (hT k x).symm)
  rw [hcoe, ← norm_eq_length_coe]

end Ergodic

section Cocycle

variable {L : Type*} [Group L] (j : L →* X) {c : L × L →₀ ℝ}
  (hc : ∀ φ : L → ℝ,
    Finsupp.linearCombination ℝ (fun gh => φ gh.1 + φ gh.2 - φ (gh.1 * gh.2)) c = 0)

include hc in
/-- A coboundary pairs to zero with every cocycle, over a two-cycle. -/
theorem linearCombination_coboundary_eq_zero {a : X → ℝ} (ha : Summable fun x => a x ^ 2)
    {z : L → X → ℝ} (hz : ∀ g h x, z (g * h) x = z g x + z h (x * j g))
    (hs : ∀ g, Summable fun x => z g x ^ 2) :
    Finsupp.linearCombination ℝ
      (fun gh => ∑' x, (a (x * j gh.1) - a x) * z gh.2 (x * j gh.1)) c = 0 := by
  rw [← hc fun g => ∑' x, a x * z g x]
  refine LinearMap.congr_fun (congrArg (Finsupp.linearCombination ℝ) (funext fun gh => ?_)) c
  have h1 : ∀ g, Summable fun x => a x * z g x := fun g => (abs_tsum_mul_le ha (hs g)).1
  have h2 : ∀ x, (a (x * j gh.1) - a x) * z gh.2 (x * j gh.1) =
      a (x * j gh.1) * z gh.2 (x * j gh.1) + a x * z gh.1 x - a x * z (gh.1 * gh.2) x :=
    fun x => by rw [hz]; ring
  have h3 := (Equiv.mulRight (j gh.1)).summable_iff.2 (h1 gh.2)
  have h4 := (Equiv.mulRight (j gh.1)).tsum_eq fun x => a x * z gh.2 x
  simp only [Function.comp_def, Equiv.coe_mulRight] at h3 h4
  simp only [h2]
  rw [(h3.add (h1 _)).tsum_sub (h1 _), h3.tsum_add (h1 _), h4, add_comm (∑' x, a x * z gh.2 x)]

include hc in
/-- **Square summable cocycles pair to zero over a two-cycle** of a group with a central element
whose image has infinite order. -/
theorem linearCombination_tsum_eq_zero {t : L} (ht : ∀ g, g * t = t * g)
    (hj : ∀ n : ℕ, n ≠ 0 → j t ^ n ≠ 1) {z z' : L → X → ℝ}
    (hz : ∀ g h x, z (g * h) x = z g x + z h (x * j g))
    (hz' : ∀ g h x, z' (g * h) x = z' g x + z' h (x * j g))
    (hs : ∀ g, Summable fun x => z g x ^ 2) (hs' : ∀ g, Summable fun x => z' g x ^ 2) :
    Finsupp.linearCombination ℝ (fun gh => ∑' x, z gh.1 x * z' gh.2 (x * j gh.1)) c = 0 := by
  -- the averages of the cocycle over the powers of the central element
  let Z : L → lp (fun _ : X => ℝ) 2 := fun g => ⟨z g, memℓp_of_summable_sq (hs g)⟩
  let A : ℕ → lp (fun _ : X => ℝ) 2 := fun n => -((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Z (t ^ k))
  let e : ℕ → L → X → ℝ := fun n g x => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, z g (x * j t ^ k)
  have hA : ∀ n x, A n x = -((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, z (t ^ k) x) := fun n x => by
    rw [lp.coeFn_neg, Pi.neg_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply,
      smul_eq_mul]
  have hpow : ∀ g (k : ℕ), g * t ^ k = t ^ k * g := fun g k =>
    ((show Commute g t from ht g).pow_right k).eq
  -- the cocycle is the sum of a coboundary and a small function
  have he : ∀ n ≠ 0, ∀ g x, z g x = A n (x * j g) - A n x + e n g x := fun n hn g x => by
    have h : ∀ k, z (t ^ k) (x * j g) = z (t ^ k) x + z g (x * j t ^ k) - z g x := fun k => by
      have h1 := hz g (t ^ k) x
      rw [hpow, hz, map_pow] at h1
      linarith
    simp only [hA, h, e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  have hes : ∀ n ≠ 0, ∀ g, Summable fun x => e n g x ^ 2 := fun n hn g => by
    have h := summable_sq_sub (hs g) (summable_sq_sub
      (summable_sq_comp_mul_right (summable_sq_coe (A n)) (j g)) (summable_sq_coe (A n)))
    refine h.congr fun x => ?_
    simp only [Pi.sub_apply]
    rw [he n hn g x]
    ring
  have hB : ∀ n ≠ 0, Finset.sum c.support (fun gh => c gh * ∑' x, e n gh.1 x *
      z' gh.2 (x * j gh.1)) =
      Finsupp.linearCombination ℝ (fun gh => ∑' x, z gh.1 x * z' gh.2 (x * j gh.1)) c :=
    fun n hn => by
    have h0 := linearCombination_coboundary_eq_zero j hc (summable_sq_coe (A n)) hz' hs'
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h0 ⊢
    rw [← zero_add (Finset.sum _ fun gh => c gh * _), ← h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun gh _ => ?_
    have h1 := summable_sq_comp_mul_right (hs' gh.2) (j gh.1)
    have h2 := summable_sq_sub (summable_sq_comp_mul_right (summable_sq_coe (A n)) (j gh.1))
      (summable_sq_coe (A n))
    rw [smul_eq_mul, smul_eq_mul, ← mul_add]
    refine congrArg _ (((abs_tsum_mul_le h2 h1).1.tsum_add
      (abs_tsum_mul_le (hes n hn gh.1) h1).1).symm.trans (tsum_congr fun x => ?_))
    rw [he n hn gh.1 x]
    exact (add_mul _ _ _).symm
  have hlim : Tendsto (fun n => Finset.sum c.support fun gh => c gh * ∑' x, e n gh.1 x *
      z' gh.2 (x * j gh.1)) atTop (𝓝 0) := by
    have h : ∀ gh : L × L, Tendsto (fun n => c gh * ∑' x, e n gh.1 x * z' gh.2 (x * j gh.1)) atTop
        (𝓝 0) := fun gh => by
      have h1 := summable_sq_comp_mul_right (hs' gh.2) (j gh.1)
      have h2 := (tendsto_length_average (hs gh.1) hj).mul_const
        (length fun x => z' gh.2 (x * j gh.1))
      rw [zero_mul] at h2
      have h3 := squeeze_zero_norm' (f := fun n => ∑' x, e n gh.1 x * z' gh.2 (x * j gh.1))
        ((eventually_ne_atTop 0).mono fun n hn => (abs_tsum_mul_le (hes n hn gh.1) h1).2) h2
      simpa using h3.const_mul (c gh)
    simpa using tendsto_finsetSum c.support fun gh _ => h gh
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  exact (eventually_ne_atTop 0).mono fun n hn => (hB n hn).symm

include hc in
/-- **A boundary torus contributes nothing.**  The pairing of two square summable cocycles over a
two-cycle of a group with a central element of infinite order is zero, also over any set of points
which is stable under the group. -/
theorem linearCombination_tsum_subtype_eq_zero {t : L} (ht : ∀ g, g * t = t * g)
    (hj : ∀ n : ℕ, n ≠ 0 → j t ^ n ≠ 1) {z z' : L → X → ℝ}
    (hz : ∀ g h x, z (g * h) x = z g x + z h (x * j g))
    (hz' : ∀ g h x, z' (g * h) x = z' g x + z' h (x * j g))
    (hs : ∀ g, Summable fun x => z g x ^ 2) (hs' : ∀ g, Summable fun x => z' g x ^ 2) {R : Set X}
    (hR : ∀ x g, x * j g ∈ R ↔ x ∈ R) :
    Finsupp.linearCombination ℝ (fun gh => ∑' x : R, z gh.1 x * z' gh.2 (x * j gh.1)) c = 0 := by
  have hcut : ∀ {v : L → X → ℝ}, (∀ g h x, v (g * h) x = v g x + v h (x * j g)) → ∀ g h x,
      R.indicator (v (g * h)) x = R.indicator (v g) x + R.indicator (v h) (x * j g) :=
    fun hv g h x => by
      by_cases hx : x ∈ R <;> simp [hx, hR, hv]
  have hsum : ∀ {v : X → ℝ}, (Summable fun x => v x ^ 2) → Summable fun x => R.indicator v x ^ 2 :=
    fun hv => hv.of_nonneg_of_le (fun _ => sq_nonneg _) fun x => by
      by_cases hx : x ∈ R <;> simp [hx, sq_nonneg]
  rw [← linearCombination_tsum_eq_zero j hc ht hj (hcut hz) (hcut hz') (fun g => hsum (hs g))
    fun g => hsum (hs' g)]
  refine LinearMap.congr_fun (congrArg (Finsupp.linearCombination ℝ) (funext fun gh => ?_)) c
  rw [tsum_subtype R fun x => z gh.1 x * z' gh.2 (x * j gh.1)]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ R <;> simp [hx, hR]

end Cocycle

end Canon.ProfiniteBoundary
