/-
A diffeomorphism of the projective plane which turns the imbalance into a mean.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Monomial

/-!
# The imbalance as a mean

The homogeneous coordinates of a point of the projective plane are multiplied by positive numbers so
that the new parts of the squared length, as weights of the cube roots of one, have a mean which is
a positive multiple of the opposite of the imbalance.  This is a bijective immersion of the plane.

## Main definitions

* `FurtherProofs.InstantonKnot.Circuit.straighten`: the map.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.sum_share_straighten`: the mean of the new parts.
* `FurtherProofs.InstantonKnot.Circuit.injective_straighten` and
  `FurtherProofs.InstantonKnot.Circuit.surjective_straighten`: the map is bijective.
* `FurtherProofs.InstantonKnot.Circuit.eq_zero_of_mfderiv_straighten`: it is an immersion.
-/

open Kirby (ProjectivePlane)
open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

variable {p : ProjectivePlane} {v : TangentSpace (𝓡 4) p}

/-- A monomial map whose factors do not change along a vector does not collapse it. -/
theorem eq_zero_of_mfderiv_monomial {e : Equiv.Perm (Fin 3)} {r : ProjectivePlane → Fin 3 → ℝ}
    (hr : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Fin 3 → ℝ) r p)
    (h : mfderiv (𝓡 4) 𝓘(ℝ, Fin 3 → ℝ) r p v = 0)
    (h' : mfderiv (𝓡 4) (𝓡 4) (fun q => monomial e (r q) q) p v = 0) : v = 0 := by
  have h1 : HasMFDerivAt (𝓘(ℝ, Fin 3 → ℝ).prod (𝓡 4)) (𝓡 4)
      (fun q : (Fin 3 → ℝ) × ProjectivePlane => monomial e q.1 q.2) (r p, p) _ :=
    ((contMDiff_monomial e).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := HasMFDerivAt.comp (f := fun q => (r q, q)) p h1
    (hr.hasMFDerivAt.prodMk (hasMFDerivAt_id p))
  have h3 := HasMFDerivAt.comp (f := fun q => (r p, q)) p h1
    ((hasMFDerivAt_const (r p) p).prodMk (hasMFDerivAt_id p))
  refine ((monomialDiffeomorph e (r p)).mfderivToContinuousLinearEquiv (by simp) p).injective
    (Eq.trans ?_ (map_zero _).symm)
  refine (congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] _ => L v) h3.mfderiv).trans (Eq.trans ?_ h')
  refine Eq.trans ?_ (congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] _ => L v) h2.mfderiv).symm
  exact congrArg (mfderiv (𝓘(ℝ, Fin 3 → ℝ).prod (𝓡 4)) (𝓡 4)
    (fun q : (Fin 3 → ℝ) × ProjectivePlane => monomial e q.1 q.2) (r p, p)) (Prod.ext h.symm rfl)

/-- The coordinates are multiplied so that the part `s` becomes a multiple of `(2 - s) * s`. -/
def straighten (p : ProjectivePlane) : ProjectivePlane :=
  monomial (Equiv.refl _) (fun i => Real.log (2 - share i p) / 2) p

/-- The sum of the new parts, before they are normalised, is not less than one. -/
theorem one_le_sum_straighten (p : ProjectivePlane) :
    1 ≤ ∑ l, (2 - share l p) * share l p := by
  rw [← sum_share p]
  exact Finset.sum_le_sum fun l _ => le_mul_of_one_le_left (share_nonneg l p)
    (by linarith [share_le_one l p])

theorem share_straighten (j : Fin 3) (p : ProjectivePlane) : share j (straighten p) =
    (2 - share j p) * share j p / ∑ l, (2 - share l p) * share l p := by
  have h (l : Fin 3) : Real.exp (Real.log (2 - share l p) / 2) ^ 2 = 2 - share l p := by
    rw [← Real.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero,
      Real.exp_log (by linarith [share_le_one l p])]
  simp only [straighten, share_monomial, h, Equiv.refl_apply]

/-- **The mean of the new parts** is a negative multiple of the imbalance. -/
theorem sum_share_straighten (p : ProjectivePlane) :
    ∑ k, (share k (straighten p) : ℂ) * root k =
      -imbalance p / (∑ l, (2 - share l p) * share l p : ℝ) := by
  have h (k : Fin 3) : ((2 - share k p) * share k p : ℝ) = 1 - (1 - share k p) ^ 2 := by ring
  rw [eq_div_iff (Complex.ofReal_ne_zero.2 (one_pos.trans_le (one_le_sum_straighten p)).ne'),
    Finset.sum_mul, imbalance, ← zero_sub, ← sum_root, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [share_straighten, mul_right_comm, ← Complex.ofReal_mul,
    div_mul_cancel₀ _ (one_pos.trans_le (one_le_sum_straighten p)).ne', h]
  push_cast
  ring

private theorem contDiffAt_log {s : Fin 3 → ℝ} (hs : ∀ i, s i ≤ 1) :
    ContDiffAt ℝ ∞ (fun (s : Fin 3 → ℝ) i => Real.log (2 - s i) / 2) s :=
  contDiffAt_pi.2 fun i => (ContDiffAt.log (f := fun s : Fin 3 → ℝ => 2 - s i) (by fun_prop)
    (show (0 : ℝ) < 2 - s i by linarith [hs i]).ne').div_const 2

private theorem contMDiff_log : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 3 → ℝ) ∞
    fun p i => Real.log (2 - share i p) / 2 := fun p =>
  (contDiffAt_log fun i => share_le_one i p).contMDiffAt.comp p
    (contMDiff_pi_space.2 contMDiff_share).contMDiffAt

/-- **The map is smooth.** -/
theorem contMDiff_straighten : ContMDiff (𝓡 4) (𝓡 4) ∞ straighten :=
  (contMDiff_monomial _).comp (contMDiff_log.prodMk contMDiff_id)

private theorem share_eq_of_le {p p' : ProjectivePlane} (h : straighten p = straighten p')
    (h' : ∑ l, (2 - share l p) * share l p ≤ ∑ l, (2 - share l p') * share l p') (i : Fin 3) :
    share i p = share i p' := by
  have hN := one_pos.trans_le (one_le_sum_straighten p)
  have h1 (j : Fin 3) (_ : j ∈ Finset.univ) : share j p ≤ share j p' := by
    have h2 := congrArg (share j) h
    rw [share_straighten, share_straighten, div_eq_div_iff hN.ne' (hN.trans_le h').ne'] at h2
    have h3 := mul_nonneg (show 0 ≤ 2 - share j p' by linarith [share_le_one j p'])
      (share_nonneg j p')
    have h4 : (2 - share j p) * share j p ≤ (2 - share j p') * share j p' := by
      by_contra! h5
      nlinarith
    by_contra! h5
    nlinarith [share_le_one j p]
  exact (Finset.sum_eq_sum_iff_of_le h1).1 ((sum_share p).trans (sum_share p').symm) i
    (Finset.mem_univ i)

/-- The map is injective. -/
theorem injective_straighten : Function.Injective straighten := fun p p' h => by
  have h1 (i : Fin 3) : share i p = share i p' :=
    (le_total _ _).elim (fun h' => share_eq_of_le h h' i)
      fun h' => (share_eq_of_le h.symm h' i).symm
  refine (monomialDiffeomorph (.refl _) fun i => Real.log (2 - share i p) / 2).injective
    (h.trans ?_)
  simp only [straighten, h1]
  rfl

/-- The map is surjective. -/
theorem surjective_straighten : Function.Surjective straighten := fun q => by
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => share i q
  have hk' : 0 < share k q := by
    by_contra! h
    refine one_ne_zero ((sum_share q).symm.trans (Finset.sum_eq_zero fun i _ => ?_))
    exact ((hk i).trans h).antisymm (share_nonneg i q)
  obtain ⟨N, hN, h1⟩ : ∃ N ∈ Icc 0 (share k q)⁻¹, ∑ i, √(1 - N * share i q) = 2 := by
    have hc : Continuous fun N : ℝ => ∑ i, √(1 - N * share i q) := by fun_prop
    refine intermediate_value_Icc' (inv_nonneg.2 hk'.le) hc.continuousOn ⟨?_, by norm_num⟩
    have h2 (i : Fin 3) : √(1 - (share k q)⁻¹ * share i q) ≤ 1 :=
      Real.sqrt_le_one.2 (sub_le_self _ (mul_nonneg (inv_nonneg.2 hk'.le) (share_nonneg i q)))
    simp only [sum_eq _ k, inv_mul_cancel₀ hk'.ne', sub_self, Real.sqrt_zero]
    linarith [h2 (k + 1), h2 (k + 2)]
  set s : Fin 3 → ℝ := fun i => 1 - √(1 - N * share i q) with hs
  have h2 (i : Fin 3) : (2 - s i) * s i = N * share i q := by
    have h3 : N * share i q ≤ 1 := (mul_le_mul hN.2 (hk i) (share_nonneg i q)
      (inv_nonneg.2 hk'.le)).trans_eq (inv_mul_cancel₀ hk'.ne')
    have h4 := Real.sq_sqrt (sub_nonneg.2 h3)
    rw [hs]
    linear_combination -h4
  have h3 (i : Fin 3) : 0 < 2 - s i := by
    have := Real.sqrt_nonneg (1 - N * share i q)
    simp only [hs]
    linarith
  have h4 : ∑ i, s i = 1 := by
    simp only [hs, Finset.sum_sub_distrib, h1]
    norm_num
  have h5 : N ≠ 0 := by
    rintro rfl
    norm_num at h1
  have h6 (i : Fin 3) : Real.exp (-(Real.log (2 - s i) / 2)) ^ 2 * share i q = s i / N := by
    rw [← Real.exp_nat_mul, Nat.cast_two, mul_neg, mul_div_cancel₀ _ two_ne_zero, Real.exp_neg,
      Real.exp_log (h3 i)]
    have := (h3 i).ne'
    field_simp
    linarith [h2 i]
  have h7 (i : Fin 3) :
      share i (monomial (.refl _) (fun i => -(Real.log (2 - s i) / 2)) q) = s i := by
    simp only [share_monomial, Equiv.refl_apply, h6, ← Finset.sum_div, h4]
    field_simp
  refine ⟨monomial (.refl _) (fun i => -(Real.log (2 - s i) / 2)) q, ?_⟩
  simp only [straighten, h7, monomial_monomial, Equiv.refl_apply, add_neg_cancel]
  exact monomial_refl

/-- The derivative of the new parts is injective on the vectors with the sum zero. -/
private theorem eq_zero_of_hasFDerivAt {s σ : Fin 3 → ℝ}
    {F' : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hs1 : ∑ i, s i = 1)
    (hσ : ∑ i, σ i = 0)
    (h : HasFDerivAt (fun (s : Fin 3 → ℝ) i => (2 - s i) * s i / ∑ l, (2 - s l) * s l) F' s)
    (h0 : F' σ = 0) : σ = 0 := by
  have h1 (i : Fin 3) : HasDerivAt (fun t : ℝ => (2 - (s + t • σ) i) * (s + t • σ) i)
      (2 * (1 - s i) * σ i) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => (s + t • σ) i) (σ i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (σ i)).const_add (s i)
    refine ((h2.const_sub 2).mul h2).congr_deriv ?_
    simp
    ring
  have h2 : HasDerivAt (fun t : ℝ => ∑ l, (2 - (s + t • σ) l) * (s + t • σ) l)
      (∑ l, 2 * (1 - s l) * σ l) 0 := .fun_sum fun i _ => h1 i
  have hN : 1 ≤ ∑ l, (2 - s l) * s l := by
    rw [← hs1]
    exact Finset.sum_le_sum fun l _ => le_mul_of_one_le_left (hs l).1 (by linarith [(hs l).2])
  have h3 (i : Fin 3) : HasDerivAt (fun t : ℝ => (2 - (s + t • σ) i) * (s + t • σ) i /
      ∑ l, (2 - (s + t • σ) l) * (s + t • σ) l) 0 0 := by
    have h4 : HasDerivAt (fun t : ℝ => s + t • σ) σ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const σ).const_add s
    have h5 := hasDerivAt_pi.1 (h.comp_hasDerivAt_of_eq 0 h4 (by simp)) i
    rwa [h0] at h5
  set μ := ∑ l, 2 * (1 - s l) * σ l
  have h4 (i : Fin 3) : 2 * (1 - s i) * σ i * ∑ l, (2 - s l) * s l = (2 - s i) * s i * μ := by
    have h5 := (h1 i).div h2 (by simpa using (one_pos.trans_le hN).ne')
    have h6 := h5.unique (h3 i)
    simp only [zero_smul, add_zero, div_eq_zero_iff] at h6
    rcases h6 with h6 | h6
    · linarith
    · exact absurd h6 (pow_ne_zero 2 (one_pos.trans_le hN).ne')
  have hN' := one_pos.trans_le hN
  have hμ : μ = 0 := by
    by_cases hk : ∃ k, s k = 1
    · obtain ⟨k, hk⟩ := hk
      have h5 := h4 k
      rw [hk] at h5
      linarith
    · push Not at hk
      have h5 (i : Fin 3) : 0 < 1 - s i := sub_pos.2 ((hs i).2.lt_of_ne (hk i))
      have h6 (i : Fin 3) : σ i = (2 - s i) * s i / (2 * (1 - s i) * ∑ l, (2 - s l) * s l) * μ := by
        rw [div_mul_eq_mul_div, eq_div_iff (mul_pos (mul_pos two_pos (h5 i)) hN').ne', ← h4]
        ring
      rw [Finset.sum_congr rfl fun i _ => h6 i, ← Finset.sum_mul] at hσ
      refine (mul_eq_zero.1 hσ).resolve_left fun h7 => ?_
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => div_nonneg (mul_nonneg (by linarith [hs i])
        (hs i).1) (mul_pos (mul_pos two_pos (h5 i)) hN').le] at h7
      refine one_ne_zero (hs1.symm.trans (Finset.sum_eq_zero fun i hi => ?_))
      have h8 := h7 i hi
      rw [div_eq_zero_iff, mul_eq_zero] at h8
      rcases h8 with (h8 | h8) | h8
      · linarith [(hs i).2]
      · exact h8
      · exact absurd h8 (mul_pos (mul_pos two_pos (h5 i)) hN').ne'
  have h5 (i : Fin 3) (hi : s i ≠ 1) : σ i = 0 := by
    have := h4 i
    rw [hμ, mul_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero] at this
    rcases this with ((h | h) | h) | h
    · norm_num at h
    · exact absurd (sub_eq_zero.1 h).symm hi
    · exact h
    · exact absurd h hN'.ne'
  funext i
  by_cases hi : s i = 1
  · rw [sum_eq _ i] at hs1 hσ
    rw [h5 (i + 1) (by linarith [hs (i + 2)]), h5 (i + 2) (by linarith [hs (i + 1)])] at hσ
    simpa using hσ
  · exact h5 i hi

/-- **The map is an immersion.** -/
theorem eq_zero_of_mfderiv_straighten (h : mfderiv (𝓡 4) (𝓡 4) straighten p v = 0) : v = 0 := by
  have hS : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q i => share i q :=
    contMDiff_pi_space.2 contMDiff_share
  have hN := one_pos.trans_le (one_le_sum_straighten p)
  have hF (i : Fin 3) : ContDiffAt ℝ 1 (fun s : Fin 3 → ℝ => (2 - s i) * s i / ∑ l, (2 - s l) * s l)
      (fun i => share i p) :=
    ContDiffAt.div (by fun_prop) (by fun_prop) hN.ne'
  have hF' := (differentiableAt_pi.2 fun i => (hF i).differentiableAt one_ne_zero).hasFDerivAt
  have hS' := (hS.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
  have h1 := HasMFDerivAt.comp p hF'.hasMFDerivAt hS'
  rw [show (fun (s : Fin 3 → ℝ) i => (2 - s i) * s i / ∑ l, (2 - s l) * s l) ∘
    (fun q i => share i q) = fun q i => share i (straighten q) from
      funext fun q => funext fun i => (share_straighten i q).symm] at h1
  have h2 := HasMFDerivAt.comp p (hS.mdifferentiableAt (x := straighten p) (by simp)).hasMFDerivAt
    (contMDiff_straighten.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
  have h3 := congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] (Fin 3 → ℝ) => L v)
    (hasMFDerivAt_unique h1 h2)
  have h4 := h3.trans ((congrArg (mfderiv (𝓡 4) 𝓘(ℝ, Fin 3 → ℝ) (fun q i => share i q)
    (straighten p)) h).trans (map_zero _))
  have h5 : mfderiv (𝓡 4) 𝓘(ℝ, Fin 3 → ℝ) (fun q i => share i q) p v = (0 : Fin 3 → ℝ) := by
    refine eq_zero_of_hasFDerivAt (fun i => ⟨share_nonneg i p, share_le_one i p⟩) (sum_share p) ?_
      hF' h4
    let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i
    have hL (s : Fin 3 → ℝ) : L s = ∑ i, s i := by simp [L]
    have h6 := HasMFDerivAt.comp p L.hasMFDerivAt hS'
    have h7 : (L ∘ fun q i => share i q) = fun _ => 1 := funext fun q => (hL _).trans (sum_share q)
    rw [h7] at h6
    have h8 : L (mfderiv (𝓡 4) 𝓘(ℝ, Fin 3 → ℝ) (fun q i => share i q) p v) = 0 :=
      congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] ℝ => L v)
        (hasMFDerivAt_unique h6 (hasMFDerivAt_const 1 p))
    exact (hL _).symm.trans h8
  have h6 := HasMFDerivAt.comp p ((contDiffAt_log fun i => share_le_one i p).differentiableAt
    (by simp)).hasFDerivAt.hasMFDerivAt hS'
  refine eq_zero_of_mfderiv_monomial (contMDiff_log.mdifferentiableAt (by simp)) ?_ h
  refine (congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] (Fin 3 → ℝ) => L v) h6.mfderiv).trans ?_
  refine (congrArg (fderiv ℝ (fun (s : Fin 3 → ℝ) i => Real.log (2 - s i) / 2)
    (fun i => share i p)) h5).trans (map_zero _)

end FurtherProofs.InstantonKnot.Circuit
