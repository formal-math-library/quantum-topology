/-
The stable manifold theorem for a family of zeros.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.OrbitEquation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.SmoothRoot

/-!
# The stable manifold theorem for a family of zeros

Let a smooth field vanish at the points `κ p`, and let its derivative at one of them be
diagonalisable over the reals.  The orbits that converge exponentially to `κ p` form a smooth family
in `p` and in the value of a linear map that is one to one on the sum of the eigenspaces of the
negative eigenvalues.

## Main results

* `FurtherProofs.SeidelSmith.exists_stableGraph`: in coordinates.
* `FurtherProofs.SeidelSmith.exists_stableOrbits`: in a vector space.
-/

open Filter Metric Set
open scoped BoundedContinuousFunction ContDiff Topology

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Fintype ι]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] {Y : (ι → ℝ) → ι → ℝ} {κ : P → ι → ℝ}
  {ν : P → (ι → ℝ) →L[ℝ] N} {I : N →L[ℝ] ι → ℝ} {a : ι → ℝ} {η r : ℝ}

variable {c : ℝ} (hc : 0 < c) (hb : ∀ i, c ≤ |η + a i|)

/-- A solution of the equation gives an orbit of the field. -/
theorem hasDerivAt_of_orbitEquation [FiniteDimensional ℝ P]
    (hg : FloerAnalysis.IsSmoothFibreFamily (fun t => meanSlope Y κ (weight η t)) r)
    (hY : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : P × (ι → ℝ)) r, ContDiffAt ℝ ∞ Y (κ z.1 + σ • z.2))
    (hη : 0 < η) {z : (P × N) × (ℝ →ᵇ ι → ℝ)} (hz : ‖z‖ < r) (h0 : Y (κ z.1.1) = 0)
    (h : orbitEquation Y κ ν I a η (duhamelOp hc hb) z = 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => κ z.1.1 + Real.exp (-η * t) • z.2 t)
      (Y (κ z.1.1 + Real.exp (-η * t) • z.2 t)) t := by
  set q : ℝ →ᵇ ι → ℝ := FloerAnalysis.fibreMap (fun t => meanSlope Y κ (weight η t))
    (pairOp P (ι → ℝ) (z.1.1, z.2)) - scaleOp a z.2 with hq
  have hzn : ‖pairOp P (ι → ℝ) (z.1.1, z.2)‖ < r := by
    refine ((pairOp P (ι → ℝ)).le_of_opNorm_le
      (LinearMap.mkContinuous_norm_le _ zero_le_one _) _).trans_lt ?_
    rw [one_mul]
    exact (max_le_max (norm_fst_le z.1) le_rfl).trans_lt hz
  have hqi : ∀ t i, q t i = meanSlope Y κ (weight η t) (z.1.1, z.2 t) i - a i * z.2 t i :=
    fun t i => by
      rw [hq, BoundedContinuousFunction.sub_apply, Pi.sub_apply, hg.fibreMap_apply hzn]
      rfl
  obtain ⟨ξ, hξ⟩ : ∃ ξ, z.2 = expOp (fun i => η + a i) ξ + duhamelOp hc hb q :=
    ⟨_, by rw [orbitEquation, sub_sub, sub_eq_zero] at h; exact h⟩
  have hw : ∀ i, HasDerivAt (fun t => z.2 t i) ((η + a i) * z.2 t i + q t i) t := fun i => by
    have hqc : Continuous fun t => q t i := (continuous_apply i).comp q.continuous
    have h1 : HasDerivAt (fun t => (if 0 < η + a i then 0 else Real.exp ((η + a i) * t) * ξ i) +
        duhamel (η + a i) (fun t => q t i) t) ((η + a i) * z.2 t i + q t i) t := by
      have h2 := hasDerivAt_duhamel (η + a i) hqc t
      rw [hξ, BoundedContinuousFunction.add_apply, Pi.add_apply, expOp_apply, duhamelOp_apply,
        max_eq_left ht.le]
      split_ifs with h3
      · refine ((hasDerivAt_const t (0 : ℝ)).add h2).congr_deriv ?_
        simp
      · refine ((hasDerivAt_exp_smul (η + a i) (ξ i) t).add h2).congr_deriv ?_
        simp only [smul_eq_mul]
        ring
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with t ht
    rw [hξ, BoundedContinuousFunction.add_apply, Pi.add_apply, expOp_apply, duhamelOp_apply,
      max_eq_left (le_of_lt ht)]
  have he : HasDerivAt (fun t => Real.exp (-η * t)) (-η * Real.exp (-η * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-η)).exp
  have hv := smul_meanSlope (Y := Y) (κ := κ) (σ := weight η t) (z := (z.1.1, z.2 t))
    fun ρ hρ => hY _ ?_ _ ?_
  · rw [h0, sub_zero, weight_of_nonneg ht.le] at hv
    rw [← hv]
    refine (HasDerivAt.const_add (κ z.1.1) (he.smul (hasDerivAt_pi.2 hw))).congr_deriv ?_
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hqi, weight_of_nonneg ht.le]
    ring
  · have := weight_mem hη t
    exact ⟨mul_nonneg hρ.1 this.1, mul_le_one₀ hρ.2 this.1 this.2⟩
  · exact mem_ball_zero_iff.2 (((pairOp P (ι → ℝ) (z.1.1, z.2)).norm_coe_le_norm t).trans_lt hzn)

/-- At the start the operator of the linear equation gives no part along the negative
eigenvalues. -/
theorem expOp_apply_zero_of_orbitEquation (hI : ∀ n i, 0 < η + a i → I n i = 0)
    (hν : ∀ n, ν 0 (I n) = n) {z : (P × N) × (ℝ →ᵇ ι → ℝ)}
    (h : orbitEquation Y κ ν I a η (duhamelOp hc hb) z = 0) : ν z.1.1 (z.2 0) = z.1.2 := by
  set ξ := I (z.1.2 - ν z.1.1 (z.2 0) + ν 0 (expOp (fun i => η + a i) (z.2 0) 0)) with hξ
  have h1 : expOp (fun i => η + a i) (z.2 0) 0 = ξ := by
    rw [orbitEquation, sub_sub, sub_eq_zero] at h
    ext i
    rw [expOp_apply]
    split_ifs with hi
    · exact (hI _ i hi).symm
    · rw [h, BoundedContinuousFunction.add_apply, Pi.add_apply, expOp_apply, if_neg hi,
        duhamelOp_apply]
      simp [duhamel, hi, hξ]
  have h2 := congrArg (ν 0) h1
  rw [hξ, hν] at h2
  exact (sub_eq_zero.1 (by simpa using h2.symm)).symm

/-- An orbit of the field that converges exponentially to a zero gives a solution of the
equation. -/
theorem exists_orbitEquation_eq_zero [FiniteDimensional ℝ P]
    (hg : FloerAnalysis.IsSmoothFibreFamily (fun t => meanSlope Y κ (weight η t)) r)
    (hY : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : P × (ι → ℝ)) r, ContDiffAt ℝ ∞ Y (κ z.1 + σ • z.2))
    (hη : 0 < η) (hI : ∀ x : ι → ℝ, (∀ i, 0 < η + a i → x i = 0) → I (ν 0 x) = x) {p : P}
    (hp : ‖p‖ < r) (h0 : Y (κ p) = 0) {δ : ℝ} (hδ : δ < r) {x : ℝ → ι → ℝ}
    (hx : ∀ t, 0 < t → HasDerivAt x (Y (x t)) t) (hxc : ContinuousOn x (Ici 0))
    (hxb : ∀ t, 0 ≤ t → ‖x t - κ p‖ ≤ δ * Real.exp (-η * t)) :
    ∃ w : ℝ →ᵇ ι → ℝ, ‖w‖ ≤ δ ∧ (∀ t, 0 ≤ t → x t = κ p + Real.exp (-η * t) • w t) ∧
      orbitEquation Y κ ν I a η (duhamelOp hc hb) ((p, ν p (w 0)), w) = 0 := by
  have hexp : ∀ t, Real.exp (-η * t) * Real.exp (η * t) = 1 := fun t => by
    rw [← Real.exp_add]
    simp
  have hδ0 : 0 ≤ δ := by simpa using (norm_nonneg _).trans (hxb 0 le_rfl)
  have hwb : ∀ t, ‖Real.exp (η * max t 0) • (x (max t 0) - κ p)‖ ≤ δ := fun t => by
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    refine (mul_le_mul_of_nonneg_left (hxb _ (le_max_right t 0)) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, mul_comm (Real.exp (η * _)), hexp, mul_one]
  let w : ℝ →ᵇ ι → ℝ := .ofNormedAddCommGroup
    (fun t => Real.exp (η * max t 0) • (x (max t 0) - κ p))
    (by
      have h1 : Continuous fun t => x (max t 0) :=
        hxc.comp_continuous (by fun_prop) fun t => le_max_right t 0
      have h2 : Continuous fun t => Real.exp (η * max t 0) := by fun_prop
      exact h2.smul (h1.sub continuous_const)) δ hwb
  have hwt : ∀ t, w t = Real.exp (η * max t 0) • (x (max t 0) - κ p) := fun t => rfl
  have hwx : ∀ t, 0 ≤ t → x t = κ p + Real.exp (-η * t) • w t := fun t ht => by
    rw [hwt, max_eq_left ht, smul_smul, hexp, one_smul, add_sub_cancel]
  have hwn : ‖w‖ ≤ δ := (BoundedContinuousFunction.norm_le hδ0).2 hwb
  refine ⟨w, hwn, hwx, ?_⟩
  set q : ℝ →ᵇ ι → ℝ := FloerAnalysis.fibreMap (fun t => meanSlope Y κ (weight η t))
    (pairOp P (ι → ℝ) (p, w)) - scaleOp a w with hq
  have hzn : ‖pairOp P (ι → ℝ) (p, w)‖ < r := by
    refine ((pairOp P (ι → ℝ)).le_of_opNorm_le
      (LinearMap.mkContinuous_norm_le _ zero_le_one _) _).trans_lt ?_
    rw [one_mul]
    exact max_lt hp (hwn.trans_lt hδ)
  have hqi : ∀ t i, q t i = meanSlope Y κ (weight η t) (p, w t) i - a i * w t i := fun t i => by
    rw [hq, BoundedContinuousFunction.sub_apply, Pi.sub_apply, hg.fibreMap_apply hzn]
    rfl
  have hd : ∀ i t, 0 < t → HasDerivAt (fun t => w t i) ((η + a i) • w t i + q t i) t :=
    fun i t ht => by
    have he : HasDerivAt (fun t => Real.exp (η * t)) (η * Real.exp (η * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul η).exp
    have hm := smul_meanSlope (Y := Y) (κ := κ) (σ := weight η t) (z := (p, w t))
      fun ρ hρ => hY _ ⟨mul_nonneg hρ.1 (weight_mem hη t).1,
        mul_le_one₀ hρ.2 (weight_mem hη t).1 (weight_mem hη t).2⟩ _
        (mem_ball_zero_iff.2 (((pairOp P (ι → ℝ) (p, w)).norm_coe_le_norm t).trans_lt hzn))
    rw [h0, sub_zero, weight_of_nonneg ht.le, ← hwx t ht.le] at hm
    have h1 : HasDerivAt w (η • w t + meanSlope Y κ (weight η t) (p, w t)) t := by
      refine ((he.smul ((hx t ht).sub_const (κ p))).congr_deriv ?_).congr_of_eventuallyEq ?_
      · rw [← hm, smul_smul, mul_comm (Real.exp (η * t)), hexp, one_smul, hwt, max_eq_left ht.le,
          weight_of_nonneg ht.le, smul_smul, add_comm]
      · filter_upwards [lt_mem_nhds ht] with t ht
        rw [hwt, max_eq_left (le_of_lt ht)]
        rfl
    refine (hasDerivAt_pi.1 h1 i).congr_deriv ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hqi]
    ring
  have key : ∀ i t, w t i = expOp (fun i => η + a i) (w 0) t i + duhamelOp hc hb q t i :=
    fun i t => by
    have h1 := eq_duhamel (a := η + a i) (h := fun t => q t i) (w := fun t => w t i)
      ((continuous_apply i).comp q.continuous)
      (fun t => (norm_le_pi_norm (q t) i).trans (q.norm_coe_le_norm t))
      (fun t _ => (norm_le_pi_norm (w t) i).trans (w.norm_coe_le_norm t))
      ((continuous_apply i).comp w.continuous).continuousOn (hd i) (le_max_right t 0)
    rw [expOp_apply, duhamelOp_apply, ← smul_eq_mul, ← h1, hwt t, hwt (max t 0),
      max_eq_left (le_max_right t 0)]
  have hS : ∀ i, 0 < η + a i → expOp (fun i => η + a i) (w 0) 0 i = 0 := fun i hi => by
    rw [expOp_apply, if_pos hi]
  rw [orbitEquation, sub_self, zero_add, hI _ hS, sub_sub, sub_eq_zero]
  ext t i
  rw [key, BoundedContinuousFunction.add_apply, Pi.add_apply]
  congr 1
  simp only [expOp_apply]
  split_ifs <;> simp

/-- Numbers that are not zero are bounded away from zero. -/
theorem exists_le_abs {b : ι → ℝ} (hb : ∀ i, b i ≠ 0) : ∃ c > 0, ∀ i, c ≤ |b i| := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => h.elim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min fun i => |b i|
    exact ⟨|b i|, abs_pos.2 (hb i), hi⟩

/-- **The stable graph.**  Let the field `Y` vanish at the points `κ p`, and let its derivative at
`κ 0` be diagonal with the eigenvalues `a i`.  Near zero the orbits that converge exponentially to
`κ p` are given by the value `v` of `ν p` at their start, where `ν 0` is one to one on the sum of
the eigenspaces of the negative eigenvalues, and they depend smoothly on `p` and `v`. -/
theorem exists_stableGraph [FiniteDimensional ℝ P] [FiniteDimensional ℝ N] (hη : 0 < η)
    (ha : ∀ i, a i < -η ∨ 0 ≤ a i) (hY : ∀ᶠ y in 𝓝 (κ 0), ContDiffAt ℝ ∞ Y y)
    (hκ : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ κ p) (hν : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ ν p)
    (h0 : ∀ᶠ p in 𝓝 0, Y (κ p) = 0) (hA : ∀ x i, fderiv ℝ Y (κ 0) x i = a i * x i)
    (hI₁ : ∀ n i, 0 ≤ a i → I n i = 0) (hI₂ : ∀ n, ν 0 (I n) = n)
    (hI₃ : ∀ x : ι → ℝ, (∀ i, 0 ≤ a i → x i = 0) → I (ν 0 x) = x) :
    ∃ w : P × N → ℝ →ᵇ ι → ℝ, w 0 = 0 ∧ (∀ z, fderiv ℝ w 0 z 0 = I z.2) ∧
      (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ w z ∧ ν z.1 (w z 0) = z.2 ∧ ∀ t, 0 < t →
        HasDerivAt (fun t => κ z.1 + Real.exp (-η * t) • w z t)
          (Y (κ z.1 + Real.exp (-η * t) • w z t)) t) ∧
      ∃ δ > 0, ∀ p : P, ‖p‖ < δ → ∀ x : ℝ → ι → ℝ, (∀ t, 0 < t → HasDerivAt x (Y (x t)) t) →
        ContinuousOn x (Ici 0) → (∀ t, 0 ≤ t → ‖x t - κ p‖ ≤ δ * Real.exp (-η * t)) →
          ∀ t, 0 ≤ t → x t = κ p + Real.exp (-η * t) • w (p, ν p (x 0 - κ p)) t := by
  have := FiniteDimensional.complete ℝ P
  have := FiniteDimensional.complete ℝ N
  have hb' : ∀ i, 0 < η + a i ↔ 0 ≤ a i := fun i =>
    ⟨fun h => (ha i).resolve_left fun h' => by linarith, fun h => by linarith⟩
  obtain ⟨c, hc, hb⟩ := exists_le_abs (b := fun i => η + a i) fun i h => by
    rcases ha i with h' | h' <;> linarith
  obtain ⟨r, hr, hYr, hg⟩ := exists_isSmoothFibreFamily hη hY hκ
  set Φ := orbitEquation Y κ ν I a η (duhamelOp hc hb) with hΦ
  have hd0 := fderiv_orbitEquation_zero (I := I) (η := η) (D := duhamelOp hc hb) hr hg
    hκ.self_of_nhds hY.self_of_nhds hν.self_of_nhds hA
  have hS : ∀ x : ι → ℝ, I (ν 0 (expOp (fun i => η + a i) x 0)) = expOp (fun i => η + a i) x 0 :=
    fun x => hI₃ _ fun i hi => by rw [expOp_apply, if_pos ((hb' i).2 hi)]
  have hSI : ∀ n, expOp (fun i => η + a i) (I n) 0 = I n := fun n => by
    ext i
    rw [expOp_apply]
    split_ifs with hi
    · exact (hI₁ n i ((hb' i).1 hi)).symm
    · simp
  have hsmooth : ∀ᶠ z in 𝓝 ((0 : P × N), (0 : ℝ →ᵇ ι → ℝ)), ContDiffAt ℝ ∞ Φ z := by
    have h1 : Tendsto (fun z : (P × N) × (ℝ →ᵇ ι → ℝ) => z.1.1)
        (𝓝 ((0 : P × N), (0 : ℝ →ᵇ ι → ℝ))) (𝓝 0) :=
      (continuous_fst.comp continuous_fst).tendsto' _ _ rfl
    filter_upwards [h1.eventually hν, ball_mem_nhds (0 : (P × N) × (ℝ →ᵇ ι → ℝ)) hr] with z hz hz'
    exact contDiffAt_orbitEquation hg hz (mem_ball_zero_iff.1 hz')
  have hzero : Φ ((0 : P × N), (0 : ℝ →ᵇ ι → ℝ)) = 0 := by
    have h1 : FloerAnalysis.fibreMap (fun t => meanSlope Y κ (weight η t))
        (pairOp P (ι → ℝ) (0, 0)) = 0 := by
      rw [show ((0 : P), (0 : ℝ →ᵇ ι → ℝ)) = 0 from rfl, map_zero]
      ext t
      rw [hg.fibreMap_apply (by simpa using hr)]
      simp [meanSlope]
    simp [hΦ, orbitEquation, h1]
  have hinv : (fderiv ℝ Φ ((0 : P × N), (0 : ℝ →ᵇ ι → ℝ)) ∘L .inr ℝ (P × N) _).IsInvertible := by
    let ev : (ℝ →ᵇ ι → ℝ) →L[ℝ] ι → ℝ := BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)
    let M : (ℝ →ᵇ ι → ℝ) →L[ℝ] ℝ →ᵇ ι → ℝ := (expOp fun i => η + a i).comp (I.comp ((ν 0).comp
      (ev - ev.comp ((expOp fun i => η + a i).comp ev))))
    have hM : ∀ u, M u = expOp (fun i => η + a i)
        (I (ν 0 (u 0 - expOp (fun i => η + a i) (u 0) 0))) := fun u => rfl
    have hMM : ∀ u, M (M u) = 0 := fun u => by
      rw [hM (M u), hM u, hSI, hSI, sub_self, map_zero, map_zero, map_zero]
    have hf : fderiv ℝ Φ ((0 : P × N), (0 : ℝ →ᵇ ι → ℝ)) ∘L .inr ℝ (P × N) _ =
        ContinuousLinearMap.id ℝ _ + M := by
      refine ContinuousLinearMap.ext fun u => (hd0 _).trans ?_
      have h1 : (0 : N) - ν 0 (u 0) + ν 0 (expOp (fun i => η + a i) (u 0) 0) =
          -ν 0 (u 0 - expOp (fun i => η + a i) (u 0) 0) := by
        rw [map_sub]
        abel
      change u - expOp (fun i => η + a i) (I ((0 : N) - ν 0 (u 0) +
        ν 0 (expOp (fun i => η + a i) (u 0) 0))) = u + M u
      rw [h1, map_neg, map_neg, sub_neg_eq_add, hM]
    refine .of_inverse (g := ContinuousLinearMap.id ℝ _ - M) ?_ ?_
    · refine ContinuousLinearMap.ext fun u => ?_
      rw [hf]
      simp [hMM]
    · refine ContinuousLinearMap.ext fun u => ?_
      rw [hf]
      simp [hMM]
  obtain ⟨w, hw0, hw, hwu⟩ := exists_smooth_root hsmooth hzero hinv
  have hwt : Tendsto (fun z => (z, w z)) (𝓝 0) (𝓝 0) := by
    have := (continuousAt_id (x := (0 : P × N))).prodMk hw.self_of_nhds.1.continuousAt
    rwa [ContinuousAt, hw0] at this
  refine ⟨w, hw0, fun z => ?_, ?_, ?_⟩
  · have h1 : HasFDerivAt (fun x => Φ (x, w x))
        (fderiv ℝ Φ (0, 0) ∘L (ContinuousLinearMap.id ℝ _).prod (fderiv ℝ w 0)) 0 := by
      refine HasFDerivAt.comp (g := Φ) (0 : P × N) ?_
        ((hasFDerivAt_id _).prodMk (hw.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt)
      simpa [hw0] using (hsmooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h2 := DFunLike.congr_fun (h1.unique ((hasFDerivAt_const (0 : ℝ →ᵇ ι → ℝ)
      (0 : P × N)).congr_of_eventuallyEq (hw.mono fun x hx => hx.2))) z
    set u := fderiv ℝ w 0 z with hu
    have h3 : u - expOp (fun i => η + a i)
        (I (z.2 - ν 0 (u 0) + ν 0 (expOp (fun i => η + a i) (u 0) 0))) = 0 :=
      (hd0 (z, u)).symm.trans h2
    set n := z.2 - ν 0 (u 0) + ν 0 (expOp (fun i => η + a i) (u 0) 0) with hn
    have h4 : u 0 = I n := by rw [sub_eq_zero.1 h3, hSI]
    rw [h4, hSI, sub_add_cancel] at hn
    rw [h4, hn]
  · filter_upwards [hw, hwt.eventually (ball_mem_nhds _ hr),
      (continuous_fst.tendsto' (0 : P × N) 0 rfl).eventually h0] with z hz hz' hz0
    exact ⟨hz.1, expOp_apply_zero_of_orbitEquation hc hb (fun n i hi => hI₁ n i ((hb' i).1 hi)) hI₂
      hz.2, fun t ht => hasDerivAt_of_orbitEquation hc hb hg hYr hη (mem_ball_zero_iff.1 hz') hz0
        hz.2 ht⟩
  · obtain ⟨ρ, hρ, hwu⟩ := Metric.eventually_nhds_iff_ball.1 hwu
    obtain ⟨ρ', hρ', h1⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and
      (hν.self_of_nhds.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖ν 0‖))))
    have hm : 0 < min (min r ρ) ρ' := lt_min (lt_min hr hρ) hρ'
    have hC : 0 < ‖ν 0‖ + 2 := by positivity
    refine ⟨min (min r ρ) ρ' / (‖ν 0‖ + 2), by positivity, fun p hp x hx hxc hxb t ht => ?_⟩
    have hδ : min (min r ρ) ρ' / (‖ν 0‖ + 2) < min (min r ρ) ρ' := by
      rw [div_lt_iff₀ hC]
      nlinarith [norm_nonneg (ν 0)]
    have hδr := hδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hδρ := hδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    obtain ⟨hp0, hpν⟩ := h1 p (mem_ball_zero_iff.2 (hp.trans (hδ.trans_le (min_le_right _ _))))
    obtain ⟨u, hun, hux, hu⟩ := exists_orbitEquation_eq_zero (I := I) (ν := ν) (a := a) hc hb hg
      hYr hη (fun x hx => hI₃ x fun i hi => hx i ((hb' i).2 hi)) (hp.trans hδr) hp0 hδr hx hxc hxb
    have hu0 : u 0 = x 0 - κ p := by
      have := hux 0 le_rfl
      simp only [mul_zero, Real.exp_zero, one_smul] at this
      rw [this, add_sub_cancel_left]
    have h2 : u = w (p, ν p (u 0)) := hwu ((p, ν p (u 0)), u) (by
      rw [show ((0 : P × N), (0 : ℝ →ᵇ ι → ℝ)) = 0 from rfl, mem_ball_zero_iff]
      refine max_lt (max_lt (hp.trans hδρ) ?_) (hun.trans_lt hδρ)
      refine ((ν p).le_opNorm (u 0)).trans_lt ?_
      refine (mul_le_mul hpν.le ((u.norm_coe_le_norm 0).trans hun) (norm_nonneg _)
        (by positivity)).trans_lt (lt_of_lt_of_le ?_ ((min_le_left _ ρ').trans (min_le_right r ρ)))
      rw [mul_div_assoc', div_lt_iff₀ hC]
      nlinarith) hu
    rw [hux t ht, ← hu0, ← h2]

/-- **The stable manifold theorem.**  Let the field `Y` vanish at the points `κ p`, and let its
derivative at `κ p₀` have the basis `b` of eigenvectors with the eigenvalues `a i`.  The orbits that
converge exponentially to `κ p` are given by the value `v` of `ν p` at their start, where `I` is the
inverse of `ν p₀` on the span of the eigenvectors for negative eigenvalues, and they depend smoothly
on `p` and `v`. -/
theorem exists_stableOrbits {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ P] [FiniteDimensional ℝ N]
    (b : Module.Basis ι ℝ V) {Y : V → V} {κ : P → V} {ν : P → V →L[ℝ] N} {I : N →L[ℝ] V} {p₀ : P}
    (hη : 0 < η) (ha : ∀ i, a i < -η ∨ 0 ≤ a i) (hY : ∀ᶠ y in 𝓝 (κ p₀), ContDiffAt ℝ ∞ Y y)
    (hκ : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ κ p) (hν : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ ν p)
    (h0 : ∀ᶠ p in 𝓝 p₀, Y (κ p) = 0) (hA : ∀ i, fderiv ℝ Y (κ p₀) (b i) = a i • b i)
    (hI₁ : ∀ n i, 0 ≤ a i → b.repr (I n) i = 0) (hI₂ : ∀ n, ν p₀ (I n) = n)
    (hI₃ : ∀ i, a i < 0 → I (ν p₀ (b i)) = b i) :
    ∃ w : P × N → ℝ →ᵇ V, w (p₀, 0) = 0 ∧ (∀ z, fderiv ℝ w (p₀, 0) z 0 = I z.2) ∧
      (∀ᶠ z in 𝓝 (p₀, 0), ContDiffAt ℝ ∞ w z ∧ ν z.1 (w z 0) = z.2 ∧ ∀ t, 0 < t →
        HasDerivAt (fun t => κ z.1 + Real.exp (-η * t) • w z t)
          (Y (κ z.1 + Real.exp (-η * t) • w z t)) t) ∧
      ∃ δ > 0, ∀ p ∈ ball p₀ δ, ∀ x : ℝ → V, (∀ t, 0 < t → HasDerivAt x (Y (x t)) t) →
        ContinuousOn x (Ici 0) → (∀ t, 0 ≤ t → ‖x t - κ p‖ ≤ δ * Real.exp (-η * t)) →
          ∀ t, 0 ≤ t → x t = κ p + Real.exp (-η * t) • w (p, ν p (x 0 - κ p)) t := by
  let e : V ≃L[ℝ] ι → ℝ := b.equivFunL
  have heb : ∀ x : ι → ℝ, e.symm x = ∑ i, x i • b i := fun x => b.equivFun_symm_apply x
  have hp : Tendsto (fun p => p₀ + p) (𝓝 0) (𝓝 p₀) := by
    have h : Continuous fun p : P => p₀ + p := by fun_prop
    exact h.tendsto' _ _ (add_zero p₀)
  have hp' : Tendsto (fun z : P × N => (z.1 - p₀, z.2)) (𝓝 (p₀, 0)) (𝓝 0) := by
    have h : Continuous fun z : P × N => (z.1 - p₀, z.2) := by fun_prop
    exact h.tendsto' _ _ (by simp)
  have hY' : ∀ᶠ y in 𝓝 (e (κ (p₀ + 0))), ContDiffAt ℝ ∞ (fun x => e (Y (e.symm x))) y := by
    have h : Tendsto e.symm (𝓝 (e (κ (p₀ + 0)))) (𝓝 (κ p₀)) := by
      simpa using e.symm.continuous.tendsto (e (κ (p₀ + 0)))
    filter_upwards [h.eventually hY] with y hy
    exact e.contDiff.contDiffAt.comp y (hy.comp y e.symm.contDiff.contDiffAt)
  have hκ' : ∀ᶠ p in 𝓝 (0 : P), ContDiffAt ℝ ∞ (fun p => e (κ (p₀ + p))) p := by
    filter_upwards [hp.eventually hκ] with p hp
    exact e.contDiff.contDiffAt.comp p (ContDiffAt.comp (g := κ) p hp (by fun_prop))
  have hν' : ∀ᶠ p in 𝓝 (0 : P),
      ContDiffAt ℝ ∞ (fun p => (ν (p₀ + p)).comp (e.symm : (ι → ℝ) →L[ℝ] V)) p := by
    filter_upwards [hp.eventually hν] with p hp
    exact (ContDiffAt.comp (g := ν) p hp (by fun_prop)).clm_comp contDiffAt_const
  have h0' : ∀ᶠ p in 𝓝 (0 : P), e (Y (e.symm (e (κ (p₀ + p))))) = 0 := by
    filter_upwards [hp.eventually h0] with p hp
    simp [hp]
  have hA' : ∀ x i, fderiv ℝ (fun x => e (Y (e.symm x))) (e (κ (p₀ + 0))) x i = a i * x i := by
    intro x i
    have h1 : HasFDerivAt (fun x => e (Y (e.symm x)))
        ((e : V →L[ℝ] ι → ℝ).comp ((fderiv ℝ Y (κ p₀)).comp (e.symm : (ι → ℝ) →L[ℝ] V)))
        (e (κ (p₀ + 0))) := by
      refine e.hasFDerivAt.comp _ (HasFDerivAt.comp (g := Y) _ ?_ e.symm.hasFDerivAt)
      simpa using (hY.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    rw [h1.fderiv]
    change e (fderiv ℝ Y (κ p₀) (e.symm x)) i = _
    have h2 : fderiv ℝ Y (κ p₀) (e.symm x) = e.symm fun i => a i * x i := by
      rw [heb, heb, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hA, smul_smul, mul_comm]
    rw [h2, e.apply_symm_apply]
  obtain ⟨w, hw0, hwd, hw, δ, hδ, hu⟩ := exists_stableGraph
    (I := (e : V →L[ℝ] ι → ℝ).comp I) hη ha hY' hκ' hν' h0' hA'
    (fun n i hi => hI₁ n i hi) (fun n => by simp [hI₂]) fun x hx => by
      have h1 : I (ν p₀ (e.symm x)) = e.symm x := by
        rw [heb, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases lt_or_ge (a i) 0 with hi | hi
        · rw [map_smul, map_smul, hI₃ i hi]
        · rw [hx i hi, zero_smul, map_zero, map_zero]
      simp [h1]
  let L : (ℝ →ᵇ ι → ℝ) →L[ℝ] ℝ →ᵇ V :=
    (e.symm : (ι → ℝ) →L[ℝ] V).compLeftContinuousBounded ℝ
  have hL : ∀ u t, L u t = e.symm (u t) := fun u t => rfl
  have hd : ∀ z, ContDiffAt ℝ ∞ w (z.1 - p₀, z.2) →
      ContDiffAt ℝ ∞ (fun z : P × N => L (w (z.1 - p₀, z.2))) z := fun z hz =>
    L.contDiff.contDiffAt.comp z (ContDiffAt.comp (g := w) z hz (by fun_prop))
  refine ⟨fun z => L (w (z.1 - p₀, z.2)), ?_, fun z => ?_, ?_, ?_⟩
  · simp only [sub_self]
    exact (congrArg L hw0).trans (map_zero L)
  · have h1 : HasFDerivAt (fun z : P × N => L (w (z.1 - p₀, z.2))) (L.comp (fderiv ℝ w 0))
        (p₀, 0) := by
      refine L.hasFDerivAt.comp _ ?_
      have h2 : HasFDerivAt (fun z : P × N => (z.1 - p₀, z.2)) (ContinuousLinearMap.id ℝ (P × N))
          (p₀, 0) := ((hasFDerivAt_fst.sub_const p₀).prodMk hasFDerivAt_snd).congr_fderiv
            (ContinuousLinearMap.ext fun _ => rfl)
      refine (HasFDerivAt.comp (g := w) (p₀, 0) ?_ h2).congr_fderiv (ContinuousLinearMap.comp_id _)
      rw [show ((p₀ - p₀, 0) : P × N) = 0 by simp]
      exact (hw.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, hL, hwd]
    simp
  · filter_upwards [hp'.eventually hw] with z hz
    refine ⟨hd z hz.1, ?_, fun t ht => ?_⟩
    · simpa [hL] using hz.2.1
    · have h1 := e.symm.hasFDerivAt.comp_hasDerivAt t (hz.2.2 t ht)
      simpa [Function.comp_def, hL] using h1
  · have hC : 0 < ‖(e : V →L[ℝ] ι → ℝ)‖ + 1 := by positivity
    refine ⟨min δ (δ / (‖(e : V →L[ℝ] ι → ℝ)‖ + 1)), lt_min hδ (by positivity), fun p hp x hx hxc
      hxb t ht => ?_⟩
    have h1 := hu (p - p₀) ((mem_ball_iff_norm.1 hp).trans_le (min_le_left _ _)) (fun t => e (x t))
      (fun t ht => by simpa [Function.comp_def] using e.hasFDerivAt.comp_hasDerivAt t (hx t ht))
      (e.continuous.comp_continuousOn hxc) (fun t ht => ?_) t ht
    · have h2 := congrArg e.symm h1
      simpa [hL] using h2
    · have h2 := (e : V →L[ℝ] ι → ℝ).le_opNorm (x t - κ p)
      have h3 := (hxb t ht).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le)
      rw [add_sub_cancel, ← map_sub]
      refine h2.trans ((mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans ?_)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [mul_div_assoc', div_le_iff₀ hC]
      nlinarith [norm_nonneg (e : V →L[ℝ] ι → ℝ)]

end FurtherProofs.SeidelSmith

end
