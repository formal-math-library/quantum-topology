/-
The limits of asymptotically Legendrian solid tori.
-/
import Canon.Geometry.Conifold.SolidTorus
import Canon.Lemmas.Geometry.Conifold.Transition

/-!
# Limits of asymptotically Legendrian tori

A solid torus that is asymptotic to the symplectisation of a Legendrian torus `Λ` determines `Λ`:
the covectors of its end, divided by their lengths, accumulate exactly at `Λ`.  In the resolved
conifold the torus is read through the inverse of the conifold transition.

## Main results

* `ConifoldTransition.IsAsymptoticToCone.mem_iff`: the limit `Λ` as a set of limit points.
* `ConifoldTransition.isAsymptoticToConeInConifold_iff_transition`: tori in the resolved conifold.
-/

open scoped ContDiff
open Real Set

namespace ConifoldTransition

/-- Dividing a vector by its length moves it away from a unit vector by at most as much again. -/
theorem norm_inv_norm_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w p : E}
    (hp : ‖p‖ = 1) (hw : w ≠ 0) : ‖‖w‖⁻¹ • w - p‖ ≤ 2 * ‖w - p‖ := by
  have h0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h1 : ‖‖w‖⁻¹ • w - w‖ = |1 - ‖w‖| := by
    have : ‖w‖⁻¹ • w - w = (‖w‖⁻¹ * (1 - ‖w‖)) • w := by
      rw [mul_sub, mul_one, inv_mul_cancel₀ h0, sub_smul, one_smul]
    rw [this, norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_eq_abs, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ h0, one_mul]
  have h2 : |1 - ‖w‖| ≤ ‖w - p‖ := by
    rw [← hp, norm_sub_rev]
    exact abs_norm_sub_norm_le p w
  calc ‖‖w‖⁻¹ • w - p‖ ≤ ‖‖w‖⁻¹ • w - w‖ + ‖w - p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [h1]; linarith

variable {Λ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {i : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- **The limit of an asymptotically Legendrian torus** consists of the limit points of its end in
the unit cotangent bundle: each point of `Λ` is approached by points `(q, p / ‖p‖)` for `(q, p)` as
far out on the torus as one likes, and no other point is. -/
theorem IsAsymptoticToCone.mem_iff (h : IsAsymptoticToCone Λ i)
    (z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    z ∈ Λ ↔ ∀ ε > 0, ∀ r : ℝ, ∃ x : ℝ × ℂ,
      r < ‖x.2‖ ∧ ‖((i x).1, ‖(i x).2‖⁻¹ • (i x).2) - z‖ < ε := by
  obtain ⟨j, hends, R, hR, hj, -, -, δ, Z, hδ, hZ, hper, -, -, hunit, -, rfl, hb⟩ := h
  obtain ⟨C, hC⟩ := hb 0
  have hnear : ∀ ε > 0, ∃ S : ℝ, ∀ θ φ s : ℝ, S < s →
      ‖((j (θ, Complex.exp (s + φ * Complex.I))).1,
        ‖(j (θ, Complex.exp (s + φ * Complex.I))).2‖⁻¹ •
          (j (θ, Complex.exp (s + φ * Complex.I))).2) - Z (θ, φ)‖ < ε := by
    intro ε hε
    have hdec : Filter.Tendsto (fun s : ℝ => C * exp (-δ * s)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.1 ((hdec.eventually
      (gt_mem_nhds (lt_min (half_pos hε) one_pos))).and
      (tendsto_exp_atTop.eventually_gt_atTop R))
    refine ⟨S, fun θ φ s hs => ?_⟩
    obtain ⟨h1, h2⟩ := hS s hs.le
    obtain ⟨a, ha⟩ : ∃ a, j (θ, Complex.exp (s + φ * Complex.I)) = a := ⟨_, rfl⟩
    have h3 := (norm_iteratedFDeriv_zero (𝕜 := ℝ)).symm.le.trans (hC θ φ s h2)
    simp only [ha] at h3 ⊢
    replace h3 := h3.trans_lt h1
    have hq : ‖a.1 - (Z (θ, φ)).1‖ < ε / 2 :=
      ((norm_fst_le _).trans_lt h3).trans_le (min_le_left _ _)
    have hp : ‖exp (-s) • a.2 - (Z (θ, φ)).2‖ < min (ε / 2) 1 := (norm_snd_le _).trans_lt h3
    have h0 : exp (-s) • a.2 ≠ 0 := fun h => by
      rw [h, zero_sub, norm_neg, (hunit _).2] at hp
      exact (hp.trans_le (min_le_right _ _)).false
    have hn : ‖a.2‖⁻¹ • a.2 = ‖exp (-s) • a.2‖⁻¹ • exp (-s) • a.2 := by
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, mul_inv_rev, smul_smul, mul_assoc,
        inv_mul_cancel₀ (exp_pos _).ne', mul_one]
    refine max_lt (hq.trans (half_lt_self hε)) ?_
    change ‖‖a.2‖⁻¹ • a.2 - (Z (θ, φ)).2‖ < ε
    rw [hn]
    linarith [norm_inv_norm_smul_sub_le (hunit (θ, φ)).2 h0, hp.trans_le (min_le_left _ _)]
  have hclosed : IsClosed (range Z) := by
    have : range Z = Z '' (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)) := by
      refine Subset.antisymm ?_ (image_subset_range _ _)
      rintro _ ⟨⟨a, b⟩, rfl⟩
      obtain ⟨a', ha', h1⟩ := Function.Periodic.exists_mem_Ico₀
        (f := fun a => Z (a, b)) (fun a => (hper a b).1) two_pi_pos a
      obtain ⟨b', hb', h2⟩ := Function.Periodic.exists_mem_Ico₀
        (f := fun b => Z (a', b)) (fun b => (hper a' b).2) two_pi_pos b
      exact ⟨(a', b'), ⟨Ico_subset_Icc_self ha', Ico_subset_Icc_self hb'⟩, (h1.trans h2).symm⟩
    rw [this]
    exact ((isCompact_Icc.prod isCompact_Icc).image hZ.continuous).isClosed
  constructor
  · rintro ⟨⟨θ, φ⟩, rfl⟩ ε hε r
    obtain ⟨r', -, hji⟩ := hends r
    obtain ⟨S, hS⟩ := hnear ε hε
    obtain ⟨s, hs, hs'⟩ := ((Filter.eventually_gt_atTop S).and
      (tendsto_exp_atTop.eventually_gt_atTop r')).exists
    obtain ⟨x, hx, hxj⟩ := hji ⟨(θ, Complex.exp (s + φ * Complex.I)),
      by simpa [Complex.norm_exp] using hs', rfl⟩
    exact ⟨x, hx, by rw [hxj]; exact hS θ φ s hs⟩
  · intro h
    refine hclosed.closure_eq ▸ Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨S, hS⟩ := hnear (ε / 2) (half_pos hε)
    obtain ⟨r', hij, -⟩ := hends (exp S)
    obtain ⟨x, hx, hxz⟩ := h (ε / 2) (half_pos hε) r'
    obtain ⟨⟨θ, v⟩, hv, hvx⟩ := hij ⟨x, hx, rfl⟩
    have hv0 : 0 < ‖v‖ := (exp_pos S).trans hv
    have he : Complex.exp (log ‖v‖ + Complex.arg v * Complex.I) = v := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, exp_log hv0]
      exact Complex.norm_mul_exp_arg_mul_I v
    have h1 := hS θ (Complex.arg v) (log ‖v‖) ((lt_log_iff_exp_lt hv0).2 hv)
    rw [he, hvx] at h1
    refine ⟨_, mem_range_self (θ, Complex.arg v), ?_⟩
    rw [dist_eq_norm]
    rw [norm_sub_rev] at hxz
    linarith [norm_sub_le_norm_sub_add_norm_sub z ((i x).1, ‖(i x).2‖⁻¹ • (i x).2)
      (Z (θ, Complex.arg v))]

/-- Far out an asymptotically Legendrian torus lies in the symplectisation, that is, in the
cotangent bundle of the sphere and off the zero section. -/
theorem IsAsymptoticToCone.eventually_mem (h : IsAsymptoticToCone Λ i) :
    ∃ r : ℝ, ∀ x : ℝ × ℂ, r < ‖x.2‖ → i x ∈ cotangentSphere ∧ (i x).2 ≠ 0 := by
  obtain ⟨j, hends, R, -, hj, -⟩ := h
  obtain ⟨r, hr, -⟩ := hends R
  refine ⟨r, fun x hx => ?_⟩
  obtain ⟨y, hy, hyx⟩ := hr ⟨x, hx, rfl⟩
  exact hyx ▸ hj y hy

/-- Only the end of a torus decides whether it is asymptotically Legendrian. -/
theorem IsAsymptoticToCone.of_eventually_eq (h : IsAsymptoticToCone Λ i)
    {i' : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {S : ℝ}
    (hi : ∀ x : ℝ × ℂ, S < ‖x.2‖ → i' x = i x) : IsAsymptoticToCone Λ i' := by
  obtain ⟨j, hends, hrest⟩ := h
  refine ⟨j, fun r => ?_, hrest⟩
  obtain ⟨r', h1, h2⟩ := hends (max r S)
  refine ⟨max r' S, ?_, ?_⟩
  · rintro _ ⟨x, hx : max r' S < ‖x.2‖, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h1 ⟨x, (max_lt_iff.1 hx).1, rfl⟩
    exact ⟨y, lt_of_le_of_lt (le_max_left r S) hy, hyx.trans (hi x (max_lt_iff.1 hx).2).symm⟩
  · rintro _ ⟨y, hy : max r' S < ‖y.2‖, rfl⟩
    obtain ⟨x, hx : max r S < ‖x.2‖, hxy⟩ := h2 ⟨y, (max_lt_iff.1 hy).1, rfl⟩
    exact ⟨x, (max_lt_iff.1 hx).1, (hi x (max_lt_iff.1 hx).2).trans hxy⟩

/-- **Asymptotically Legendrian tori in the resolved conifold** are those whose ends lie off the
sphere that the transition contracts, and are there the images of the ends of asymptotically
Legendrian tori of the cotangent bundle: one reads them by the inverse of the transition. -/
theorem isAsymptoticToConeInConifold_iff_transition
    {i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} :
    IsAsymptoticToConeInConifold Λ i ↔
      (∃ r : ℝ, ∀ x : ℝ × ℂ, r < ‖x.2‖ → i x ∈ resolvedConifold \ zeroSection) ∧
        IsAsymptoticToCone Λ (conifoldInverse ∘ i) := by
  constructor
  · rintro ⟨G, hG, R, hR⟩
    obtain ⟨r, hr⟩ := hG.eventually_mem
    have hG' : ∀ x : ℝ × ℂ, max r R < ‖x.2‖ →
        i x = conifoldMap (G x) ∧ G x ∈ cotangentSphere ∧ (G x).2 ≠ 0 := fun x hx =>
      ⟨(hR x ((le_max_right _ _).trans_lt hx)).symm, hr x ((le_max_left _ _).trans_lt hx)⟩
    refine ⟨⟨max r R, fun x hx => ?_⟩, hG.of_eventually_eq (S := max r R) fun x hx => ?_⟩
    · rw [(hG' x hx).1]
      exact conifoldMap_mem (hG' x hx).2.1 (hG' x hx).2.2
    · rw [Function.comp_apply, (hG' x hx).1]
      exact conifoldInverse_conifoldMap (hG' x hx).2.1 (hG' x hx).2.2
  · rintro ⟨⟨r, hr⟩, hi⟩
    exact ⟨_, hi, r, fun x hx => (conifoldMap_conifoldInverse (hr x hx)).2.2⟩

end ConifoldTransition
