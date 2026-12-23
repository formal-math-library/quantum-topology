/-
Twisted closed one-forms off split circles have twisted primitives.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Extension
import Canon.Lemmas.FurtherProofs.SplitCircles.Plane
import Canon.Lemmas.FurtherProofs.SplitCircles.Primitive

/-!
# Primitives of twisted forms

A one-form with imaginary values on the slab is periodic over the discs and repeats up to `i`
outside, and up to `j` after a turn of the second angle.  If it is closed up to a multiple of its
periods in the discs, then these periods vanish where the integral of this multiple is not zero.  If
all periods in the discs vanish, the form has a primitive which is twisted in the same way.

## Main statements

* `FurtherProofs.SplitCircles.period_of_mem_disc`: the periods.
* `FurtherProofs.SplitCircles.exists_twisted_primitive`: the primitive.
-/

open MeasureTheory Set Filter
open scoped ContDiff Quaternion Topology Interval

noncomputable section

namespace FurtherProofs.SplitCircles

/-- Conjugation by the quaternion `i`. -/
theorem conj_unitI (q : ℍ[ℝ]) :
    (star unitI * q * unitI).re = q.re ∧ (star unitI * q * unitI).imI = q.imI ∧
      (star unitI * q * unitI).imJ = -q.imJ ∧ (star unitI * q * unitI).imK = -q.imK := by
  simp

/-- Conjugation by the quaternion `j`. -/
theorem conj_unitJ (q : ℍ[ℝ]) :
    (star unitJ * q * unitJ).re = q.re ∧ (star unitJ * q * unitJ).imI = -q.imI ∧
      (star unitJ * q * unitJ).imJ = q.imJ ∧ (star unitJ * q * unitJ).imK = -q.imK := by
  simp

/-- **The periods in a disc** are constant and have no part in the direction of `i`.  They vanish if
the integral of the weight over the disc is not zero. -/
theorem period_of_mem_disc {K : Set ℝ} {r R : ℝ} (hK : IsRow K r R) {ψ : ℝ × ℝ → ℝ}
    (hψD : tsupport ψ ⊆ discs K r) {h η : ℝ × ℝ → ℍ[ℝ]}
    (hh : ∀ c ∈ K, ∃ s : ℤˣ, ∀ x ∈ disc c r, h x = ((s : ℤ) : ℍ[ℝ]))
    {e : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} (he : ContDiffOn ℝ 1 e slab)
    (hec : ContinuousOn e (Icc 0 (2 * Real.pi) ×ˢ (frontier (discs K r))ᶜ))
    (hre : ∀ p ∈ slab, ∀ v, (e p v).re = 0)
    (hb : ∀ C : Set (ℝ × ℝ), IsCompact C → ∃ M, ∀ t ∈ Ioo 0 (2 * Real.pi), ∀ x ∈ C,
      ‖e (t, x)‖ ≤ M * ((√t)⁻¹ + (√(2 * Real.pi - t))⁻¹))
    (hη : ∀ x, ∫ t in 0..2 * Real.pi, e (t, x) (1, 0) = η x)
    (hde : ∀ p ∈ slab, ∀ u v, fderiv ℝ e p u v - fderiv ℝ e p v u =
      (u.2.1 * v.2.2 - u.2.2 * v.2.1) • -(ψ p.2 • (h p.2 * η p.2)))
    (h1 : ∀ x ∈ discs K r, e (2 * Real.pi, x) = e (0, x))
    (h2 : ∀ x ∉ closure (discs K r), ∀ v, e (2 * Real.pi, x) v = star unitI * e (0, x) v * unitI)
    (h3 : ∀ t ∈ Ioo 0 (2 * Real.pi), ∀ y z v,
      e (t, y + 2 * Real.pi, z) v = star unitJ * e (t, y, z) v * unitJ) {c : ℝ} (hc : c ∈ K)
    {x : ℝ × ℝ} (hx : x ∈ disc c r) : (∀ y ∈ disc c r, η y = η x) ∧ (η x).re = 0 ∧
      (η x).imI = 0 ∧ (∫ y in disc c r, ψ y ≠ 0 → η x = 0) := by
  obtain ⟨f, hfc, hfre, hf⟩ := exists_vertical_primitive
    (κ := fun x => -(ψ x • (h x * η x))) he hre hde hb
  have hβ : ContDiff ℝ 1 (planar e) :=
    (he.comp_contDiff (by fun_prop) mem_slab).clm_comp contDiff_const
  have hfη (x : ℝ × ℝ) : f (2 * Real.pi, x) - f (0, x) = η x := by
    rw [← hη x]
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => f (t, x))
      Real.two_pi_pos.le (hfc.comp (by fun_prop)).continuousOn (fun t ht => ?_)
        (intervalIntegrable_apply he.continuousOn hb x)).symm
    exact ((hf _ ⟨ht, mem_univ x⟩).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).congr_deriv (by simp)
  have hend {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) {x : ℝ × ℝ} (hx : x ∉ frontier (discs K r)) :
      HasFDerivAt (fun y => f (t, y)) (e (t, x) ∘L .inr ℝ ℝ (ℝ × ℝ) - planar e x) x := by
    have hc : ContinuousOn (fun p => e p - planar e p.2 ∘L .snd ℝ ℝ (ℝ × ℝ))
        (Icc 0 (2 * Real.pi) ×ˢ (frontier (discs K r))ᶜ) :=
      hec.sub ((hβ.continuous.comp continuous_snd).clm_comp continuous_const).continuousOn
    exact (hasFDerivAt_of_continuousOn isClosed_frontier.isOpen_compl hfc.continuousOn hf hc ht
      hx).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := left_mem_Icc.2 Real.two_pi_pos.le
  have h2π : 2 * Real.pi ∈ Icc 0 (2 * Real.pi) := right_mem_Icc.2 Real.two_pi_pos.le
  have hηc : Continuous η := by
    refine (Continuous.sub ?_ ?_ : Continuous fun x => f (2 * Real.pi, x) - f (0, x)).congr hfη
    all_goals exact hfc.comp (by fun_prop)
  have hη' {x : ℝ × ℝ} (hx : x ∉ frontier (discs K r)) : HasFDerivAt η
      ((e (2 * Real.pi, x) - e (0, x)) ∘L .inr ℝ ℝ (ℝ × ℝ)) x := by
    rw [← funext hfη]
    exact ((hend h2π hx).sub (hend h0 hx)).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp)
  have hsub : disc c r ⊆ discs K r := subset_biUnion_of_mem (u := (disc · r)) hc
  have hfr {y : ℝ × ℝ} (hy : y ∈ disc c r) : y ∉ frontier (discs K r) := fun h =>
    ((isOpen_discs K r).frontier_eq ▸ h).2 (hsub hy)
  have hfr' {y : ℝ × ℝ} (hy : y ∉ closure (discs K r)) : y ∉ frontier (discs K r) := fun h =>
    hy (frontier_subset_closure h)
  -- the periods are constant in the disc
  have hconst {y : ℝ × ℝ} (hy : y ∈ disc c r) : η y = η x := by
    refine (isOpen_disc c r).is_const_of_fderiv_eq_zero (convex_disc c r).isPreconnected
      (fun z hz => (hη' (hfr hz)).differentiableAt.differentiableWithinAt) (fun z hz => ?_) hy hx
    rw [(hη' (hfr hz)).fderiv, h1 z (hsub hz), sub_self]
    simp
  -- a point of the boundary
  have hcl1 : (c + r, 0) ∈ closure (disc c r) := by
    refine map_mem_closure (f := fun s : ℝ => (c + s, (0 : ℝ))) (s := Ioo (-r) r) (by fun_prop) ?_
      fun s hs => ?_
    · rw [closure_Ioo (by linarith [hK.pos])]
      exact right_mem_Icc.2 (by linarith [hK.pos])
    · change (c + s - c) ^ 2 + 0 ^ 2 < r ^ 2
      nlinarith [hs.1, hs.2]
  have hcl2 : (c + r, 0) ∈ closure (closure (discs K r))ᶜ := by
    refine map_mem_closure (f := fun s : ℝ => (c + s, (0 : ℝ))) (s := Ioo r R) (by fun_prop) ?_
      fun s hs => hK.notMem_closure_of_lt hc ?_ ?_
    · rw [closure_Ioo hK.lt.ne]
      exact left_mem_Icc.2 hK.lt.le
    · rw [add_sub_cancel_left, abs_of_pos (hK.pos.trans hs.1)]
      exact hs.2.le
    · change r ^ 2 < (c + s - c) ^ 2 + 0 ^ 2
      nlinarith [hs.1, hK.pos]
  have hconst' : η (c + r, 0) = η x :=
    closure_minimal (t := {y | η y = η x}) (fun y hy => hconst hy)
      (isClosed_eq hηc continuous_const) hcl1
  have hηre (y : ℝ × ℝ) : (η y).re = 0 := by
    rw [← hfη, Quaternion.re_sub, hfre, hfre, sub_zero]
  have hηj (y z : ℝ) : η (y + 2 * Real.pi, z) = star unitJ * η (y, z) * unitJ := by
    rw [← hη, ← hη]
    exact (intervalIntegral.integral_congr_Ioo_of_le Real.two_pi_pos.le fun t ht =>
      h3 t ht y z _).trans
        ((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star unitJ) unitJ).intervalIntegral_comp_comm
          (intervalIntegrable_apply he.continuousOn hb (y, z)))
  -- the part in the direction of `i`
  have hS : η x + star unitI * η x * unitI = 0 := by
    rw [← hconst']
    refine closure_minimal (t := {y | η y + star unitI * η y * unitI = 0}) (fun y hy => ?_)
      (isClosed_eq (by fun_prop) continuous_const) hcl2
    have hii (q : ℍ[ℝ]) : star unitI * (star unitI * q * unitI) * unitI = q := by
      ext <;> simp
    have hS' {y : ℝ × ℝ} (hy : y ∉ closure (discs K r)) :
        HasFDerivAt (𝕜 := ℝ) (fun y => η y + star unitI * η y * unitI) 0 y := by
      have h := hη' (hfr' hy)
      refine (h.add ((h.const_mul (star unitI)).mul_const' unitI)).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      have hv : (e (2 * Real.pi, y) - e (0, y)) (0, v) =
          star unitI * e (0, y) (0, v) * unitI - e (0, y) (0, v) := congrArg (· - _) (h2 y hy _)
      change (e (2 * Real.pi, y) - e (0, y)) (0, v) +
        star unitI * (e (2 * Real.pi, y) - e (0, y)) (0, v) * unitI = 0
      rw [hv, mul_sub, sub_mul, hii]
      abel
    have hSc {y z : ℝ × ℝ} (hy : y ∉ closure (discs K r)) (hz : z ∉ closure (discs K r)) :
        η y + star unitI * η y * unitI = η z + star unitI * η z * unitI :=
      isClosed_closure.isOpen_compl.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hK.isPreconnected_compl
        (fun y hy => (hS' hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hS' hy).fderiv) hy hz
    have hp (y : ℝ) : (y, r + 1) ∉ closure (discs K r) := hK.notMem_closure.2 fun c _ => by
      nlinarith [hK.pos, sq_nonneg (y - c)]
    have h5 := hSc (hp (0 + 2 * Real.pi)) (hp 0)
    rw [hηj] at h5
    change η y + star unitI * η y * unitI = 0
    rw [hSc hy (hp 0)]
    have hq := hηre (0, r + 1)
    generalize η (0, r + 1) = q at h5 hq
    have h6 := congrArg (·.imI) h5
    simp only [Quaternion.imI_add, conj_unitI, conj_unitJ] at h6
    ext
    all_goals simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, conj_unitI, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero,
      Quaternion.imK_zero]
    all_goals linarith
  -- the other part
  have hP (hψ0 : ∫ y in disc c r, ψ y ≠ 0) : η x - star unitI * η x * unitI = 0 := by
    set ρ := (r + R) / 2 with hρ
    have hρr : r < ρ := by linarith [hK.lt]
    have hρR : ρ < R := by linarith [hK.lt]
    have hsq {y : ℝ × ℝ} (hy : y ∈ Icc (c - ρ, -ρ) (c + ρ, ρ)) : |y.1 - c| ≤ R := by
      rw [abs_le]
      constructor <;> linarith [hy.1.1, hy.2.1]
    set σ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star unitI) unitI
    have hB : ContDiff ℝ 1 fun x => planar e x - σ ∘L planar e x :=
      hβ.sub (contDiff_const.clm_comp hβ)
    have hint := setIntegral_eq_zero (a := (c - ρ, -ρ)) (b := (c + ρ, ρ)) hB
      (G := fun y => star unitI * f (0, y) * unitI - f (2 * Real.pi, y))
      ⟨by change c - ρ ≤ c + ρ; linarith [hK.pos], by change -ρ ≤ ρ; linarith [hK.pos]⟩
      fun y hy hy' => ?_
    · have hB' (y : ℝ × ℝ) (u v : ℝ × ℝ) :
          fderiv ℝ (fun x => planar e x - σ ∘L planar e x) y u v =
            fderiv ℝ (planar e) y u v - σ (fderiv ℝ (planar e) y u v) := by
        have h := (hβ.differentiable one_ne_zero y).hasFDerivAt
        have h' : HasFDerivAt (fun x => planar e x - σ ∘L planar e x) _ y :=
          h.sub ((hasFDerivAt_const σ y).clm_comp h)
        rw [h'.fderiv]
        simp
      obtain ⟨s, hs⟩ := hh c hc
      have hψ' {y : ℝ × ℝ} (hy : y ∈ Icc (c - ρ, -ρ) (c + ρ, ρ)) (hyc : y ∉ disc c r) : ψ y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hyc (hK.mem_disc hc (hψD h) (hsq hy))
      have hd {y : ℝ × ℝ} (hy : y ∈ Icc (c - ρ, -ρ) (c + ρ, ρ)) :
          fderiv ℝ (planar e) y (1, 0) (0, 1) - fderiv ℝ (planar e) y (0, 1) (1, 0) =
            ψ y • -(((s : ℤ) : ℍ[ℝ]) * η x) := by
        have hed : DifferentiableAt ℝ e (Real.pi, y) :=
          (he.contDiffAt (isOpen_slab.mem_nhds (mem_slab y))).differentiableAt one_ne_zero
        rw [fderiv_planar hed, fderiv_planar hed, hde _ (mem_slab y), smul_neg]
        by_cases hyc : y ∈ disc c r
        · simp [hs y hyc, hconst hyc]
        · simp [hψ' hy hyc]
      rw [setIntegral_congr_fun measurableSet_Icc (g := fun y => ψ y •
        -(((s : ℤ) : ℍ[ℝ]) * (η x - star unitI * η x * unitI))) fun y hy => ?_, integral_smul_const,
        smul_eq_zero, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
          (s := disc c r) ?_ fun y hy => hψ' hy.1 hy.2] at hint
      · exact (mul_eq_zero.1 (neg_eq_zero.1 (hint.resolve_left hψ0))).resolve_left
          (by rcases Int.units_eq_one_or s with rfl | rfl <;> simp)
      · intro y hy
        have hy' : (y.1 - c) ^ 2 + y.2 ^ 2 < r ^ 2 := hy
        have hy1 : |y.1 - c| < r :=
          abs_lt_of_sq_lt_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt hy') hK.pos.le
        have hy2 : |y.2| < r :=
          abs_lt_of_sq_lt_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hy') hK.pos.le
        rw [abs_lt] at hy1 hy2
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rw [hB', hB', sub_sub_sub_comm, ← map_sub, hd hy, map_smul, ← smul_sub]
        change ψ y • (-(((s : ℤ) : ℍ[ℝ]) * η x) -
          star unitI * -(((s : ℤ) : ℍ[ℝ]) * η x) * unitI) = _
        rcases Int.units_eq_one_or s with rfl | rfl <;> simp [sub_eq_add_neg, add_comm]
    · have hyD : y ∉ closure (discs K r) := by
        refine hK.notMem_closure_of_lt hc (hsq hy) ?_
        have := pow_lt_pow_left₀ hρr hK.pos.le two_ne_zero
        rcases hy' with h | h | h | h <;> rw [h]
        · nlinarith [sq_nonneg y.2]
        · nlinarith [sq_nonneg y.2]
        · nlinarith [sq_nonneg (y.1 - c)]
        · nlinarith [sq_nonneg (y.1 - c)]
      refine ((((hend h0 (hfr' hyD)).const_mul (star unitI)).mul_const' unitI).sub
        (hend h2π (hfr' hyD))).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      change star unitI * (e (0, y) (0, v) - planar e y v) * unitI -
        (e (2 * Real.pi, y) (0, v) - planar e y v) =
          planar e y v - star unitI * planar e y v * unitI
      rw [h2 y hyD, mul_sub, sub_mul]
      abel
  refine ⟨fun y hy => hconst hy, hηre x, ?_, fun hψ0 => ?_⟩
  · have h4 := congrArg (·.imI) hS
    simp only [Quaternion.imI_add, conj_unitI, Quaternion.imI_zero] at h4
    linarith
  · rwa [← sub_eq_zero.1 (hP hψ0), ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at hS

/-- **Twisted primitives** of twisted closed forms. -/
theorem exists_twisted_primitive {D : Set (ℝ × ℝ)} (hD : IsPreconnected (closure D)ᶜ) {z₀ : ℝ}
    (hz₀ : ∀ y, (y, z₀) ∉ closure D)
    {e : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} (he : DifferentiableOn ℝ e slab)
    (hec : ContinuousOn e (Icc 0 (2 * Real.pi) ×ˢ (frontier D)ᶜ))
    (hre : ∀ p ∈ slab, ∀ v, (e p v).re = 0)
    (hb : ∀ C : Set (ℝ × ℝ), IsCompact C → ∃ M, ∀ t ∈ Ioo 0 (2 * Real.pi), ∀ x ∈ C,
      ‖e (t, x)‖ ≤ M * ((√t)⁻¹ + (√(2 * Real.pi - t))⁻¹))
    (hsymm : ∀ p ∈ slab, ∀ u v, fderiv ℝ e p u v = fderiv ℝ e p v u)
    (h1 : ∀ x ∈ D, ∫ t in 0..2 * Real.pi, e (t, x) (1, 0) = 0)
    (h2 : ∀ x ∉ closure D, ∀ v, e (2 * Real.pi, x) v = star unitI * e (0, x) v * unitI)
    (h3 : ∀ t ∈ Ioo 0 (2 * Real.pi), ∀ y z v,
      e (t, y + 2 * Real.pi, z) v = star unitJ * e (t, y, z) v * unitJ) :
    ∃ m : ℝ × ℝ × ℝ → ℍ[ℝ], Continuous m ∧ (∀ p, (m p).re = 0) ∧
      (∀ p ∈ slab, HasFDerivAt m (e p) p) ∧ (∀ x ∈ D, m (2 * Real.pi, x) = m (0, x)) ∧
      (∀ x ∉ closure D, m (2 * Real.pi, x) = star unitI * m (0, x) * unitI) ∧
      ∀ t ∈ Icc 0 (2 * Real.pi), ∀ y z,
        m (t, y + 2 * Real.pi, z) = star unitJ * m (t, y, z) * unitJ := by
  obtain ⟨m, hmc, hmre, hm⟩ := exists_primitive he hre hsymm hb
  have h0π : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := left_mem_Icc.2 Real.two_pi_pos.le
  have h2π : 2 * Real.pi ∈ Icc 0 (2 * Real.pi) := right_mem_Icc.2 Real.two_pi_pos.le
  have hmD : ∀ x ∈ D, m (2 * Real.pi, x) = m (0, x) := by
    intro x hx
    rw [← sub_eq_zero, ← h1 x hx]
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => m (t, x))
      Real.two_pi_pos.le (hmc.comp (by fun_prop)).continuousOn (fun t ht => ?_)
        (intervalIntegrable_apply he.continuousOn hb x)).symm
    exact (hm _ ⟨ht, mem_univ x⟩).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hend {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) {x : ℝ × ℝ} (hx : x ∉ closure D) :
      HasFDerivAt (fun y => m (t, y)) (e (t, x) ∘L .inr ℝ ℝ (ℝ × ℝ)) x :=
    hasFDerivAt_of_continuousOn isClosed_frontier.isOpen_compl hmc.continuousOn hm hec ht
      fun h => hx (frontier_subset_closure h)
  -- the two turns
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∉ closure D,
      m (2 * Real.pi, x) - star unitI * m (0, x) * unitI = C := by
    have h (x) (hx : x ∉ closure D) : HasFDerivAt (𝕜 := ℝ)
        (fun x => m (2 * Real.pi, x) - star unitI * m (0, x) * unitI) 0 x := by
      refine ((hend h2π hx).sub (((hend h0π hx).const_mul
        (star unitI)).mul_const' unitI)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      exact sub_eq_zero.2 (h2 x hx _)
    exact ⟨_, fun x hx => isClosed_closure.isOpen_compl.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hD
      (fun y hy => (h y hy).differentiableAt.differentiableWithinAt) (fun y hy => (h y hy).fderiv)
        hx (hz₀ 0)⟩
  obtain ⟨T, hT⟩ : ∃ T, ∀ t ∈ Icc 0 (2 * Real.pi), ∀ y z,
      m (t, y + 2 * Real.pi, z) - star unitJ * m (t, y, z) * unitJ = T := by
    have h (p) (hp : p ∈ slab) : HasFDerivAt (𝕜 := ℝ)
        (fun p => m (p + (0, 2 * Real.pi, 0)) - star unitJ * m p * unitJ) 0 p := by
      have hp' : p + (0, 2 * Real.pi, 0) = (p.1, p.2.1 + 2 * Real.pi, p.2.2) := by ext <;> simp
      have h4 := hm (p + (0, 2 * Real.pi, 0)) (by rw [hp']; exact ⟨hp.1, trivial⟩)
      refine (((hasFDerivAt_comp_add_right _).2 h4).sub (((hm p hp).const_mul
        (star unitJ)).mul_const' unitJ)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      rw [hp']
      exact sub_eq_zero.2 (h3 p.1 hp.1 _ _ _)
    obtain ⟨T, hT⟩ : ∃ T, ∀ p ∈ slab, m (p + (0, 2 * Real.pi, 0)) - star unitJ * m p * unitJ = T :=
      ⟨_, fun p hp => isOpen_slab.is_const_of_fderiv_eq_zero (𝕜 := ℝ) convex_slab.isPreconnected
        (fun y hy => (h y hy).differentiableAt.differentiableWithinAt) (fun y hy => (h y hy).fderiv)
          hp (mem_slab 0)⟩
    refine ⟨T, fun t ht y z => ?_⟩
    have h4 := closure_minimal
      (t := {p | m (p + (0, 2 * Real.pi, 0)) - star unitJ * m p * unitJ = T}) hT
      (isClosed_eq (by fun_prop) continuous_const)
    rw [slab, closure_prod_eq, closure_Ioo Real.two_pi_pos.ne, closure_univ] at h4
    have h5 : m ((t, y, z) + (0, 2 * Real.pi, 0)) - star unitJ * m (t, y, z) * unitJ = T :=
      h4 ⟨ht, trivial⟩
    simpa using h5
  have hCT : star unitJ * C * unitJ + T = star unitI * T * unitI + C := by
    have h4 := hT _ h2π 0 z₀
    have h5 := hT _ h0π 0 z₀
    have h6 := hC _ (hz₀ (0 + 2 * Real.pi))
    have h7 := hC _ (hz₀ 0)
    rw [sub_eq_iff_eq_add] at h4 h5 h6 h7
    rw [h5, h4, h7, mul_add, add_mul, mul_add, add_mul, conj_comm] at h6
    linear_combination (norm := module) h6
  have hCre : C.re = 0 := by
    rw [← hC _ (hz₀ 0), Quaternion.re_sub, (conj_unitI _).1, hmre, hmre, sub_zero]
  have hTre : T.re = 0 := by
    rw [← hT _ h0π 0 0, Quaternion.re_sub, (conj_unitJ _).1, hmre, hmre, sub_zero]
  have hCI : C.imI = 0 := by
    have := congrArg (·.imI) hCT
    simp only [Quaternion.imI_add, conj_unitI, conj_unitJ] at this
    linarith
  have hTJ : T.imJ = 0 := by
    have := congrArg (·.imJ) hCT
    simp only [Quaternion.imJ_add, conj_unitI, conj_unitJ] at this
    linarith
  have hCK : C.imK = T.imK := by
    have := congrArg (·.imK) hCT
    simp only [Quaternion.imK_add, conj_unitI, conj_unitJ] at this
    linarith
  obtain ⟨c, hc0, hcI, hcJ, hcK⟩ : ∃ c : ℍ[ℝ], c.re = 0 ∧ c.imI = T.imI / 2 ∧ c.imJ = C.imJ / 2 ∧
    c.imK = C.imK / 2 := ⟨⟨0, T.imI / 2, C.imJ / 2, C.imK / 2⟩, rfl, rfl, rfl, rfl⟩
  have hc1 : C = c - star unitI * c * unitI := by
    ext <;> simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub, conj_unitI] <;> linarith
  have hc2 : T = c - star unitJ * c * unitJ := by
    ext <;> simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub, conj_unitJ] <;> linarith
  refine ⟨fun p => m p - c, by fun_prop, fun p => by rw [Quaternion.re_sub, hmre, hc0, sub_zero],
    fun p hp => (hm p hp).sub_const c, fun x hx => congrArg (· - c) (hmD x hx), fun x hx => ?_,
    fun t ht y z => ?_⟩
  · change m (2 * Real.pi, x) - c = star unitI * (m (0, x) - c) * unitI
    rw [sub_eq_iff_eq_add.1 (hC x hx), hc1, mul_sub, sub_mul]
    abel
  · change m (t, y + 2 * Real.pi, z) - c = star unitJ * (m (t, y, z) - c) * unitJ
    rw [sub_eq_iff_eq_add.1 (hT t ht y z), hc2, mul_sub, sub_mul]
    abel

end FurtherProofs.SplitCircles
