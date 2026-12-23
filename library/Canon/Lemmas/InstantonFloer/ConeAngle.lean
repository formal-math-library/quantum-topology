/-
The coefficients of orbifold metrics near their surfaces and away from them.
-/
import Canon.Lemmas.InstantonFloer.SurfaceEquation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Coefficients of orbifold metrics

The coefficients of an orbifold metric are smooth away from its surface.  Near the surface, where it
has the cone angle `π`, the lengths of vectors that are normal to the surface tend to infinity.

## Main results

* `SingularInstanton.IsOrbifoldMetricAlong.contDiffAt`
* `SingularInstanton.IsOrbifoldMetricAlong.notMem_of_bounded`
-/

open Filter Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SingularInstanton

/-- Away from the surface the coefficients of an orbifold metric are smooth. -/
theorem IsOrbifoldMetricAlong.contDiffAt {S : Set (ℝ × ℍ[ℝ])} {G : Gram4}
    (h : IsOrbifoldMetricAlong S G) {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖ = 1) (hS : p ∉ S) (c : Fin 4 → ℝ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => ∑ μ, ∑ ν, G q.1 (‖q.2‖⁻¹ • q.2) μ ν * c μ * c ν) p := by
  obtain ⟨U, ζ, Q, hU, hζ, hQ, -, hgram, -⟩ := h.2 p.1 p.2 hp
  have hp0 : p.2 ≠ 0 := norm_ne_zero_iff.1 (hp.trans_ne one_ne_zero)
  have hpU : overCylinder U ∈ 𝓝 p := (isOpen_overCylinder hζ.1).mem_nhds
    ⟨hp0, by rwa [toCylinder_of_norm_eq_one hp]⟩
  set F : ℝ × ℍ[ℝ] → ℂ := fun q => ζ q.1 (‖q.2‖⁻¹ • q.2)
  have hF : ContDiffAt ℝ ∞ F p := hζ.2.1.contDiffAt hpU
  have hF0 : F p ≠ 0 := by
    have h1 := mt (hζ.2.2.1 p.1 p.2 hp hU).1 hS
    simpa [F, hp] using h1
  -- a smooth square root of the equation
  have hw₀ := Complex.cpow_nat_inv_pow (F p) two_ne_zero
  set w₀ : ℂ := F p ^ (((2 : ℕ) : ℂ)⁻¹)
  let w (q : ℝ × ℍ[ℝ]) : ℂ := w₀ * (F q / F p) ^ (((2 : ℕ) : ℂ)⁻¹)
  have hw (q : ℝ × ℍ[ℝ]) : w q ^ 2 = F q := by
    rw [mul_pow, hw₀, Complex.cpow_nat_inv_pow _ two_ne_zero, mul_div_cancel₀ _ hF0]
  have hwd : ContDiffAt ℝ ∞ w p := by
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => z ^ (((2 : ℕ) : ℂ)⁻¹)) (F p / F p) :=
      (analyticAt_id.cpow analyticAt_const (by simp [hF0])).contDiffAt.restrict_scalars ℝ
    exact contDiffAt_const.mul (ContDiffAt.comp (f := fun q => F q / F p) p h1 (hF.div_const _))
  have hw0 : w p ≠ 0 := fun h => hF0 (by rw [← hw, h, zero_pow two_ne_zero])
  have hy : ContDiffAt ℝ ∞ toCylinder p :=
    contDiffOn_toCylinder.contDiffAt ((isOpen_ne.preimage continuous_snd).mem_nhds hp0)
  have hd : ContDiffAt ℝ ∞ (fun q => surfaceDeriv ζ (toCylinder q) c) p :=
    (contDiffOn_surfaceDeriv hζ.1 hζ.2.1 (c := fun _ => c) contDiffOn_const).contDiffAt hpU
  have h1 : ContDiffAt ℝ ∞ (fun q => surfaceDeriv ζ (toCylinder q) c / (2 * w q)) p := by
    simp only [div_eq_mul_inv]
    exact hd.mul ((contDiffAt_const.mul hwd).inv (mul_ne_zero two_ne_zero hw0))
  have h2 : ContDiffAt ℝ ∞ (fun q => ∑ k : Fin 3, c k.succ • ((toCylinder q).2 * imUnit k)) p :=
    ContDiffAt.sum fun k _ => (hy.snd.mul contDiffAt_const).const_smul (c k.succ)
  refine (hQ.contDiffAt.comp p ((hy.fst.prodMk (hy.snd.prodMk hwd)).prodMk
    ((contDiffAt_const (c := c 0)).prodMk (h2.prodMk h1)))).congr_of_eventuallyEq ?_
  filter_upwards [hpU, hwd.continuousAt.eventually_ne hw0] with q hq hq0
  exact hgram q.1 _ (w q) ⟨norm_toCylinder hq.1, hq.2, hw q⟩ hq0 c

/-- An orbifold metric with bounded coefficients has an empty surface. -/
theorem IsOrbifoldMetricAlong.notMem_of_bounded {S : Set (ℝ × ℍ[ℝ])} {G : Gram4}
    (h : IsOrbifoldMetricAlong S G) {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖ = 1)
    (hb : ∀ c : Fin 4 → ℝ, ∃ K, ∀ t x, ‖x‖ = 1 → ∑ μ, ∑ ν, G t x μ ν * c μ * c ν ≤ K) : p ∉ S := by
  intro hS
  obtain ⟨U, ζ, Q, hU, hζ, hQ, hhom, hgram, hpos⟩ := h.2 p.1 p.2 hp
  obtain ⟨c, hc⟩ := hζ.2.2.2 p ⟨hS, hU⟩ 1
  obtain ⟨K, hK⟩ := hb c
  have hp0 : p.2 ≠ 0 := norm_ne_zero_iff.1 (hp.trans_ne one_ne_zero)
  have hr : toCylinder p = p := toCylinder_of_norm_eq_one hp
  have hpU : p ∈ overCylinder U := ⟨hp0, by rwa [hr]⟩
  set F : ℝ × ℍ[ℝ] → ℂ := fun q => ζ q.1 (‖q.2‖⁻¹ • q.2)
  have hFd : DifferentiableAt ℝ F p := (hζ.2.1.contDiffAt
    ((isOpen_overCylinder hζ.1).mem_nhds hpU)).differentiableAt (by simp)
  -- a curve along which the equation grows like the parameter
  let q (s : ℝ) : ℝ × ℍ[ℝ] := p + s • ofComponents p c
  have hq : HasDerivAt q (ofComponents p c) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (ofComponents p c)).const_add p
    rwa [one_smul] at h1
  have hq0 : q 0 = p := by simp [q]
  have hqt : Tendsto q (𝓝[>] 0) (𝓝 p) := by
    simpa [hq0] using hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hF0 : F p = 0 := by
    have h1 := (hζ.2.2.1 p.1 p.2 hp hU).2 hS
    simpa [F, hp] using h1
  have hFq : Tendsto (fun s : ℝ => F (q s) / s) (𝓝[>] 0) (𝓝 1) := by
    have h1 : HasDerivAt (fun s => F (q s)) 1 0 := by
      have h2 := HasFDerivAt.comp_hasDerivAt (l := F) (f := q) 0 (hq0 ▸ hFd.hasFDerivAt) hq
      rwa [hq0, ← surfaceDeriv_eq_fderiv hp hFd, hc] at h2
    refine (h1.tendsto_slope.mono_left (nhdsWithin_mono _ fun s (hs : 0 < s) => hs.ne')).congr
      fun s => ?_
    simp [slope_def_module, hq0, hF0, div_eq_inv_mul]
  -- square roots along the curve
  let u (s : ℝ) : ℂ := (F (q s) / s) ^ (((2 : ℕ) : ℂ)⁻¹)
  have hu : Tendsto u (𝓝[>] 0) (𝓝 1) := by
    have h1 : ContinuousAt (fun z : ℂ => z ^ (((2 : ℕ) : ℂ)⁻¹)) 1 :=
      continuousAt_cpow_const (by simp)
    have h2 := h1.tendsto.comp hFq
    rwa [Complex.one_cpow] at h2
  let w (s : ℝ) : ℂ := (√s : ℂ) * u s
  have hw {s : ℝ} (hs : 0 < s) : w s ^ 2 = F (q s) := by
    have h1 : ((√s : ℂ)) ^ 2 = s := by
      norm_cast
      exact Real.sq_sqrt hs.le
    rw [mul_pow, h1, Complex.cpow_nat_inv_pow _ two_ne_zero,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hs.ne')]
  have hs0 : Tendsto (fun s : ℝ => √s) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.sqrt_zero] at h1
  let y (s : ℝ) : ℝ × ℍ[ℝ] := toCylinder (q s)
  have hy : Tendsto y (𝓝[>] 0) (𝓝 p) := by
    have h1 := (contDiffOn_toCylinder.contDiffAt
      ((isOpen_ne.preimage continuous_snd).mem_nhds hp0)).continuousAt
    have h2 := h1.tendsto.comp hqt
    rwa [hr] at h2
  have hd : Tendsto (fun s => surfaceDeriv ζ (y s) c) (𝓝[>] 0) (𝓝 1) := by
    have h1 := ((contDiffOn_surfaceDeriv hζ.1 hζ.2.1 (c := fun _ => c) contDiffOn_const).contDiffAt
      ((isOpen_overCylinder hζ.1).mem_nhds hpU)).continuousAt
    have h2 := h1.tendsto.comp hqt
    rwa [hr, hc] at h2
  -- the lifts of the vector with the components `c`, scaled by the root of the parameter
  let P (s : ℝ) : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) := (((y s).1, (y s).2, w s),
    (√s * c 0, √s • ∑ k : Fin 3, c k.succ • ((y s).2 * imUnit k),
      surfaceDeriv ζ (y s) c / (2 * u s)))
  have hP : Tendsto P (𝓝[>] 0) (𝓝 ((p.1, p.2, 0), (0, 0, 1 / 2))) := by
    have h1 : Tendsto w (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp hs0).mul hu
    have h2 : Tendsto (fun s => √s • ∑ k : Fin 3, c k.succ • ((y s).2 * imUnit k)) (𝓝[>] 0)
        (𝓝 0) := by
      have h3 := hs0.smul (tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ =>
        ((hy.snd_nhds.mul_const (imUnit k)).const_smul (c k.succ)))
      rwa [zero_smul] at h3
    have h3 : Tendsto (fun s => surfaceDeriv ζ (y s) c / (2 * u s)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have h4 := hd.div (hu.const_mul 2) (by simp)
      rwa [mul_one] at h4
    have h4 : Tendsto (fun s => √s * c 0) (𝓝[>] 0) (𝓝 0) := by
      simpa using hs0.mul_const (c 0)
    exact (hy.fst_nhds.prodMk_nhds (hy.snd_nhds.prodMk_nhds h1)).prodMk_nhds
      (h4.prodMk_nhds (h2.prodMk_nhds h3))
  have hlim := (hQ.continuous.tendsto _).comp hP
  have h1 := hpos p.1 p.2 0 ⟨hp, hU, by simpa [F, hp] using hF0.symm⟩ 0 (1 / 2)
    (by simp [surfaceDeriv]) (.inr (by simp))
  have h2 : Tendsto (fun s : ℝ => s * K) (𝓝[>] 0) (𝓝 0) := by
    have h3 := ((continuous_id.mul_const K).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [id, zero_mul] at h3
  refine h1.not_ge (le_of_tendsto_of_tendsto (by simpa [liftVector] using hlim) h2 ?_)
  filter_upwards [self_mem_nhdsWithin, hqt.eventually ((isOpen_overCylinder hζ.1).mem_nhds hpU),
    hu.eventually_ne one_ne_zero] with s (hs : 0 < s) hsU hus
  have h3 : ‖(y s).2‖ = 1 := norm_toCylinder hsU.1
  have h4 : w s ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hs).ne') hus
  have h5 := hgram (y s).1 (y s).2 (w s) ⟨h3, hsU.2, hw hs⟩ h4 c
  have h6 : P s = (((y s).1, (y s).2, w s), √s • liftVector (y s).2 c
      (surfaceDeriv ζ (y s) c / (2 * w s))) := by
    have h7 : √s • (surfaceDeriv ζ (y s) c / (2 * w s)) = surfaceDeriv ζ (y s) c / (2 * u s) := by
      have h8 : (√s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hs).ne'
      rw [Complex.real_smul, mul_left_comm 2, ← mul_div_assoc, mul_div_mul_left _ _ h8]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl h7.symm))
  show Q (P s) ≤ s * K
  rw [h6, hhom, Real.sq_sqrt hs.le]
  exact mul_le_mul_of_nonneg_left (h5.symm.trans_le (hK _ _ h3)) hs.le

end SingularInstanton
