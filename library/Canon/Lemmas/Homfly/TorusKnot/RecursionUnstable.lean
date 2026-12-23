/-
The disc and the annulus of the spectral curve of a torus knot in a local coordinate.
-/
import Canon.Lemmas.Homfly.TorusKnot.CorrelatorScale
import Canon.Lemmas.Homfly.TorusKnot.LocalCoordinate
import Canon.Lemmas.Homfly.TorusKnot.Recursion
import Canon.Lemmas.TopologicalRecursion.DoubleSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The unstable terms in a local coordinate

In a coordinate in which `ζ` is `κ` times the variable, the series of `dy` less its simple pole
and of the bidifferential less its double pole have as coefficients powers of `κ` times the
expansion data `c 0` of one and of two points, so for the expansion coefficients they are the
correlators of genus `0` of one and of two parts.

## Main results

* `Homfly.TorusKnot.RecursionSetting.exists_discSeries`: the term `(0, 1)`.
* `Homfly.TorusKnot.RecursionSetting.exists_annulusSeries`: the term `(0, 2)`.
* `Homfly.TorusKnot.RecursionSetting.exists_discSeries_correlator`,
  `Homfly.TorusKnot.RecursionSetting.exists_annulusSeries_correlator`: the same for correlators.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter Metric TopologicalRecursion
open scoped Topology

/-- The residues at `0` of `1 / (s - y)² / y^(j+1)`. -/
theorem residue_sub_sq_inv_div_pow {s : ℂ} (hs : s ≠ 0) (j : ℕ) :
    residue (fun y => 1 / (s - y) ^ 2 / y ^ (j + 1)) 0 = (j + 1 : ℕ) / s ^ (j + 2) := by
  have han : AnalyticAt ℂ (fun y : ℂ => 1 / (s - y) ^ 2) 0 := by
    fun_prop (disch := simp [hs])
  rw [← coeff_taylorSeries han, taylorSeries_eq_of_hasSum
    (c := fun n => ((n + 1 : ℕ) : ℂ) / s ^ (n + 2)), PowerSeries.coeff_mk]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (norm_pos_iff.2 hs)] with y hy
  have hr : ‖y / s‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hs)]
    exact mem_ball_zero_iff.1 hy
  have hne : s - y ≠ 0 := sub_ne_zero.2 fun e => absurd (mem_ball_zero_iff.1 hy) (by rw [e]; simp)
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hr).div_const (s ^ 2)
  rw [show (1 : ℂ) / (s - y) ^ 2 = 1 / (1 - y / s) ^ (1 + 1) / s ^ 2 by
    rw [show 1 - y / s = (s - y) / s by field_simp, div_pow]
    field_simp
    ring]
  refine h.congr_fun fun n => ?_
  rw [Nat.choose_one_right, div_pow, pow_add]
  field_simp

/-- Near `0` a coordinate is injective on a disc, and there `ζ` is its multiple. -/
theorem exists_ball_scale {f lam κ : ℂ} {S : ℂ → ℂ} (hS : AnalyticAt ℂ S 0)
    (h1 : deriv S 0 ≠ 0) (hκS : ∀ᶠ z in 𝓝 0, zetaCoord f lam (S z) = κ * z) :
    ∃ r > 0, DifferentiableOn ℂ S (ball 0 r) ∧ Set.InjOn S (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) r, deriv S z ≠ 0 ∧ zetaCoord f lam (S z) = κ * z := by
  obtain ⟨φ, -, -, -, hφ, -⟩ := exists_localInverse hS h1
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 (hS.eventually_analyticAt.and
    ((hS.deriv.continuousAt.eventually_ne h1).and (hφ.and hκS)))
  exact ⟨r, hr, fun z hz => (hb hz).1.differentiableAt.differentiableWithinAt,
    fun z hz w hw e => by rw [← (hb hz).2.2.1, e, (hb hw).2.2.1],
    fun z hz => ⟨(hb hz).2.1, (hb hz).2.2.2⟩⟩

namespace RecursionSetting

variable {P Q : ℕ} {l : ℂˣ} {cy dd : ℤ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
  {c ins : ℕ → ℤ → List ℕ+ → ℂ} (D : RecursionSetting P Q l cy dd R σ c ins)
  {κ : ℂ} {S : ℂ → ℂ} (hS : AnalyticAt ℂ S 0) (h0 : S 0 = 0) (h1 : deriv S 0 ≠ 0) (hκ : κ ≠ 0)
  (hκS : ∀ᶠ z in 𝓝 0, zetaCoord ((Q : ℂ) / P) ((l : ℂ) ^ 2) (S z) = κ * z)
include D hS h0 h1 hκ hκS

/-- **The term `(0, 1)`**: the series of `dy` less its pole. -/
theorem exists_discSeries :
    ∃ a : ℕ → ℂ, (∀ᶠ z in 𝓝[≠] 0, HasSum (fun k => a k * z ^ k)
        (spectralDy cy dd l (S z) * deriv S z - cy / z)) ∧
      ∀ m : ℕ, 0 < m → (P : ℂ) * a (m - 1) = m * (κ ^ m * c 0 m []) := by
  set f := (Q : ℂ) / P with hf
  set lam := (l : ℂ) ^ 2 with hlam
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.pos_left.ne'
  have hlim : Tendsto S (𝓝 0) (𝓝 0) := by simpa [h0] using hS.continuousAt.tendsto
  set U : ℂ → ℂ := fun s => dslope (vLog lam) 0 s * kern f lam s with hU
  have hUa : AnalyticAt ℂ U 0 :=
    (analyticAt_dslope_self (analyticAt_vLog lam)).fun_mul
      (analyticAt_kern (f := f) (lam := lam) (a := 0) (by simp) (by simp))
  set V : ℂ → ℂ := fun z => vLog lam (S z) with hV
  have hVa : AnalyticAt ℂ V 0 := AnalyticAt.fun_comp (by rw [h0]; exact analyticAt_vLog lam) hS
  set G : ℂ → ℂ := fun z => U (S z) * deriv S z with hG
  have hGa : AnalyticAt ℂ G 0 := (AnalyticAt.fun_comp (by rwa [h0]) hS).fun_mul hS.deriv
  -- the derivative of the scaling
  have hkey : ∀ᶠ z in 𝓝 0, z * (kern f lam (S z) * deriv S z) = S z := by
    filter_upwards [hκS.eventually_nhds, hlim.eventually (eventually_deriv_zetaCoord f lam),
      hlim.eventually (analyticAt_zetaCoord f lam).eventually_analyticAt,
      hS.eventually_analyticAt] with z hz hd ha hSz
    have hd1 : vPow lam (-f) (S z) * kern f lam (S z) * deriv S z = κ := by
      have h := (ha.differentiableAt.hasDerivAt.comp z hSz.differentiableAt.hasDerivAt).unique
        (((hasDerivAt_id' z).const_mul κ).congr_of_eventuallyEq hz)
      rwa [hd, mul_one] at h
    have hv : vPow lam (-f) (S z) ≠ 0 := Complex.exp_ne_zero _
    have hz' := hz.self_of_nhds
    rw [zetaCoord] at hz'
    refine mul_left_cancel₀ hv ?_
    linear_combination z * hd1 - hz'
  have hVG : V =ᶠ[𝓝 0] fun z => z * G z := by
    filter_upwards [hkey] with z hz
    have he : vLog lam (S z) = S z * dslope (vLog lam) 0 (S z) := by
      simpa [vLog_zero] using (sub_smul_dslope (vLog lam) 0 (S z)).symm
    simp only [hV, hG, hU]
    rw [he]
    linear_combination -(dslope (vLog lam) 0 (S z)) * hz
  have hcoef : ∀ n : ℕ, PowerSeries.coeff n (taylorSeries (deriv V)) =
      (n + 1 : ℕ) * (κ ^ (n + 1) * c 0 (n + 1 : ℕ) []) := by
    intro n
    have e : zetaCoeff f lam U (n + 1 : ℕ) = c 0 (n + 1 : ℕ) [] := by
      rw [← D.curve.zetaCoeff_vLog_mul, ← hf, ← hlam]
      refine zetaCoeff_congr ?_ _
      filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
      have he : vLog lam s = s * dslope (vLog lam) 0 s := by
        simpa [vLog_zero] using (sub_smul_dslope (vLog lam) 0 s).symm
      rw [hU, he]
      field_simp
    rw [taylorSeries_deriv, PowerSeries.coeff_derivative, taylorSeries_congr hVG,
      taylorSeries_mul (f := fun z => z) analyticAt_id hGa, taylorSeries_id,
      PowerSeries.coeff_succ_X_mul,
      hG, coeff_taylorSeries_comp_of_scale hUa hS h0 h1 hκ hκS, coordCoeff_zetaCoord, e]
    push_cast
    ring
  refine ⟨fun k => PowerSeries.coeff k (taylorSeries (deriv V)) / P, ?_, fun m hm => ?_⟩
  · have hcd : (P : ℂ) * dd + (Q : ℂ) * cy = 1 := by exact_mod_cast D.bezout
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hasSum_taylorSeries hVa.deriv),
      mem_nhdsWithin_of_mem_nhds (hlim.eventually (eventually_hasDerivAt_vLog lam)),
      mem_nhdsWithin_of_mem_nhds hS.eventually_analyticAt,
      mem_nhdsWithin_of_mem_nhds hkey, mem_nhdsWithin_of_mem_nhds hκS,
      mem_nhdsWithin_of_mem_nhds (hlim.eventually (eventually_ne_nhds zero_ne_one)),
      mem_nhdsWithin_of_mem_nhds (hlim.eventually
        ((continuousAt_const.mul continuousAt_id).eventually_ne
          (show (l : ℂ) ^ 2 * id (0 : ℂ) ≠ 1 by simp))),
      self_mem_nhdsWithin] with z h hL hSz hk hz hS1 hS2 (hz0 : z ≠ 0)
    have hS0 : S z ≠ 0 := fun e =>
      mul_ne_zero hκ hz0 (hz.symm.trans (by rw [e, zetaCoord_zero]))
    have hd : deriv V z = (-1 / (1 - S z) + lam / (1 - lam * S z)) * deriv S z :=
      (hL.comp z hSz.differentiableAt.hasDerivAt).deriv
    rw [show spectralDy cy dd l (S z) * deriv S z - cy / z = deriv V z / P by
      have e1 : 1 - S z ≠ 0 := sub_ne_zero.2 (Ne.symm hS1)
      have e2 : 1 - S z * (l : ℂ) ^ 2 ≠ 0 := by
        rw [mul_comm]; exact sub_ne_zero.2 (Ne.symm hS2)
      rw [hd, spectralDy_eq hS0 hS1 hS2, hlam]
      rw [kern, logDerivV, hf, hlam] at hk
      field_simp
      field_simp at hk
      linear_combination (cy : ℂ) * hk +
        z * S z * deriv S z * ((l : ℂ) ^ 2 - 1) * hcd]
    exact (h.div_const (P : ℂ)).congr_fun fun k => by ring
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [hcoef, mul_div_cancel₀ _ hP]

/-- **The term `(0, 2)`**: the series of the bidifferential less its double pole. -/
theorem exists_annulusSeries :
    ∃ b : (Fin 2 → ℕ) → ℂ,
      (∀ᶠ ξ in 𝓝 (0 : Fin 2 → ℂ), ξ 0 ≠ ξ 1 → HasSum (fun e => b e * ∏ i, ξ i ^ e i)
        (1 / (S (ξ 0) - S (ξ 1)) ^ 2 * ∏ i, deriv S (ξ i) - 1 / (ξ 0 - ξ 1) ^ 2)) ∧
      ∀ m : Fin 2 → ℕ+, b (fun i => (m i : ℕ) - 1) =
        κ ^ ((m 0 : ℕ) + m 1) * c 0 (m 0 : ℕ) [m 1] := by
  set f := (Q : ℂ) / P
  set lam := (l : ℂ) ^ 2
  set ρ := zetaCoord f lam with hρdef
  have hρ : AnalyticAt ℂ ρ 0 := analyticAt_zetaCoord f lam
  obtain ⟨r₀, hr₀, hSd, hinj, hb⟩ := exists_ball_scale hS h1 hκS
  have hm0 : (0 : ℂ) ∈ ball (0 : ℂ) r₀ := mem_ball_self hr₀
  have hne : ∀ z ∈ ball (0 : ℂ) r₀, z ≠ 0 → S z ≠ 0 := fun z hz hz0 e =>
    hz0 (hinj hz hm0 (by rw [e, h0]))
  have hS'd : DifferentiableOn ℂ (deriv S) (ball 0 r₀) :=
    (hSd.analyticOnNhd isOpen_ball).deriv.differentiableOn
  -- the coefficients in the second variable
  set g : ℕ → ℂ → ℂ := fun j s =>
    κ ^ (j + 1) * deriv S s * deriv (coordTest ρ (j + 1)) (S s) - (j + 1 : ℕ) / s ^ (j + 2)
    with hg
  have hgd : ∀ j, DifferentiableOn ℂ (g j) (ball 0 r₀ \ {0}) := fun j z hz => by
    have ha : AnalyticAt ℂ (deriv (coordTest ρ (j + 1))) (S z) :=
      (analyticAt_coordTest hρ _ (hne z hz.1 hz.2)).deriv
    exact ((((hS'd.differentiableAt (isOpen_ball.mem_nhds hz.1)).const_mul _).mul
      (ha.differentiableAt.comp z (hSd.differentiableAt (isOpen_ball.mem_nhds hz.1)))).sub
      ((differentiableAt_const _).fun_div (differentiableAt_fun_id.fun_pow _)
        (pow_ne_zero _ (by simpa using hz.2)))).differentiableWithinAt
  set F : ℂ → ℂ → ℂ := fun s y =>
    deriv S s * deriv S y / (S s - S y) ^ 2 - 1 / (s - y) ^ 2 with hF
  have hres : ∀ s ∈ ball (0 : ℂ) r₀, s ≠ 0 → ∀ j,
      residue (fun y => F s y / y ^ (j + 1)) 0 = g j s := by
    intro s hs hs0 j
    have hb0 := hne s hs hs0
    set φ : ℂ → ℂ := fun u => ((u - S s) ^ (1 + 1))⁻¹ / ρ u ^ (j + 1) with hφ
    have hφm : MeromorphicAt φ 0 :=
      (AnalyticAt.meromorphicAt (by fun_prop (disch := simp [hb0]))).fun_div
        (hρ.fun_pow _).meromorphicAt
    have hcomp : MeromorphicAt (fun y => φ (S y) * deriv S y) 0 :=
      (show MeromorphicAt φ (S 0) by rwa [h0]).comp_analyticAt hS |>.fun_mul
        hS.deriv.meromorphicAt
    have he : (fun y => F s y / y ^ (j + 1)) =ᶠ[𝓝[≠] 0] fun y =>
        deriv S s * κ ^ (j + 1) * (φ (S y) * deriv S y) - 1 / (s - y) ^ 2 / y ^ (j + 1) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hκS, self_mem_nhdsWithin] with y hy (hy0 : y ≠ 0)
      simp only [hF, hφ]
      rw [hy, mul_pow, sub_div]
      field_simp
      ring
    rw [residue_congr he, residue_sub ((MeromorphicAt.const _ 0).fun_mul hcomp)
        (by fun_prop), residue_const_mul hcomp, residue_comp_mul_deriv hS h0 h1 hφm,
      residue_sub_sq_inv_div_pow hs0,
      show residue φ 0 = taylorCoeff (S s) 1 (coordTest ρ (j + 1)) from
        (taylorCoeff_coordTest hρ (j + 1) hb0 1).symm, taylorCoeff]
    simp only [hg, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    ring
  refine ⟨fun e => residue (fun s => g (e 1) s / s ^ (e 0 + 1)) 0, ?_, fun m => ?_⟩
  · obtain ⟨r, hr, ρ', hρ', hrr, hρr⟩ : ∃ r > (0 : ℝ), ∃ ρ' > (0 : ℝ), r < r₀ ∧ ρ' < r :=
      ⟨r₀ / 2, by linarith, r₀ / 4, by linarith, by linarith, by linarith⟩
    have hsub : closedBall (0 : ℂ) r ⊆ ball 0 r₀ := closedBall_subset_ball hrr
    have hsub' : closedBall (0 : ℂ) ρ' ⊆ ball 0 r₀ :=
      (closedBall_subset_closedBall hρr.le).trans hsub
    have hsep : ∀ s ∈ sphere (0 : ℂ) r, ∀ y ∈ closedBall (0 : ℂ) ρ', s ≠ y :=
      fun s hs y hy e => by
        rw [mem_sphere_zero_iff_norm, e] at hs
        exact hρr.not_ge (hs ▸ mem_closedBall_zero_iff.1 hy)
    have hden : ∀ s ∈ sphere (0 : ℂ) r, ∀ y ∈ closedBall (0 : ℂ) ρ', S s - S y ≠ 0 :=
      fun s hs y hy => sub_ne_zero.2 fun e =>
        hsep s hs y hy (hinj (hsub (sphere_subset_closedBall hs)) (hsub' hy) e)
    have hFd : ∀ s ∈ sphere (0 : ℂ) r, DifferentiableOn ℂ (F s) (closedBall 0 ρ') := fun s hs =>
      (((hS'd.mono hsub').const_mul _).div (((hSd.mono hsub').const_sub _).pow 2)
        fun y hy => pow_ne_zero 2 (hden s hs y hy)).sub
        ((differentiableOn_const _).div (by fun_prop)
          fun y hy => pow_ne_zero 2 (sub_ne_zero.2 (hsep s hs y hy)))
    have hFc : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2)
        (sphere 0 r ×ˢ closedBall 0 ρ') := by
      have c1 := fun {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 r₀)) =>
        hh.continuousOn.comp (s := sphere (0 : ℂ) r ×ˢ closedBall (0 : ℂ) ρ') continuousOn_fst
          fun p hp => hsub (sphere_subset_closedBall hp.1)
      have c2 := fun {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 r₀)) =>
        hh.continuousOn.comp (s := sphere (0 : ℂ) r ×ˢ closedBall (0 : ℂ) ρ') continuousOn_snd
          fun p hp => hsub' hp.2
      exact (((c1 hS'd).mul (c2 hS'd)).div (((c1 hSd).sub (c2 hSd)).pow 2)
        fun p hp => pow_ne_zero 2 (hden _ hp.1 _ hp.2)).sub
        (continuousOn_const.div (by fun_prop)
          fun p hp => pow_ne_zero 2 (sub_ne_zero.2 (hsep _ hp.1 _ hp.2)))
    obtain ⟨M, hM⟩ := ((isCompact_sphere _ _).prod
      (isCompact_closedBall _ _)).exists_bound_of_continuousOn hFc
    have hsph : ∀ s ∈ sphere (0 : ℂ) r, s ≠ 0 := fun s hs => ne_of_mem_sphere hs hr.ne'
    have hgM : ∀ j, ∀ s ∈ sphere (0 : ℂ) r, ‖g j s‖ * ρ' ^ j ≤ M := fun j s hs => by
      rw [← hres s (hsub (sphere_subset_closedBall hs)) (hsph s hs) j]
      exact norm_residue_div_pow_mul_le hρ' ((hFd s hs).mono Set.sdiff_subset)
        (fun y hy => hM (s, y) ⟨hs, sphere_subset_closedBall hy⟩) j
    have hnhds : ∀ᶠ ξ in 𝓝 (0 : Fin 2 → ℂ), ‖ξ‖ < ρ' := by
      filter_upwards [ball_mem_nhds (0 : Fin 2 → ℂ) hρ'] with ξ hξ
      exact mem_ball_zero_iff.1 hξ
    filter_upwards [hnhds] with ξ hξ hξne
    have hx : ‖ξ 0‖ < r := ((norm_le_pi_norm ξ 0).trans_lt hξ).trans hρr
    have hy : ‖ξ 1‖ < ρ' := (norm_le_pi_norm ξ 1).trans_lt hξ
    have hym : ξ 1 ∈ ball (0 : ℂ) r₀ := hsub' (mem_closedBall_zero_iff.2 hy.le)
    obtain ⟨G, hGd, hGe⟩ :=
      exists_differentiableOn_sub_sq isOpen_ball hSd hinj hym (hb _ hym).1
    have hsum := hasSum_prod_residue_div_pow hρ'
      (fun j => (hgd j).mono (Set.sdiff_subset_sdiff_left hsub)) hgM hx hy (hGd.mono hsub)
      fun s hs => by
        rw [hGe s (hsub (sphere_subset_closedBall hs))
          (hsep s hs _ (mem_closedBall_zero_iff.2 hy.le))]
        refine (hasSum_residue_div_pow (hFd s hs) hy).congr_fun fun j => ?_
        rw [hres s (hsub (sphere_subset_closedBall hs)) (hsph s hs) j]
    rw [hGe _ (hsub (mem_closedBall_zero_iff.2 hx.le)) hξne] at hsum
    rw [Fin.prod_univ_two, ← (finTwoArrowEquiv ℕ).symm.hasSum_iff]
    convert hsum using 1
    · funext e
      simp [finTwoArrowEquiv, Fin.prod_univ_two]
    · ring
  · obtain ⟨i, hi⟩ : ∃ i, (m 0 : ℕ) = i + 1 := ⟨(m 0 : ℕ) - 1, by have := (m 0).pos; omega⟩
    obtain ⟨j, hj⟩ : ∃ j, (m 1 : ℕ) = j + 1 := ⟨(m 1 : ℕ) - 1, by have := (m 1).pos; omega⟩
    obtain ⟨-, -, hWm, hWc⟩ := D.curve.exists_annulusFunction (m 1)
    set W := deriv (coordTest ρ (m 1 : ℕ)) with hW
    set φ : ℂ → ℂ := fun u => W u / ρ u ^ (i + 1) with hφ
    have hφm : MeromorphicAt φ 0 := hWm.fun_div (hρ.fun_pow _).meromorphicAt
    have hcomp : MeromorphicAt (fun s => φ (S s) * deriv S s) 0 :=
      (show MeromorphicAt φ (S 0) by rwa [h0]).comp_analyticAt hS |>.fun_mul
        hS.deriv.meromorphicAt
    have hpole : MeromorphicAt (fun s : ℂ => ((s - 0) ^ (i + j + 3))⁻¹) 0 := by fun_prop
    have he : (fun s => g j s / s ^ (i + 1)) =ᶠ[𝓝[≠] 0] fun s =>
        κ ^ (i + 1 + (j + 1)) * (φ (S s) * deriv S s) -
          (j + 1 : ℕ) * ((s - 0) ^ (i + j + 3))⁻¹ := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hκS, self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
      simp only [hg, hφ, hW, hj]
      rw [hs, mul_pow, sub_zero, sub_div]
      field_simp
      ring
    simp only [hi, hj, Nat.add_sub_cancel]
    rw [residue_congr he, residue_sub ((MeromorphicAt.const _ 0).fun_mul hcomp)
        ((MeromorphicAt.const _ 0).fun_mul hpole), residue_const_mul hcomp,
      residue_const_mul hpole, residue_pow_inv, if_neg (by omega), mul_zero, sub_zero,
      residue_comp_mul_deriv hS h0 h1 hφm, ← hWc, ← coordCoeff_zetaCoord]
    rfl

omit D hS h0 h1 hκ hκS in
/-- **The disc**: the series of `dy` less its pole gives the correlators of one part. -/
theorem exists_discSeries_correlator
    (D : RecursionSetting P Q l cy dd R σ (expansionCoeff ((Q : ℂ) / P) l ((l : ℂ) ^ 2)) ins)
    (hS : IsLocalCoordinate P Q l S) :
    ∃ a : ℕ → ℂ, (∀ᶠ z in 𝓝[≠] 0, HasSum (fun k => a k * z ^ k)
        (spectralDy cy dd l (S z) * deriv S z - cy / z)) ∧
      ∀ w : ℕ+, (connectedCorrelator (colouredTorusKnot P Q l) ![w]).coeff (-1) =
        a (P * w - 1) / (w : ℂ) := by
  obtain ⟨κ, hκ, hκP, hκS⟩ := hS.exists_scale D.pos_left
  rw [Int.cast_natCast] at hκS
  obtain ⟨a, ha, hc⟩ := D.exists_discSeries hS.2.1 hS.2.2.1 hS.2.2.2.1 hκ hκS
  refine ⟨a, ha, fun w => ?_⟩
  have h := coeff_orderedCorrelator_eq_scale D.pos_left D.pos_right l hκP 0 (h := 0) ![w]
  norm_num at h
  rw [show ((P.toPNat D.pos_left : ℕ+) : ℕ) = P from rfl] at h
  have hw := hc (P * w) (Nat.mul_pos D.pos_left w.pos)
  push_cast at hw
  have : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.pos_left.ne'
  have : ((w : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 w.ne_zero
  rw [coeff_connectedCorrelator_eq_mul, Fin.prod_univ_one, Matrix.cons_val_fin_one, h,
    eq_div_iff this]
  field_simp
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 D.pos_left.ne' : (P : ℂ) ≠ 0) ?_
  linear_combination -hw

omit D hS h0 h1 hκ hκS in
/-- **The annulus**: the series of the bidifferential less its double pole gives the correlators
of two parts. -/
theorem exists_annulusSeries_correlator
    (D : RecursionSetting P Q l cy dd R σ (expansionCoeff ((Q : ℂ) / P) l ((l : ℂ) ^ 2)) ins)
    {ω : ℕ → (h : ℕ) → (Fin h → ℂ) → ℂ}
    (hω : IsGenusZeroInvariants (spectralDx P Q l) (spectralDy cy dd l) R σ ω)
    (hS : IsLocalCoordinate P Q l S) :
    ∃ b : (Fin 2 → ℕ) → ℂ,
      (∀ᶠ ξ in 𝓝 (0 : Fin 2 → ℂ), ξ 0 ≠ ξ 1 → HasSum (fun e => b e * ∏ i, ξ i ^ e i)
        (ω 0 2 (fun i => S (ξ i)) * ∏ i, deriv S (ξ i) - 1 / (ξ 0 - ξ 1) ^ 2)) ∧
      ∀ w : Fin 2 → ℕ+, (connectedCorrelator (colouredTorusKnot P Q l) w).coeff 0 =
        b (fun i => P * w i - 1) := by
  obtain ⟨κ, hκ, hκP, hκS⟩ := hS.exists_scale D.pos_left
  rw [Int.cast_natCast] at hκS
  obtain ⟨b, hb, hc⟩ := D.exists_annulusSeries hS.2.1 hS.2.2.1 hS.2.2.2.1 hκ hκS
  have hinj : ∀ᶠ ξ in 𝓝 (0 : Fin 2 → ℂ), ξ 0 ≠ ξ 1 → S (ξ 0) ≠ S (ξ 1) := by
    obtain ⟨r, hr, -, hi, -⟩ := exists_ball_scale hS.2.1 hS.2.2.2.1 hκS
    have h : ∀ i : Fin 2, ∀ᶠ ξ in 𝓝 (0 : Fin 2 → ℂ), ξ i ∈ Metric.ball (0 : ℂ) r := fun i =>
      ((continuous_apply i).tendsto (0 : Fin 2 → ℂ)).eventually (Metric.ball_mem_nhds 0 hr)
    filter_upwards [h 0, h 1] with ξ h0 h1 hne e using hne (hi h0 h1 e)
  refine ⟨b, ?_, fun w => ?_⟩
  · filter_upwards [hb, hinj] with ξ hξ hi hne
    rw [hω.2.2.1 (fun i => S (ξ i)) (hi hne)]
    exact hξ hne
  have h := coeff_orderedCorrelator_eq_scale D.pos_left D.pos_right l hκP 0 (h := 1) w
  norm_num at h
  have hw := hc fun i => P.toPNat D.pos_left * w i
  rw [show (fun i => ((P.toPNat D.pos_left * w i : ℕ+) : ℕ) - 1) = fun i => P * (w i : ℕ) - 1 from
    rfl] at hw
  rw [coeff_connectedCorrelator_eq_mul, h, hw, pow_add]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.succ_zero_eq_one, mul_one, PNat.mul_coe,
    show ((P.toPNat D.pos_left : ℕ+) : ℕ) = P from rfl]
  push_cast
  have := Nat.cast_ne_zero (R := ℂ).2 (w 0).ne_zero
  have := Nat.cast_ne_zero (R := ℂ).2 (w 1).ne_zero
  field_simp

end RecursionSetting

end Homfly.TorusKnot
