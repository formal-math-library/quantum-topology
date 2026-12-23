import Canon.Lemmas.Analysis.Complex.DegenerateSine
import Canon.Lemmas.Analysis.Complex.QuasiPolynomialDerivation
import Canon.Lemmas.Lie.SpectralYangBaxter.Periods
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The normal form of a solution with quasipolynomial numerator

Let `G` solve the spectral equation on the plane with poles at the zeros of `h u = sinh (k u) / k`
and let the translates of `H = h G` span a finite-dimensional space.  A derivation of
quasipolynomials killing `h`, applied to the equation in the first variable, multiplies `H` by
`ad a` for a fixed `a`, which commutes with `G`.  Hence `exp (-u ad a) H` is a polynomial when
`k = 0` and a combination of `exp (i k u / n)` otherwise.

## Main results

* `LieAlgebra.IsSolutionOn.exists_normalForm`: the normal form.
-/

noncomputable section

open Module Filter Topology Set Complex.QuasiPolynomial

/-- A solution `v` of the recursion of `p' = (A - m) p` gives a map annihilated by the
conjugated derivative. -/
theorem exp_neg_smul_mul_sum_pow {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    {A : 𝔸} {m : ℂ} {d : ℕ} {v : ℕ → 𝔸} (hd : ∀ i, d ≤ i → v i = 0)
    (hv : ∀ i, A * v i = m • v i + ((i : ℂ) + 1) • v (i + 1)) (u : ℂ) :
    NormedSpace.exp (-u • A) * Complex.exp (m * u) • ∑ i ∈ Finset.range d, u ^ i • v i = v 0 := by
  set p : ℂ → 𝔸 := fun u ↦ ∑ i ∈ Finset.range d, u ^ i • v i with hp
  have hp' : ∀ u, HasDerivAt p (A * p u - m • p u) u := fun u ↦ by
    refine (HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pow i u).smul_const (v i)).congr_deriv ?_
    have hA : A * p u - m • p u = ∑ i ∈ Finset.range d, (((i : ℂ) + 1) * u ^ i) • v (i + 1) := by
      rw [hp]
      simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm, ← Finset.sum_sub_distrib, hv]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [smul_add, smul_comm m, add_sub_cancel_left, smul_smul, mul_comm]
    rw [hA]
    obtain _ | d := d
    · simp
    · rw [Finset.sum_range_succ', Finset.sum_range_succ (fun i ↦ (((i : ℂ) + 1) * u ^ i) • _),
        hd (d + 1) le_rfl]
      simp
  have hderiv : ∀ u, HasDerivAt
      (fun u ↦ NormedSpace.exp (-u • A) * Complex.exp (m * u) • p u) 0 u := fun u ↦ by
    have h1 : HasDerivAt (fun u : ℂ ↦ NormedSpace.exp (-u • A))
        (-(NormedSpace.exp (-u • A) * A)) u := by
      have := (hasDerivAt_exp_smul_const A (-u)).scomp u (hasDerivAt_neg u)
      simpa [Function.comp_def] using this
    have h2 := ((hasDerivAt_id u).const_mul m).cexp
    refine (h1.mul (h2.smul (hp' u))).congr_deriv ?_
    simp only [id_eq, smul_sub, mul_add, mul_sub, neg_mul, mul_assoc, mul_smul_comm,
      smul_smul, Pi.smul_apply', mul_comm m]
    module
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
    (fun u ↦ (hderiv u).deriv) u 0
  rw [hconst]
  obtain _ | d := d
  · simp [hp, hd 0 le_rfl]
  · simp [hp, Finset.sum_range_succ', zero_pow]

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

namespace IsSolutionOn

variable {G H : ℂ → g →L[ℂ] g} {k : ℂ}

/-- The zeros of the degenerate sine are isolated. -/
theorem eventually_degenerateSine_ne_zero_nhdsNE (h : IsSolutionOn G univ)
    (hz : ∀ u, AnalyticAt ℂ G u ↔ degenerateSine k u ≠ 0) (z : ℂ) :
    ∀ᶠ x in 𝓝[≠] z, degenerateSine k x ≠ 0 :=
  (h.eventually_analyticAt_univ z).mono fun x hx ↦ (hz x).mp hx

/-- A continuous map vanishing off the zeros of `h` and of a translate vanishes. -/
theorem eq_zero_of_eq_zero_off_poles (h : IsSolutionOn G univ)
    (hz : ∀ u, AnalyticAt ℂ G u ↔ degenerateSine k u ≠ 0) {E : Type*} [TopologicalSpace E]
    [T2Space E] [Zero E] {Z : ℂ → E} (hZ : Continuous Z) (y : ℂ)
    (h0 : ∀ x, degenerateSine k x ≠ 0 → degenerateSine k (x + y) ≠ 0 → Z x = 0) (x : ℂ) :
    Z x = 0 := by
  have hshift : Tendsto (fun w ↦ w + y) (𝓝[≠] x) (𝓝[≠] (x + y)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_add_const y).tendsto x).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    simpa using hw
  refine tendsto_nhds_unique (hZ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_nhds_of_eventually_eq ?_) (l := 𝓝[≠] x)
  filter_upwards [h.eventually_degenerateSine_ne_zero_nhdsNE hz x,
    hshift.eventually (h.eventually_degenerateSine_ne_zero_nhdsNE hz (x + y))] with w hw hw'
  exact h0 w hw hw'

variable (h : IsSolutionOn G univ) (hz : ∀ u, AnalyticAt ℂ G u ↔ degenerateSine k u ≠ 0)
  (hH : Differentiable ℂ H)
  (hHG : ∀ u, degenerateSine k u ≠ 0 → H u = degenerateSine k u • G u)
include h hz hH hHG

/-- The numerator at the origin is a nonzero scalar. -/
theorem exists_numerator_zero :
    ∃ c : ℂ, c ≠ 0 ∧ H 0 = c • ContinuousLinearMap.id ℂ g := by
  obtain ⟨c, F, hc, hF, hF0, hR⟩ := h.exists_residue
  refine ⟨c, hc, tendsto_nhds_unique (hH.continuous.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) ?_ (l := 𝓝[≠] (0 : ℂ))⟩
  have h1 : Tendsto (fun y ↦ y⁻¹ * degenerateSine k y) (𝓝[≠] 0) (𝓝 1) := by
    simpa [degenerateCosine] using (hasDerivAt_degenerateSine k 0).tendsto_slope_zero
  have h2 := h1.smul (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [one_smul, hF0] at h2
  refine h2.congr' ?_
  filter_upwards [hR, h.eventually_degenerateSine_ne_zero_nhdsNE hz 0] with y hy hy'
  rw [hHG y hy', hy, smul_smul, mul_comm]

/-- The numerator is symmetric under reflection and transposition. -/
theorem killingAdjoint_numerator_neg (x : ℂ) : killingAdjoint (H (-x)) = H x := by
  refine sub_eq_zero.mp (h.eq_zero_of_eq_zero_off_poles hz
    (Z := fun x ↦ killingAdjoint (H (-x)) - H x) ?_ 0 (fun x hx _ ↦ ?_) x)
  · exact ((killingAdjoint (g := g)).continuous.comp (hH.continuous.comp continuous_neg)).sub
      hH.continuous
  · have hx' : degenerateSine k (-x) ≠ 0 := by rwa [degenerateSine_neg, neg_ne_zero]
    rw [hHG x hx, hHG (-x) hx', map_smul, degenerateSine_neg,
      h.killingAdjoint_neg (mem_univ x) (mem_univ (-x)) ((hz x).mpr hx) ((hz (-x)).mpr hx'),
      neg_smul, smul_neg, neg_neg, sub_self]

/-- The equation cleared of the poles in the first variable. -/
theorem numerator_equation {y : ℂ} (hy : degenerateSine k y ≠ 0) (η ζ : g) (x : ℂ) :
    ⁅H x η, H (x + y) ζ⁆ + degenerateSine k (x + y) • H x ⁅G y ζ, η⁆ +
      degenerateSine k x • H (x + y) ⁅killingAdjoint (G y) η, ζ⁆ = 0 := by
  refine h.eq_zero_of_eq_zero_off_poles hz (Z := fun x ↦ adCLM (H x η) (H (x + y) ζ) +
      degenerateSine k (x + y) • H x (adCLM (G y ζ) η) +
      degenerateSine k x • H (x + y) (adCLM (killingAdjoint (G y) η) ζ)) ?_ y (fun x hx hxy ↦ ?_) x
  · have := hH.continuous
    have := (differentiable_degenerateSine k).continuous
    fun_prop
  · have he := h.equation x y (mem_univ _) (mem_univ _) (mem_univ _) ((hz x).mpr hx)
      ((hz y).mpr hy) ((hz _).mpr hxy) η ζ
    simp only [adCLM_apply, hHG x hx, hHG (x + y) hxy, FunLike.coe_smul, Pi.smul_apply, smul_lie,
      lie_smul, smul_smul, mul_comm (degenerateSine k (x + y))]
    rw [← smul_add, ← smul_add, he, smul_zero]

/-- A derivation killing `h` multiplies the numerator by an inner derivation, which commutes
with it. -/
theorem exists_eq_ad_of_hasDerivation {l : ℂ →+ ℂ} {ε : ℂ}
    (hh : HasDerivation l ε (degenerateSine k) fun _ ↦ 0) {H' : ℂ → g →L[ℂ] g}
    (hH' : HasDerivation l ε H H') :
    ∃ a : g, (∀ u η, H' u η = ⁅a, H u η⁆) ∧ ∀ u η, ⁅a, H u η⁆ = H u ⁅a, η⁆ := by
  obtain ⟨c, hc, hH0⟩ := h.exists_numerator_zero hz hH hHG
  let app (η : g) : (g →L[ℂ] g) →ₗ[ℂ] g := (ContinuousLinearMap.apply ℂ g η).toLinearMap
  let br : g →ₗ[ℂ] g →ₗ[ℂ] g :=
    LinearMap.mk₂ ℂ (fun x y ↦ ⁅x, y⁆) add_lie smul_lie lie_add lie_smul
  -- the derivation applied in the first variable
  have hder : ∀ y, degenerateSine k y ≠ 0 → ∀ η ζ : g,
      ⁅H' 0 η, H y ζ⁆ + c • ⁅η, H' y ζ⁆ + H' 0 ⁅H y ζ, η⁆ = 0 := fun y hy η ζ ↦ by
    have h1 := (hH'.map (app η)).bilin ((hH'.shift y).map (app ζ)) br
    have h2 := (hh.shift y).bilin (hH'.map (app ⁅G y ζ, η⁆)) (LinearMap.lsmul ℂ g)
    have h3 := hh.bilin ((hH'.shift y).map (app ⁅killingAdjoint (G y) η, ζ⁆))
      (LinearMap.lsmul ℂ g)
    have h4 := (h1.add h2).add h3
    have hzero : (fun x ↦ br (app η (H x)) (app ζ (H (x + y))) +
        LinearMap.lsmul ℂ g (degenerateSine k (x + y)) (app ⁅G y ζ, η⁆ (H x)) +
        LinearMap.lsmul ℂ g (degenerateSine k x)
          (app ⁅killingAdjoint (G y) η, ζ⁆ (H (x + y)))) = fun _ ↦ (0 : g) :=
      funext fun x ↦ h.numerator_equation hz hH hHG hy η ζ x
    rw [hzero] at h4
    have h5 := congrFun (h4.unique (HasDerivation.const l ε (0 : g))) 0
    simp [app, br, hH0] at h5
    rw [← h5, hHG y hy]
    simp [smul_lie]
  have hall : ∀ (y : ℂ) (η ζ : g),
      ⁅H' 0 η, H y ζ⁆ + c • ⁅η, H' y ζ⁆ + H' 0 ⁅H y ζ, η⁆ = 0 := fun y η ζ ↦ by
    refine h.eq_zero_of_eq_zero_off_poles hz (Z := fun y ↦ adCLM (H' 0 η) (H y ζ) +
      c • adCLM η (H' y ζ) + H' 0 (adCLM (H y ζ) η)) ?_ 0 (fun x hx _ ↦ hder x hx η ζ) y
    have := hH.continuous
    have := hH'.continuous_image
    fun_prop
  have hleib : ∀ η ζ : g, H' 0 ⁅η, ζ⁆ = ⁅H' 0 η, ζ⁆ + ⁅η, H' 0 ζ⁆ := fun η ζ ↦ by
    refine smul_right_injective g hc ?_
    have h0 := hall 0 η ζ
    rw [hH0] at h0
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq, lie_smul,
      smul_lie, map_smul] at h0
    rw [← lie_skew ζ η, map_neg] at h0
    simp only [smul_add]
    linear_combination (norm := module) -h0
  obtain ⟨b, hb⟩ := exists_eq_ad (H' 0 : g →ₗ[ℂ] g) hleib
  have hb' : ∀ v, H' 0 v = ⁅b, v⁆ := fun v ↦ LinearMap.congr_fun hb v
  have hval : ∀ y ζ, H' y ζ = ⁅c⁻¹ • b, H y ζ⁆ := fun y ζ ↦ by
    refine sub_eq_zero.mp (eq_zero_of_forall_lie fun η ↦ ?_)
    have h0 := hall y η ζ
    rw [hb', hb', leibniz_lie b (H y ζ) η, ← lie_skew ⁅b, η⁆ (H y ζ),
      ← lie_skew ⁅b, H y ζ⁆ η] at h0
    rw [← lie_skew, neg_eq_zero, lie_sub, sub_eq_zero, smul_lie, lie_smul]
    refine smul_right_injective g hc ?_
    simp only [smul_inv_smul₀ hc]
    linear_combination (norm := module) h0
  refine ⟨c⁻¹ • b, hval, fun u η ↦ ?_⟩
  -- commutation from the reflection
  have hrefl : HasDerivation l ε H fun x ↦ -killingAdjoint (H' (-x)) := by
    have := hH'.reflect.map (killingAdjoint (g := g)).toLinearMap
    simpa [h.killingAdjoint_numerator_neg hz hH hHG] using this
  have hu := congrFun (hH'.unique hrefl) u
  rw [← hval]
  refine killingForm_ext fun θ ↦ ?_
  rw [← h.killingAdjoint_numerator_neg hz hH hHG u, killingForm_killingAdjoint_left,
    ← lie_skew, map_neg, LinearMap.neg_apply, killingForm_lie_left, ← hval, hu,
    ← killingForm_killingAdjoint_left, FunLike.coe_neg, Pi.neg_apply, map_neg,
    LinearMap.neg_apply]

/-- **The normal form**: some `a` commutes with the solution and `exp (-u ad a) H` is a polynomial
for `k = 0` and a combination of exponentials of rational multiples of `k u` otherwise. -/
theorem exists_normalForm
    [FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun b u ↦ H (u + b)))] :
    ∃ a : g, (∀ u, AnalyticAt ℂ G u → ∀ η, ⁅a, G u η⁆ = G u ⁅a, η⁆) ∧
      (k = 0 → ∃ P : ℕ →₀ (g →L[ℂ] g), ∀ u,
        (NormedSpace.exp (-u • adCLM a)).comp (H u) = P.sum fun i v ↦ u ^ i • v) ∧
      (k ≠ 0 → ∃ n : ℕ, n ≠ 0 ∧ ∃ P : ℤ →₀ (g →L[ℂ] g), ∀ u,
        (NormedSpace.exp (-u • adCLM a)).comp (H u) =
          P.sum fun i v ↦ Complex.exp (i * k * u / n) • v) := by
  classical
  have : CompleteSpace g := FiniteDimensional.complete ℂ g
  have comm : ∀ a : g, (∀ u η, ⁅a, H u η⁆ = H u ⁅a, η⁆) →
      ∀ u, AnalyticAt ℂ G u → ∀ η, ⁅a, G u η⁆ = G u ⁅a, η⁆ := fun a ha u hu η ↦ by
    have hne := (hz u).mp hu
    refine smul_right_injective g hne ?_
    have := ha u η
    rw [hHG u hne] at this
    simpa using this
  by_cases hk : k = 0
  · -- polynomials
    have hh : HasDerivation (AddMonoidHom.id ℂ) 0 (degenerateSine k) fun _ ↦ 0 := by
      have h1 := HasDerivation.of_eval (AddMonoidHom.id ℂ) 0
        (AddMonoidAlgebra.single 0 Polynomial.X)
      convert h1 using 1 <;> funext u
      · simp [hk, degenerateSine_of_zero]
      · simp
    obtain ⟨H', hH'⟩ := exists_hasDerivation (AddMonoidHom.id ℂ) 0 hH
    obtain ⟨a, hval, hcomm⟩ := h.exists_eq_ad_of_hasDerivation hz hH hHG hh hH'
    refine ⟨a, comm a hcomm, fun _ ↦ ?_, fun hk' ↦ absurd hk hk'⟩
    let T := (ContinuousLinearMap.compL ℂ g g g (adCLM a)).toLinearMap
    have hT : HasDerivation (AddMonoidHom.id ℂ) 0 H fun u ↦ T (H u) := by
      rw [show (fun u ↦ T (H u)) = H' from
        funext fun u ↦ ContinuousLinearMap.ext fun η ↦ (hval u η).symm]
      exact hH'
    obtain ⟨s, d, v, -, hsum, hrec⟩ := hT.exists_coeff
    refine ⟨Finsupp.onFinset (Finset.range d)
      (fun i ↦ if i < d then ∑ μ ∈ s, v μ i else 0) (fun i hi ↦ Finset.mem_range.mpr
        (by_contra fun h' ↦ hi (if_neg h'))), fun u ↦ ?_⟩
    rw [Finsupp.onFinset_sum _ (fun i ↦ by simp), hsum, ← ContinuousLinearMap.mul_def,
      Finset.mul_sum]
    have hterm : ∀ μ i, NormedSpace.exp (-u • adCLM a) * Complex.exp (μ * u) • v μ i = v μ i :=
      fun μ i ↦ by
        have h1 := exp_neg_smul_mul_sum_pow (A := adCLM a) (m := μ) (d := 1)
          (v := fun j ↦ if j = 0 then v μ i else 0) (fun j hj ↦ if_neg (by omega)) (fun j ↦ by
            obtain rfl | hj := eq_or_ne j 0
            · simpa [T, ContinuousLinearMap.mul_def] using hrec μ i
            · simp [hj]) u
        simpa using h1
    simp only [Finset.smul_sum, Finset.mul_sum, smul_comm (Complex.exp _), mul_smul_comm] at hterm ⊢
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [if_pos (Finset.mem_range.mp hi), Finset.smul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [hterm]
  · -- exponentials
    obtain ⟨l, hl, hq⟩ := exists_addMonoidHom_sub_eq k
    choose q hq using hq
    have hh : HasDerivation l 1 (degenerateSine k) fun _ ↦ 0 := by
      have h1 := HasDerivation.of_eval l 1
        (AddMonoidAlgebra.single k (Polynomial.C (1 / (2 * k))) +
          AddMonoidAlgebra.single (-k) (Polynomial.C (-1 / (2 * k))))
      convert h1 using 1 <;> funext u
      · simp [degenerateSine, hk, Complex.sinh]
        field_simp
        ring
      · simp [hl]
    obtain ⟨H', hH'⟩ := exists_hasDerivation l 1 hH
    obtain ⟨a, hval, hcomm⟩ := h.exists_eq_ad_of_hasDerivation hz hH hHG hh hH'
    refine ⟨a, comm a hcomm, fun hk' ↦ absurd hk' hk, fun _ ↦ ?_⟩
    let T := (ContinuousLinearMap.compL ℂ g g g (adCLM a)).toLinearMap
    have hT : HasDerivation l 1 H fun u ↦ T (H u) := by
      rw [show (fun u ↦ T (H u)) = H' from
        funext fun u ↦ ContinuousLinearMap.ext fun η ↦ (hval u η).symm]
      exact hH'
    obtain ⟨s, d, v, hd, hsum, hrec⟩ := hT.exists_coeff
    let n : ℕ := ∏ μ ∈ s, (q μ).den
    have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun μ _ ↦ (q μ).den_nz
    have hint : ∀ μ ∈ s, ∃ m : ℤ, (m : ℂ) = (q μ : ℂ) * n := fun μ hμ ↦ by
      obtain ⟨r, hr⟩ : (q μ).den ∣ n := Finset.dvd_prod_of_mem _ hμ
      refine ⟨(q μ).num * r, ?_⟩
      rw [hr, Rat.cast_def]
      have : ((q μ).den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (q μ).den_nz
      push_cast
      field_simp
    choose! m hm using hint
    refine ⟨n, hn, ∑ μ ∈ s, Finsupp.single (m μ) (v μ 0), fun u ↦ ?_⟩
    rw [hsum, ← ContinuousLinearMap.mul_def, Finset.mul_sum,
      ← Finsupp.sum_finsetSum_index (fun i ↦ by simp) (fun i v w ↦ by simp [smul_add])]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have h1 := exp_neg_smul_mul_sum_pow (A := adCLM a) (m := l μ) (hd μ)
      (fun i ↦ by simpa [T, ContinuousLinearMap.mul_def] using hrec μ i) u
    have hexp : Complex.exp (μ * u) =
        Complex.exp (m μ * k * u / n) * Complex.exp (l μ * u) := by
      rw [← Complex.exp_add, hm μ hμ]
      congr 1
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp
      linear_combination u * hq μ
    rw [hexp, ← smul_smul, mul_smul_comm, h1, Finsupp.sum_single_index (by simp)]

end IsSolutionOn

end LieAlgebra
