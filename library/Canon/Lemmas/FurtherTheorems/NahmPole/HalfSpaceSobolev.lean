/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.NahmPole.HalfSpaceModel

/-!
# The weighted Sobolev spaces of the half-space

The weak derivatives `s ∂ᵤ` along the edge vector fields obey the product rule. So the product with
`s^λ` is an isomorphism from `H¹₀(ℝ⁴₊)` to the weighted space `s^λ H¹₀(ℝ⁴₊)`, which Mazzeo and
Witten define in this way.

## Main results

* `FurtherTheorems.NahmPole.IsEdgeJet.smul`: the product rule.
* `FurtherTheorems.NahmPole.HalfSpaceSobolev.exists_equiv_rpow_smul`: the isomorphism.
-/

open MeasureTheory Set Filter Topology KapustinWitten
open scoped ENNReal Distributions ContDiff

noncomputable section

namespace FurtherTheorems.NahmPole

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The product of a test function and a smooth function on the half-space. -/
def mulTest {g : Coord → ℝ} (hg : ContDiffOn ℝ ∞ g openHalfSpace) (χ : 𝓓(openHalfSpace, ℝ)) :
    𝓓(openHalfSpace, ℝ) where
  toFun z := g z * χ z
  contDiff' := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport χ
    · exact (hg.contDiffAt (openHalfSpace.isOpen.mem_nhds (χ.tsupport_subset hz))).mul
        χ.contDiff.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      rw [hy, Pi.zero_apply, mul_zero]
  hasCompactSupport' := χ.hasCompactSupport.mul_left
  tsupport_subset' := tsupport_mul_subset_right.trans χ.tsupport_subset

/-- The product rule for the weak derivatives along the edge vector fields. -/
theorem IsEdgeJet.smul {lam : ℝ} {f : Coord → V × (Fin 4 → V)}
    (hf : MemLp f 2 (halfSpaceMeasure lam)) (h : IsEdgeJet f) {g : Coord → ℝ}
    (hg : ContDiffOn ℝ ∞ g openHalfSpace) :
    IsEdgeJet fun z => (g z • (f z).1, fun μ =>
      g z • (f z).2 μ + (z 3 * fderiv ℝ g z (Pi.single μ 1)) • (f z).1) := by
  intro χ ℓ μ
  have hm := openHalfSpace.isOpen.measurableSet
  have hdg : ContinuousOn (fun z => fderiv ℝ g z (Pi.single μ 1)) openHalfSpace :=
    (hg.continuousOn_fderiv_of_isOpen openHalfSpace.isOpen (by simp)).clm_apply continuousOn_const
  have h1 := h (mulTest hg χ) ℓ μ
  have h0 := integrableOn_pairing hf (mulTest hg χ) ℓ μ
  have h2 : IntegrableOn (fun z => χ z * fderiv ℝ g z (Pi.single μ 1) * ℓ (f z).1) openHalfSpace :=
    integrableOn_mul_of_memLp hf (χ.continuous.continuousOn.mul hdg)
      χ.hasCompactSupport.isCompact χ.tsupport_subset
      (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
      (ℓ.comp (ContinuousLinearMap.fst ℝ V (Fin 4 → V)))
  have h3 : ∀ z ∈ openHalfSpace, fderiv ℝ (mulTest hg χ) z (Pi.single μ 1) =
      g z * fderiv ℝ χ z (Pi.single μ 1) + χ z * fderiv ℝ g z (Pi.single μ 1) := fun z hz => by
    have h4 := ((hg.contDiffAt (openHalfSpace.isOpen.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.mul (χ.contDiff.differentiable (by simp) z).hasFDerivAt
    exact (DFunLike.congr_fun h4.fderiv _).trans (by simp)
  have e1 : ∫ z in openHalfSpace, fderiv ℝ χ z (Pi.single μ 1) * ℓ (g z • (f z).1) =
      (∫ z in openHalfSpace, fderiv ℝ (mulTest hg χ) z (Pi.single μ 1) * ℓ (f z).1) -
        ∫ z in openHalfSpace, χ z * fderiv ℝ g z (Pi.single μ 1) * ℓ (f z).1 := by
    rw [← integral_sub h0.1 h2]
    refine setIntegral_congr_fun hm fun z hz => ?_
    simp only [h3 z hz, map_smul, smul_eq_mul]
    ring
  have e2 : ∫ z in openHalfSpace, χ z / z 3 *
      ℓ (g z • (f z).2 μ + (z 3 * fderiv ℝ g z (Pi.single μ 1)) • (f z).1) =
      (∫ z in openHalfSpace, mulTest hg χ z / z 3 * ℓ ((f z).2 μ)) +
        ∫ z in openHalfSpace, χ z * fderiv ℝ g z (Pi.single μ 1) * ℓ (f z).1 := by
    rw [← integral_add h0.2 h2]
    refine setIntegral_congr_fun hm fun z hz => ?_
    have hz : z 3 ≠ 0 := ne_of_gt hz
    have h5 : mulTest hg χ z = g z * χ z := rfl
    simp only [h5, map_add, map_smul, smul_eq_mul]
    field_simp
  rw [e1, e2, h1]
  ring

/-- The change of the derivatives `s ∂ᵤ` of a function by its product with `s ^ p`. -/
def jetShear (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (p : ℝ) :
    V × (Fin 4 → V) →L[ℝ] V × (Fin 4 → V) :=
  (ContinuousLinearMap.fst ℝ V (Fin 4 → V)).prod (ContinuousLinearMap.pi fun μ =>
    (ContinuousLinearMap.proj μ).comp (ContinuousLinearMap.snd ℝ V (Fin 4 → V)) +
      (Pi.single 3 p : Coord) μ • ContinuousLinearMap.fst ℝ V (Fin 4 → V))

theorem jetShear_apply (p : ℝ) (x : V × (Fin 4 → V)) :
    jetShear V p x = (x.1, fun μ => x.2 μ + (Pi.single 3 p : Coord) μ • x.1) :=
  rfl

theorem jetShear_jetShear (p : ℝ) (x : V × (Fin 4 → V)) : jetShear V (-p) (jetShear V p x) = x := by
  refine Prod.ext rfl (funext fun μ => ?_)
  simp only [jetShear_apply, Pi.single_neg, Pi.neg_apply, neg_smul, add_neg_cancel_right]

/-- The product with a power of `s` of a function in `s ^ λ H¹₀`, with its derivatives. -/
theorem IsEdgeJet.rpow_smul {lam : ℝ} {f : Coord → V × (Fin 4 → V)}
    (hf : MemLp f 2 (halfSpaceMeasure lam)) (h : IsEdgeJet f) (p : ℝ) :
    IsEdgeJet fun z => z 3 ^ p • jetShear V p (f z) := by
  have hg : ContDiffOn ℝ ∞ (fun z : Coord => z 3 ^ p) openHalfSpace := fun z hz =>
    ((contDiffAt_apply ℝ ℝ 3 z).rpow_const_of_ne (ne_of_gt hz)).contDiffWithinAt
  refine (h.smul hf hg).congr ?_
  filter_upwards [ae_restrict_mem openHalfSpace.isOpen.measurableSet] with z hz
  have hz : 0 < z 3 := hz
  have h1 : HasFDerivAt (fun w : Coord => w 3 ^ p) _ z :=
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z).rpow_const (Or.inl hz.ne')
  have h2 (μ : Fin 4) : z 3 * fderiv ℝ (fun w : Coord => w 3 ^ p) z (Pi.single μ 1) =
      z 3 ^ p * (Pi.single 3 p : Coord) μ := by
    have h3 : fderiv ℝ (fun w : Coord => w 3 ^ p) z (Pi.single μ 1) =
        p * z 3 ^ (p - 1) * (Pi.single μ 1 : Coord) 3 := by
      rw [h1.fderiv]
      rfl
    rw [h3, Real.rpow_sub_one hz.ne', Pi.single_apply, Pi.single_apply]
    by_cases hμ : μ = 3
    · rw [if_pos hμ, if_pos hμ.symm]
      field_simp
    · rw [if_neg hμ, if_neg (Ne.symm hμ), mul_zero, mul_zero, mul_zero]
  refine Prod.ext rfl (funext fun μ => ?_)
  simp only [jetShear_apply, Prod.smul_snd, Pi.smul_apply, smul_add, h2, mul_smul]

/-- The product with `s ^ (λ' - λ)` of the functions in `s ^ λ L²` and of their derivatives. -/
def sobolevShift (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (lam lam' : ℝ) :
    HalfSpaceLebesgue (V × (Fin 4 → V)) lam →L[ℝ] HalfSpaceLebesgue (V × (Fin 4 → V)) lam' :=
  ((weightIsometry _ lam').symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((jetShear V (lam' - lam)).compLpL 2 _)).comp
      (weightIsometry _ lam).toContinuousLinearEquiv.toContinuousLinearMap

theorem coeFn_sobolevShift (lam lam' : ℝ) (f : HalfSpaceLebesgue (V × (Fin 4 → V)) lam) :
    sobolevShift V lam lam' f =ᵐ[volume.restrict openHalfSpace]
      fun z => z 3 ^ (lam' - lam) • jetShear V (lam' - lam) (f z) := by
  have h1 := ae_restrict_of_ae_halfSpaceMeasure (memLp_of_weight (lam := lam')
    (Lp.memLp ((jetShear V (lam' - lam)).compLpL 2 _ (weightIsometry _ lam f)))).coeFn_toLp
  filter_upwards [h1, (jetShear V (lam' - lam)).coeFn_compLpL (weightIsometry _ lam f),
    coeFn_weightIsometry lam f, ae_restrict_mem openHalfSpace.isOpen.measurableSet]
    with z h1 h2 h3 hz
  have hz : 0 < z 3 := hz
  refine h1.trans ?_
  rw [h2, h3, map_smul, smul_smul, ← Real.rpow_add hz, sub_eq_add_neg]

theorem sobolevShift_mem {lam : ℝ} (lam' : ℝ) (f : HalfSpaceSobolev V lam) :
    sobolevShift V lam lam' f ∈ HalfSpaceSobolev V lam' :=
  (f.2.rpow_smul (Lp.memLp f.1) _).congr (coeFn_sobolevShift lam lam' f.1)

theorem sobolevShift_sobolevShift (lam lam' : ℝ) (f : HalfSpaceLebesgue (V × (Fin 4 → V)) lam) :
    sobolevShift V lam' lam (sobolevShift V lam lam' f) = f := by
  refine Lp.ext (ae_halfSpaceMeasure_iff.2 ?_)
  filter_upwards [coeFn_sobolevShift lam' lam (sobolevShift V lam lam' f),
    coeFn_sobolevShift lam lam' f, ae_restrict_mem openHalfSpace.isOpen.measurableSet]
    with z h1 h2 hz
  have hz : 0 < z 3 := hz
  rw [h1, h2, map_smul, smul_smul, ← Real.rpow_add hz, ← neg_sub lam' lam, jetShear_jetShear,
    neg_add_cancel, Real.rpow_zero, one_smul]

/-- **The functions in `s^λ H¹₀(ℝ⁴₊)` are the products of `s^λ` with the functions in `H¹₀(ℝ⁴₊)`**,
and the product is an isomorphism of the two spaces. -/
theorem HalfSpaceSobolev.exists_equiv_rpow_smul (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] (lam : ℝ) :
    ∃ e : HalfSpaceSobolev V 0 ≃L[ℝ] HalfSpaceSobolev V lam,
      ∀ f, ∀ᵐ z ∂volume.restrict openHalfSpace, ((e f).1 z).1 = z 3 ^ lam • (f.1 z).1 := by
  refine ⟨ContinuousLinearEquiv.equivOfInverse
    (((sobolevShift V 0 lam).comp (HalfSpaceSobolev V 0).subtypeL).codRestrict _
      (sobolevShift_mem lam))
    (((sobolevShift V lam 0).comp (HalfSpaceSobolev V lam).subtypeL).codRestrict _
      (sobolevShift_mem 0))
    (fun f => Subtype.ext (sobolevShift_sobolevShift 0 lam f.1))
    fun f => Subtype.ext (sobolevShift_sobolevShift lam 0 f.1), fun f => ?_⟩
  filter_upwards [coeFn_sobolevShift 0 lam f.1] with z hz
  refine (congrArg Prod.fst hz).trans ?_
  rw [sub_zero]
  rfl

end FurtherTheorems.NahmPole

end
