/-
Values and derivatives of functions on a Stein domain relative to the weight of the peak functions.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Combination

/-!
# Jets relative to the weight

The value and the derivative of a function at a point in a chart, divided by the size of the peak
functions there.

## Main definitions

* `FurtherProofs.ContactClass.Stein.jet A R i b F α v`: such a combination.
* `FurtherProofs.ContactClass.Stein.complexTangent A i b`: a vector tangent to the levels of `ρ`,
  with its multiples by complex numbers.

## Main results

* `FurtherProofs.ContactClass.Stein.jet_eq`: the jet in a local form.
* `FurtherProofs.ContactClass.Stein.jet_combination`: the jet of a combination is linear in the
  coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass.Stein

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}

/-- The combination with the coefficients `α` and `1 / R` of the value and the derivative along `v`
of a function in a chart, relative to the weight. -/
def jet (A : PotentialAtlas ρ c) (R : ℝ) (i : Fin A.card) (b : ℂ × ℂ) (F : V → ℂ) (α : ℂ)
    (v : ℂ × ℂ) : ℂ :=
  Real.exp (-(R ^ 2 / 2 * ρ ((A.chart i).symm b))) *
    (α * F ((A.chart i).symm b) + (R : ℂ)⁻¹ * fderiv ℝ (F ∘ (A.chart i).symm) b v)

/-- A vector on which the complex linear part of the derivative of `ρ` in a chart vanishes. -/
def complexTangent (A : PotentialAtlas ρ c) (i : Fin A.card) (b : ℂ × ℂ) : ℂ × ℂ :=
  (-holoDeriv (ρ ∘ (A.chart i).symm) b (0, 1), holoDeriv (ρ ∘ (A.chart i).symm) b (1, 0))

variable {A : PotentialAtlas ρ c} {i : Fin A.card} {b : ℂ × ℂ}

/-- The vector is tangent to the levels of `ρ`, with its multiples. -/
theorem holoDeriv_complexTangent :
    holoDeriv (ρ ∘ (A.chart i).symm) b (complexTangent A i b) = 0 := by
  have h : complexTangent A i b = -holoDeriv (ρ ∘ (A.chart i).symm) b (0, 1) • ((1, 0) : ℂ × ℂ) +
      holoDeriv (ρ ∘ (A.chart i).symm) b (1, 0) • ((0, 1) : ℂ × ℂ) := by
    simp [complexTangent]
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The derivative of a peak function. -/
theorem hasFDerivAt_peak {u : ℂ × ℂ → ℝ} {h : ℂ × ℂ → ℂ} (hh : Differentiable ℂ h) (k : ℝ)
    (a z : ℂ × ℂ) : HasFDerivAt (peak k u h a)
      (peak k u h a z • ((k : ℂ) • (fderiv ℂ h z + holoDeriv u a))) z := by
  unfold peak
  have h1 := (holoDeriv u a).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const a)
  rw [ContinuousLinearMap.comp_id] at h1
  exact (((hh z).hasFDerivAt.add_const _).add h1).const_mul (k : ℂ) |>.cexp

/-- **The jet in a local form.** -/
theorem jet_eq {R : ℝ} (hR : R ≠ 0) {F : V → ℂ} {G : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hF : F ∘ (A.chart i).symm =ᶠ[𝓝 z]
      fun w => peak (R ^ 2) (A.convexPart i) (A.pot i) b w * G w)
    (hG : DifferentiableAt ℝ G z) (α : ℂ) (v : ℂ × ℂ) : jet A R i z F α v =
      Real.exp (-(R ^ 2 / 2 * ρ ((A.chart i).symm z))) *
        peak (R ^ 2) (A.convexPart i) (A.pot i) b z * (α * G z + (R : ℂ)⁻¹ * fderiv ℝ G z v +
          R * ((fderiv ℂ (A.pot i) z v + holoDeriv (A.convexPart i) b v) * G z)) := by
  have h1 := ((hasFDerivAt_peak (u := A.convexPart i) (A.differentiable_pot i) (R ^ 2) b
    z).restrictScalars ℝ).fun_mul hG.hasFDerivAt
  have h2 : F ((A.chart i).symm z) = peak (R ^ 2) (A.convexPart i) (A.pot i) b z * G z :=
    hF.eq_of_nhds
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR
  rw [jet, hF.fderiv_eq, h1.fderiv, h2]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars', smul_eq_mul]
  push_cast
  field_simp
  ring

variable [T2Space V] {N : Finset (ℂ × ℂ)} {R T : ℝ}

/-- The terms are smooth. -/
theorem contMDiff_basicTerm (hT : 1 ≤ T) (p : Fin A.card × N) (d : Fin 3 → ℂ) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (basicTerm A R T p d) :=
  contMDiff_spread (A.mem_maximalAtlas p.1) (A.subset_target p.1) hT
    (contDiffOn_univ.1 (((StableMappingClass.Moduli.contDiffOn_of_differentiableOn isOpen_univ
      (differentiable_peakTerm (A.differentiable_pot p.1) R d).differentiableOn)).restrict_scalars
        ℝ))

/-- The combinations are smooth. -/
theorem contMDiff_combination (hT : 1 ≤ T) (q : Fin A.card × N → Fin 3 → ℂ) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (combination A R T q) := by
  have h : combination A R T q = fun x => ∑ p, basicTerm A R T p (q p) x :=
    funext fun x => combination_eq_sum
  rw [h]
  exact contMDiff_finsetSum fun p _ => contMDiff_basicTerm hT p (q p)

omit [T2Space V] in
/-- A smooth function is differentiable in the charts. -/
theorem differentiableAt_comp_symm {F : V → ℂ} (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F)
    (i : Fin A.card) {b : ℂ × ℂ} (hb : b ∈ closedBall 0 4) :
    DifferentiableAt ℝ (F ∘ (A.chart i).symm) b :=
  ((hF.contMDiffAt.comp b ((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real
    (A.mem_maximalAtlas i))).contMDiffAt ((A.chart i).open_target.mem_nhds
      (A.subset_target i hb)))).contDiffAt).differentiableAt (by simp)

/-- **The jet of a combination is linear in the coefficients.** -/
theorem jet_combination (hT : 1 ≤ T) (q : Fin A.card × N → Fin 3 → ℂ) (i : Fin A.card)
    {b : ℂ × ℂ} (hb : b ∈ closedBall 0 4) (α : ℂ) (v : ℂ × ℂ) :
    jet A R i b (combination A R T q) α v =
      ∑ p, ∑ m, q p m * jet A R i b (basicTerm A R T p (Pi.single m 1)) α v := by
  have h : combination A R T q =
      fun x => ∑ p, ∑ m, q p m * basicTerm A R T p (Pi.single m 1) x :=
    funext fun x => combination_eq_sum.trans (Finset.sum_congr rfl fun p _ => basicTerm_eq_sum p _)
  have hd : HasFDerivAt (combination A R T q ∘ (A.chart i).symm)
      (∑ p, ∑ m, q p m • fderiv ℝ (basicTerm A R T p (Pi.single m 1) ∘ (A.chart i).symm) b) b := by
    rw [h]
    exact HasFDerivAt.fun_sum fun p _ => HasFDerivAt.fun_sum fun m _ =>
      (differentiableAt_comp_symm (contMDiff_basicTerm hT p _) i hb).hasFDerivAt.const_mul (q p m)
  rw [jet, hd.fderiv, h]
  simp only [jet, _root_.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => ?_ <;> ring

end FurtherProofs.ContactClass.Stein
