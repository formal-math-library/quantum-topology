/-
Paths in Teichmüller space whose velocity is the cocycle of an Eichler integral.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.QuadraticPairing
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.PathVelocity

/-!
# Paths with the velocity of a quadratic differential

Let the matrices of the generators along a path in Teichmüller space have as their velocity the
cocycle of the Eichler integral of a quadratic differential `q`.  The velocity of the complex
structures of the path pairs with the quadratic differentials as `2y² q` does.

## Main result

* `FurtherNotions.HitchinFormula.integral_beltramiVelocity_eq_of_cocycle`
-/

open Complex Matrix MeasureTheory Filter FlatConnection
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge QuantumRep.SUn LaszloHitchin
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinFormula

variable {g : ℕ}

/-- A function that the generators of the group of a surface multiply by a power of their derivative
is multiplied so by the whole group. -/
theorem apply_moebius_of_generators {ι : RelatorGroup g →* SL(2, ℝ)} {W : ℂ → ℂ} (k : ℤ)
    (h : ∀ x, ∀ z ∈ upperHalfPlaneSet, W (moebius (ι (PresentedGroup.of x)) z) =
      deriv (moebius (ι (PresentedGroup.of x))) z ^ k * W z) (γ : RelatorGroup g) :
    ∀ z ∈ upperHalfPlaneSet, W (moebius (ι γ) z) = deriv (moebius (ι γ)) z ^ k * W z := by
  have h1 : ∀ z ∈ upperHalfPlaneSet, deriv (moebius 1) z = 1 := fun z hz => by
    rw [(hasDerivAt_moebius 1 hz).deriv]
    simp
  let H : Subgroup (RelatorGroup g) :=
    { carrier := {γ | ∀ z ∈ upperHalfPlaneSet,
        W (moebius (ι γ) z) = deriv (moebius (ι γ)) z ^ k * W z}
      one_mem' := fun z hz => by rw [map_one, moebius_one hz, h1 z hz, _root_.one_zpow, one_mul]
      mul_mem' := fun {γ δ} hγ hδ z hz => by
        rw [map_mul, moebius_mul _ _ hz, deriv_moebius_mul _ _ hz, hγ _ (moebius_mem _ hz), hδ z hz,
          mul_zpow, mul_assoc]
      inv_mem' := fun {γ} hγ z hz => by
        have h2 := hγ _ (moebius_mem (ι γ⁻¹) hz)
        have h3 := deriv_moebius_mul (ι γ) (ι γ⁻¹) hz
        rw [← map_mul, mul_inv_cancel, map_one, h1 z hz] at h3
        rw [← moebius_mul _ _ hz, ← map_mul, mul_inv_cancel, map_one, moebius_one hz] at h2
        rw [h2, ← mul_assoc, ← mul_zpow, mul_comm (deriv _ z), ← h3, _root_.one_zpow, one_mul] }
  exact PresentedGroup.generated_by _ H h γ

/-- The velocity of a point under a path of matrices with the velocity `η` from the left. -/
theorem hasDerivAt_moebius_of_velocity {A : ℝ → SL(2, ℝ)} {η : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun τ => A τ i j) ((η * (A t).1) i j) t) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : HasDerivAt (fun τ => moebius (A τ) z)
      (complexify η * fieldMatrix (moebius (A t) z)).trace t := by
  have h0 := denom_moebius_ne_zero (A t) hz
  have h1 := fun i j => (hA i j).ofReal_comp
  refine ((((h1 0 0).mul_const z).add (h1 0 1)).div (((h1 1 0).mul_const z).add (h1 1 1))
    h0).congr_deriv ?_
  simp [fieldMatrix, moebius, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

variable {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {χ : ℂ → ℝ}

/-- **The velocity of a path with the cocycle of a quadratic differential**, against the quadratic
differentials. -/
theorem integral_beltramiVelocity_eq_of_cocycle (hg : 2 ≤ g) (hc : IsSmoothMarkingCurve c)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (h0 : c 0 = h) (hχ : IsCutoff (markingHom h) χ)
    (q : quadraticDifferentials (markingHom h)) (hv : ∀ x, markingVelocity c 0 x =
      eichlerCocycle q (PresentedGroup.of x) * (markedGenerator h x).1)
    (p : quadraticDifferentials (markingHom h)) :
    ∫ z, χ z • (beltramiVelocity c χ z * conj (p.1 z)) =
      ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * q.1 z * conj (p.1 z)) := by
  subst h0
  have hU := isOpen_upperHalfPlaneSet
  have hp := isProperCocompact_markingHom hg (hc.1 0)
  have hι : ∀ x, markingHom (c 0) (PresentedGroup.of x) = markedGenerator (c 0) x :=
    markingHom_of hg (hc.1 0)
  have hV := contDiffOn_pathVelocity hg hc hχ
  have hE := contDiffOn_eichlerField q
  have hB := contDiffOn_beltramiVelocity hg hc hχ
  have hW := apply_moebius_of_generators (ι := markingHom (c 0))
    (W := fun z => pathVelocity c χ z - eichlerField q z) 1 fun x z hz => by
      have e1 := (hasDerivAt_moebius_markedGenerator hg hc hχ hz x).unique
        (hasDerivAt_moebius_of_velocity (η := eichlerCocycle q (PresentedGroup.of x))
          (fun i j => (((hc.2 x i j).differentiable (by simp)) 0).hasDerivAt.congr_deriv
            (congrFun (congrFun (hv x) i) j)) hz)
      have e2 := eichlerField_moebius q (PresentedGroup.of x) hz
      rw [hι] at e2 ⊢
      rw [zpow_one]
      linear_combination e1 - e2
  simp only [zpow_one] at hW
  have key := integral_dzbar_mul_eq_zero hp hχ ((hV.sub hE).of_le (by norm_num)) hW p
  have h1 : ∀ {f : ℂ → ℂ}, ContinuousOn f upperHalfPlaneSet →
      Integrable fun z => χ z • (f z * conj (p.1 z)) := fun hf => integrable_cutoff hχ (hf.mul
    (continuous_conj.comp_continuousOn (continuousOn_quadraticDifferential p)))
  have h2 : ContinuousOn (fun z => 2 * (z.im : ℂ) ^ 2 * q.1 z) upperHalfPlaneSet :=
    (by fun_prop : Continuous fun z : ℂ => 2 * (z.im : ℂ) ^ 2).continuousOn.mul
      (continuousOn_quadraticDifferential q)
  rw [← sub_eq_zero, ← integral_sub (h1 hB.continuousOn) (h1 h2)]
  refine Eq.trans ?_ ((congrArg conj key).trans (map_zero _))
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  · beta_reduce
    rw [dzbar_sub ((hV.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
      ((hE.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)), dzbar_pathVelocity hg hc hχ hz,
      dzbar_eichlerField q hz]
    simp [Complex.conj_ofNat]
    ring
  · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]

end FurtherNotions.HitchinFormula
