/-
Spinors of rank two as automorphic functions with values in matrices.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.HolomorphicKernel
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Forms
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Basic

/-!
# The factor of automorphy of spinors

A flat bundle of rank two without spinors gives a factor of automorphy with values in the matrices
of size two that has no holomorphic forms, and neither has its dual: the bundle is its own dual.

## Main definitions

* `FurtherTheory.Faithful.spinorFactor`, `FurtherTheory.Faithful.HasNoSpinor`

## Main results

* `FurtherTheory.Faithful.HasNoSpinor.isAcyclicFactor`
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {z : ℂ}

/-- The flat bundle has no spinors but zero. -/
def HasNoSpinor (ι : Γ →* SL(2, ℝ)) (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) : Prop :=
  ∀ s, IsSpinor ι ρ s → ∀ z ∈ upperHalfPlaneSet, s z = 0

/-- The factor of automorphy of spinors. -/
def spinorFactor (ι : Γ →* SL(2, ℝ)) (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) (γ : Γ)
    (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (automorphyFactor (ι γ) z)⁻¹ • star (ρ γ).1

/-- The factor of a product. -/
theorem automorphyFactor_mul_moebius (a b : SL(2, ℝ)) (hz : z ∈ upperHalfPlaneSet) :
    automorphyFactor (a * b) z = automorphyFactor a (moebius b z) * automorphyFactor b z := by
  have h := automorphyFactor_ne_zero b hz
  simp only [automorphyFactor, moebius, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, ofReal_add, ofReal_mul] at h ⊢
  field_simp
  ring

/-- The factor of spinors is a factor of automorphy. -/
theorem isFactor_spinorFactor : IsFactor ι (spinorFactor ι ρ) where
  one_eq z _ := by simp [spinorFactor, automorphyFactor]
  mul_eq γ δ z hz := by
    rw [spinorFactor, spinorFactor, spinorFactor, map_mul, automorphyFactor_mul_moebius _ _ hz,
      smul_mul_smul_comm, mul_inv_rev, map_mul, Submonoid.coe_mul, star_mul]

/-- The factor of spinors is inverse to the transformation of spinors. -/
theorem spinorFactor_mul_eq_iff {γ : Γ} (hz : z ∈ upperHalfPlaneSet)
    {a b : Matrix (Fin 2) (Fin 2) ℂ} :
    spinorFactor ι ρ γ z * a = b ↔ a = automorphyFactor (ι γ) z • ((ρ γ).1 * b) := by
  have h0 := automorphyFactor_ne_zero (ι γ) hz
  have h1 : star (ρ γ).1 * (ρ γ).1 = 1 := Matrix.mem_unitaryGroup_iff'.1 (ρ γ).2.1
  have h2 : (ρ γ).1 * star (ρ γ).1 = 1 := Matrix.mem_unitaryGroup_iff.1 (ρ γ).2.1
  constructor
  · rintro rfl
    rw [spinorFactor, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h2, one_mul, smul_smul,
      mul_inv_cancel₀ h0, one_smul]
  · rintro rfl
    rw [spinorFactor, smul_mul_smul_comm, ← mul_assoc, h1, one_mul, inv_mul_cancel₀ h0, one_smul]

/-- The factor of spinors is holomorphic. -/
theorem differentiableOn_spinorFactor (γ : Γ) :
    DifferentiableOn ℂ (spinorFactor ι ρ γ) upperHalfPlaneSet := fun z hz => by
  have h1 : DifferentiableAt ℂ (automorphyFactor (ι γ)) z := by
    unfold automorphyFactor
    fun_prop
  exact ((h1.inv (automorphyFactor_ne_zero _ hz)).smul_const _).differentiableWithinAt

/-- The columns of a matrix as a linear map. -/
def columnCLM (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Fin 2 → ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M i => M i k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The columns of an automorphic function are transformed as spinors. -/
theorem IsAutomorphic.columnCLM_moebius {u : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : IsAutomorphic ι (spinorFactor ι ρ) u) (k : Fin 2) (γ : Γ) (hz : z ∈ upperHalfPlaneSet) :
    columnCLM k (u (moebius (ι γ) z)) =
      automorphyFactor (ι γ) z • (ρ γ).1.mulVec (columnCLM k (u z)) := by
  rw [(spinorFactor_mul_eq_iff hz).1 (hu γ z hz), map_smul]
  rfl

/-- The columns of a holomorphic automorphic function are spinors. -/
theorem IsAutomorphic.isSpinor {u : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : IsAutomorphic ι (spinorFactor ι ρ) u) (hud : DifferentiableOn ℂ u upperHalfPlaneSet)
    (k : Fin 2) : IsSpinor ι ρ fun z => columnCLM k (u z) :=
  ⟨(columnCLM k).differentiable.comp_differentiableOn hud, fun γ _ => hu.columnCLM_moebius k γ⟩

/-- A bundle without spinors has no holomorphic forms. -/
theorem HasNoSpinor.hasNoForm (h0 : HasNoSpinor ι ρ) : HasNoForm ι (spinorFactor ι ρ) :=
  fun _ hv hvj y hy => Matrix.ext fun i k => congrFun (h0 _ (hvj.isSpinor hv k) y hy) i

/-- The adjoint of a unitary matrix with determinant one. -/
theorem star_eq_adjugate (a : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    star a.1 = a.1.adjugate := by
  have h1 : star a.1 * a.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 a.2.1
  have h2 : a.1.det = 1 := a.2.2
  calc star a.1 = star a.1 * (a.1 * a.1.adjugate) := by
        rw [Matrix.mul_adjugate, h2, one_smul, mul_one]
    _ = a.1.adjugate := by rw [← mul_assoc, h1, one_mul]

/-- The matrices as functionals on matrices, by the determinant of columns. -/
def dualMatrix : Module.Dual ℂ (Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ψ := Matrix.of ![fun k => ψ (Matrix.single 1 k 1), fun k => -ψ (Matrix.single 0 k 1)]
  map_add' ψ χ := by ext i k; fin_cases i <;> simp [add_comm]
  map_smul' c ψ := by ext i k; fin_cases i <;> simp

/-- The matrix determines the functional. -/
theorem injective_dualMatrix : Function.Injective dualMatrix :=
  (injective_iff_map_eq_zero _).2 fun ψ hψ => by
    have h1 : ∀ i k, ψ (Matrix.single i k 1) = 0 := fun i k => by
      fin_cases i
      · exact neg_eq_zero.1 (congrFun (congrFun hψ 1) k)
      · exact congrFun (congrFun hψ 0) k
    refine LinearMap.ext fun a => ?_
    have h2 : a = ∑ i, ∑ k, a i k • Matrix.single i k 1 := by
      simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single a
    rw [h2, map_sum]
    simp only [map_sum, map_smul, h1, smul_zero, Finset.sum_const_zero, LinearMap.zero_apply]

/-- **The bundle is its own dual.** -/
theorem IsDualForm.isAutomorphic_dualMatrix {φ : ℂ → Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ}
    (hφ : IsDualForm ι (spinorFactor ι ρ) φ) :
    IsAutomorphic ι (spinorFactor ι ρ) fun z => dualMatrix (φ z) := fun γ z hz => by
  rw [spinorFactor_mul_eq_iff hz]
  have h2 : ∀ a, φ (moebius (ι γ) z) a =
      automorphyFactor (ι γ) z * φ z ((ρ γ).1.adjugate * a) := fun a => by
    have h3 := hφ.deriv_mul γ z hz a
    have h4 := automorphyFactor_ne_zero (ι γ) hz
    rw [deriv_moebius_eq _ hz, spinorFactor, smul_mul_assoc, map_smul, smul_eq_mul,
      star_eq_adjugate] at h3
    field_simp at h3
    linear_combination h3
  have h5 : ∀ i k, (ρ γ).1.adjugate * Matrix.single i k 1 = (ρ γ).1.adjugate 0 i •
      Matrix.single 0 k 1 + (ρ γ).1.adjugate 1 i • Matrix.single 1 k 1 := fun i k => by
    ext a b
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases k <;>
      simp [Matrix.mul_apply, Matrix.single_apply]
  have h6 : ∀ k, dualMatrix (φ z) 0 k = φ z (Matrix.single 1 k 1) ∧
      dualMatrix (φ z) 1 k = -φ z (Matrix.single 0 k 1) := fun k => ⟨rfl, rfl⟩
  ext i k
  beta_reduce
  rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, (h6 k).1, (h6 k).2]
  fin_cases i
  · refine (h2 (Matrix.single 1 k 1)).trans ?_
    rw [h5, map_add, map_smul, map_smul, Matrix.adjugate_fin_two]
    simp [-mul_eq_mul_left_iff]
    ring
  · refine (congrArg Neg.neg (h2 (Matrix.single 0 k 1))).trans ?_
    rw [h5, map_add, map_smul, map_smul, Matrix.adjugate_fin_two]
    simp [-mul_eq_mul_left_iff]
    ring

/-- **A bundle without spinors has no holomorphic forms of the dual factor.** -/
theorem HasNoSpinor.hasNoDualForm (h0 : HasNoSpinor ι ρ) : HasNoDualForm ι (spinorFactor ι ρ) :=
  fun φ hφ y hy => by
    have h1 := injective_dualMatrix ((h0.hasNoForm _ (hφ.differentiableOn_linearMap dualMatrix)
      hφ.isAutomorphic_dualMatrix y hy).trans (map_zero _).symm)
    exact ContinuousLinearMap.ext fun a => LinearMap.congr_fun h1 a

end FurtherTheory.Faithful

end
