/-
A framed local system of the punctured plane with regular semisimple monodromy.
-/
import Canon.Lemmas.FockGoncharov.PunctureMonodromy
import Canon.Lemmas.FockGoncharov.WeylImage
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A puncture with regular semisimple monodromy

On the punctured plane the transport `diag (exp (c / 2), 1)`, for `c` the change of a logarithm,
has the monodromy `diag (-1, 1)` on every circle about the puncture: two eigenlines, and so a
framing for each of their orderings.

## Main definitions and statements

* `FockGoncharov.SemisimplePuncture.system σ`: the system framed by the ordering `σ`.
* `FockGoncharov.SemisimplePuncture.eventually_isEigenframe`: the eigenlines.
-/

open scoped MatrixGroups
open CategoryTheory Filter Topology Matrix HigherTeichmuller

noncomputable section

namespace FockGoncharov.SemisimplePuncture

open UnipotentPuncture (origin windingSystem circle norm_circle pathLogChange_circle)

/-- The eigenvalues `exp (c / 2)` and `1`. -/
def eigenvalues : Multiplicative ℂ →* (Fin 2 → ℂˣ) where
  toFun c i := if i = 0 then Units.mk0 (Complex.exp (c.toAdd / 2)) (Complex.exp_ne_zero _) else 1
  map_one' := funext fun i => by fin_cases i <;> simp
  map_mul' s t := funext fun i => by
    fin_cases i <;> simp [add_div, Complex.exp_add]

/-- The transport. -/
def rotor : Multiplicative ℂ →* PGL(2, ℂ) :=
  (ProjGenLinGroup.mk.comp diagonalGL).comp eigenvalues

theorem rotor_smul (σ : Equiv.Perm (Fin 2)) (c : Multiplicative ℂ) :
    rotor c • ((permGL σ : GL (Fin 2) ℂ) : Flag ℂ 2) = (permGL σ : GL (Fin 2) ℂ) := by
  refine (projGenLinGroup_smul_flag_eq_iff _ _).2 fun i j hij => ?_
  rw [mul_permGL]
  show ((1 : Matrix (Fin 2) (Fin 2) ℂ).submatrix σ id *
    (diagonalGL (eigenvalues c) : Matrix (Fin 2) (Fin 2) ℂ)) i (σ j) = 0
  simp [Matrix.mul_apply, Matrix.one_apply, coe_diagonalGL, (ne_of_lt (show j < i from hij)).symm]

/-- The system framed by the eigenlines in the order `σ`. -/
def system (σ : Equiv.Perm (Fin 2)) : FramedLocalSystem ℂ 2 origin where
  localSystem := windingSystem rotor
  flag _ _ := ((permGL σ : GL (Fin 2) ℂ) : Flag ℂ 2)
  flag_flat _ := ⟨Set.univ, univ_mem, fun _ _ _ _ => (rotor_smul σ _).symm⟩

theorem eigenvalues_injective :
    Function.Injective (eigenvalues (.ofAdd (2 * Real.pi * Complex.I))) := by
  have h : Complex.exp (2 * Real.pi * Complex.I / 2) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | simp [eigenvalues, Units.ext_iff, h] at hij
  all_goals norm_num at hij

/-- The puncture is off the boundary. -/
theorem zero_notMem_boundary : (0 : ℂ) ∉ TopManifold.boundary 2 ℂ := by
  rw [← TopManifold.preimage_boundary Complex.orthonormalBasisOneI.repr.toHomeomorph,
    TopManifold.boundary_euclideanSpace]
  simp

/-- Near the puncture the coordinate lines are eigenlines of the monodromy of loops as small as
one likes. -/
theorem eventually_isEigenframe (p : origin) {U : Set ℂ} (hU : U ∈ 𝓝 (p : ℂ)) :
    ∀ᶠ z in comap Subtype.val (𝓝 (p : ℂ)), (system 1).IsEigenframe p U z 1 := by
  have hp : (p : ℂ) = 0 := Finset.mem_singleton.1 p.2
  rw [hp] at hU ⊢
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine mem_comap.2 ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun z hz => ⟨?_, circle z, _,
    fun t => hεU ?_, eigenvalues_injective, ?_⟩⟩
  · show ((permGL 1 : GL (Fin 2) ℂ) : Flag ℂ 2) = _
    exact congrArg _ (Units.ext (by simp [permGL]))
  · rw [Metric.mem_ball, dist_zero_right, norm_circle]
    simpa using hz
  · show rotor (.ofAdd (Complex.pathLogChange Subtype.val (circle z))) = _
    rw [pathLogChange_circle]
    simp [rotor]

end FockGoncharov.SemisimplePuncture
