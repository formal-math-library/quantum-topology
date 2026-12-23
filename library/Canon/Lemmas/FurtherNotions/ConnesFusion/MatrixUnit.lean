import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality
import Canon.Lemmas.VonNeumann.DiagonalTensor

/-!
# Matrix units

A bimodule over `ℂ ⊕ ℂ` is a `2 × 2` matrix of Hilbert spaces. The matrix units are those whose
only entry is a line, and they are multiplied by Connes fusion.

## Main definitions

* `FurtherNotions.MatrixUnit.line`: the matrix unit with its line in place `(i, j)`.
* `FurtherNotions.MatrixUnit.product`: its fusion with the matrix unit in place `(j, k)`.

## Main results

* `FurtherNotions.MatrixUnit.subsingleton_fusion`: all other products vanish.
-/

open VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace FurtherNotions.MatrixUnit

/-- An entry of a diagonal operator is at most its norm. -/
theorem norm_entry_le (i : Fin 2) (x : Plane.diag.toStarSubalgebra) :
    ‖Plane.entry i x‖ ≤ ‖(x : Plane.Space →L[ℂ] Plane.Space)‖ := by
  have h := (x : Plane.Space →L[ℂ] Plane.Space).le_opNorm (Plane.basisVector i)
  rwa [Plane.diag_basisVector x.2, norm_smul, PiLp.norm_single, norm_one, mul_one, mul_one] at h

/-- The entries of `ℂ ⊕ ℂ` act normally on a line. -/
theorem isNormalMap_entry (i : Fin 2) : IsNormalMap fun x : Plane.diag.toStarSubalgebra =>
    Plane.entry i x • (1 : ℂ →L[ℂ] ℂ) :=
  isNormalMap_of_finiteDimensional ((Plane.entry i).toAlgHom.toLinearMap.smulRight
    (1 : ℂ →L[ℂ] ℂ)) fun x => by
      show ‖Plane.entry i x • (1 : ℂ →L[ℂ] ℂ)‖ ≤ _
      rw [norm_smul, norm_one, mul_one]
      exact norm_entry_le i x

/-- The matrix unit in place `(i, j)`: a line on which `ℂ ⊕ ℂ` acts from the left through its `i`-th
entry and from the right through its `j`-th. -/
def line (i j : Fin 2) : Bimodule Plane.diag Plane.diag where
  space := ℂ
  left := (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).comp (Plane.entry i)
  right := (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)ᵐᵒᵖ).comp (Plane.entry j)
  left_normal := isNormalMap_entry i
  right_normal := isNormalMap_entry j
  left_right_comm x y := ContinuousLinearMap.ext fun v => by
    show Plane.entry i x * (Plane.entry j y * v) = Plane.entry j y * (Plane.entry i x * v)
    ring

/-- The left action on a matrix unit. -/
theorem line_left (i j : Fin 2) (x : Plane.diag.toStarSubalgebra) (v : (line i j).space) :
    (line i j).left x v = Plane.entry i x • v := rfl

/-- The right action on a matrix unit. -/
theorem line_right (i j : Fin 2) (y : Plane.diag.toStarSubalgebra) (v : (line i j).space) :
    ((line i j).right y).unop v = Plane.entry j y • v := rfl

/-- The matrix units in places `(i, j)` and `(k, l)` have product zero if `j ≠ k`. -/
theorem subsingleton_fusion {i j k l : Fin 2} (h : j ≠ k) {S : StandardForm Plane.diag}
    (F : RelativeTensorProduct S (line i j) (line k l)) : Subsingleton F.toBimodule.space := by
  obtain ⟨e, he⟩ := Plane.bijective_entry.2 (Pi.single j 1)
  have hj : Plane.entry j e = 1 := (congrFun he j).trans (Pi.single_eq_same j 1)
  have hk : Plane.entry k e = 0 := (congrFun he k).trans (Pi.single_eq_of_ne h.symm 1)
  have h0 : ∀ ξ η, F.tmul ξ η = 0 := fun ξ η => by
    have hξ : (ξ : S.space →L[ℂ] (line i j).space) = ξ.1 ∘L S.rep e := by
      rw [← S.right_of_mem_center e (mem_commutant_iff.2 fun g hg =>
        congrArg Subtype.val (Plane.diag_mul_comm ⟨g, hg⟩ e)),
        StandardForm.mem_boundedVectors.1 ξ.2 e]
      refine ContinuousLinearMap.ext fun v => ?_
      rw [ContinuousLinearMap.comp_apply, line_right, hj, one_smul]
    rw [F.tmul_balanced ξ ξ e η hξ, line_left, hk, zero_smul]
    exact (F.tmulₗ ξ).map_zero
  have h1 : ContinuousLinearMap.id ℂ F.toBimodule.space = 0 := F.ext_tmul fun ξ η => h0 ξ η
  exact ⟨fun v w => (DFunLike.congr_fun h1 v).trans (DFunLike.congr_fun h1 w).symm⟩

/-- The number by which a bounded vector of a matrix unit multiplies the `j`-th coordinate. -/
def value {i j : Fin 2} (ξ : Plane.diagStandard.boundedVectors (line i j)) : ℂ :=
  ξ.1 (Plane.basisVector j)

/-- The inner product of bounded vectors of a matrix unit. -/
theorem entry_innerN {i j : Fin 2} (ξ ξ' : Plane.diagStandard.boundedVectors (line i j)) :
    Plane.entry j (StandardForm.innerN ξ ξ') = conj (value ξ) * value ξ' := by
  have h := StandardForm.inner_rep_innerN ξ ξ' (Plane.basisVector j) (Plane.basisVector j)
  have h1 : ⟪Plane.basisVector j, (StandardForm.innerN ξ ξ').1 (Plane.basisVector j)⟫_ℂ =
      Plane.entry j (StandardForm.innerN ξ ξ') := by
    rw [Plane.diag_basisVector (StandardForm.innerN ξ ξ').2 j]
    simp [Plane.entry]
  exact h1.symm.trans (h.trans (RCLike.inner_apply' (value ξ) (value ξ')))

/-- The `j`-th coordinate as a bounded vector of the matrix unit in place `(i, j)`. -/
def coordinate (i j : Fin 2) : Plane.diagStandard.boundedVectors (line i j) :=
  ⟨(EuclideanSpace.proj j : Plane.Space →L[ℂ] ℂ), StandardForm.mem_boundedVectors.2 fun y =>
    ContinuousLinearMap.ext fun v => Plane.diag_apply y.2 v j⟩

/-- It multiplies by one. -/
theorem value_coordinate (i j : Fin 2) : value (coordinate i j) = 1 := by
  show (Plane.basisVector j) j = 1
  simp

/-- The matrix units in places `(i, j)` and `(j, k)` have the one in place `(i, k)` as product. -/
def product (i j k : Fin 2) :
    RelativeTensorProduct Plane.diagStandard (line i j) (line j k) where
  toBimodule := line i k
  tmul ξ η := value ξ • η
  inner_tmul ξ ξ' η η' := by
    rw [line_left, entry_innerN, inner_smul_right, mul_assoc, ← inner_smul_right,
      ← inner_smul_left]
    rfl
  dense_span := dense_univ.mono fun η _ => Submodule.subset_span ⟨(coordinate i j, η), by
    show value (coordinate i j) • η = η
    rw [value_coordinate, one_smul]⟩
  left_tmul x ξ ξ' η h := by
    have h1 : value ξ' = Plane.entry i x * value ξ := DFunLike.congr_fun h (Plane.basisVector j)
    rw [h1]
    exact smul_smul (Plane.entry i x) (value ξ) η
  tmul_right z ξ η := smul_comm (Plane.entry k z) (value ξ) η

end FurtherNotions.MatrixUnit
