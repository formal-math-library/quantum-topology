/-
Framed local systems of the punctured plane with explicit dual matrices.
-/
import Canon.Lemmas.FockGoncharov.PunctureMonodromy
import Canon.Lemmas.FockGoncharov.DualFlag

/-!
# Systems with monodromy on the punctured plane, and their duals written out

Each system is given by matrices, with no use of the contragredient: the unipotent system with
upper and the one with lower triangular monodromy, and in rank three the diagonal systems with
the monodromy `diag (1, 2, 3)` and `diag (1, 1/2, 1/3)`.

## Main definitions

* `FurtherTheory.DualPuncture.lowerSystem s`: lower triangular monodromy with the slope `s`.
* `FurtherTheory.DualPuncture.diagonalSystem s σ`: diagonal monodromy with the exponent `s`.
-/

open scoped MatrixGroups
open Filter Topology Matrix HigherTeichmuller FockGoncharov

noncomputable section

namespace FurtherTheory.DualPuncture

open UnipotentPuncture (origin windingSystem)

/-- The lower unipotent matrices `(1 0; s c, 1)`. -/
def lowerShift (s : ℂ) : Multiplicative ℂ →* PGL(2, ℂ) :=
  ProjGenLinGroup.mk.comp
    { toFun := fun c => GeneralLinearGroup.mkOfDetNeZero !![1, 0; s * c.toAdd, 1]
        (by simp [det_fin_two])
      map_one' := Units.ext (by simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.one_fin_two])
      map_mul' := fun a b => Units.ext (by
        simp [GeneralLinearGroup.mkOfDetNeZero, mul_add]) }

/-- The lower unipotent matrices fix the second coordinate line. -/
theorem lowerShift_smul (s : ℂ) (c : Multiplicative ℂ) :
    lowerShift s c • ((permGL Fin.revPerm : GL (Fin 2) ℂ) : Flag ℂ 2) =
      (permGL Fin.revPerm : GL (Fin 2) ℂ) := by
  refine (projGenLinGroup_smul_flag_eq_iff _ _).2 fun i j hij => ?_
  change j < i at hij
  obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by revert i j; decide
  simp [permGL, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Matrix.one_apply]

/-- Lower triangular monodromy with the second coordinate line as framing. -/
def lowerSystem (s : ℂ) : FramedLocalSystem ℂ 2 origin where
  localSystem := windingSystem (lowerShift s)
  flag _ _ := ((permGL Fin.revPerm : GL (Fin 2) ℂ) : Flag ℂ 2)
  flag_flat _ := ⟨Set.univ, univ_mem, fun _ _ _ _ => (lowerShift_smul s _).symm⟩

/-- The entries `exp (s k c)` for `k` running over `0`, `log 2 / 2πi` and `log 3 / 2πi`. -/
def exponential (s : ℂ) (c : Multiplicative ℂ) (i : Fin 3) : ℂ :=
  Complex.exp (s * c.toAdd / (2 * Real.pi * Complex.I) *
    ![0, (Real.log 2 : ℂ), (Real.log 3 : ℂ)] i)

/-- The diagonal matrices with these entries. -/
def exponentialGL (s : ℂ) : Multiplicative ℂ →* GL (Fin 3) ℂ where
  toFun c := GeneralLinearGroup.mkOfDetNeZero (diagonal (exponential s c))
    (by simp [exponential, Fin.prod_univ_three, Complex.exp_ne_zero])
  map_one' := Units.ext (by
    simp [show exponential s 1 = fun _ => (1 : ℂ) from funext fun i => by simp [exponential],
      GeneralLinearGroup.mkOfDetNeZero])
  map_mul' a b := Units.ext (by
    simp [exponential, GeneralLinearGroup.mkOfDetNeZero, ← Complex.exp_add, mul_add, add_div,
      add_mul])

/-- The transport of the diagonal system. -/
def diagonalShift (s : ℂ) : Multiplicative ℂ →* PGL(3, ℂ) :=
  ProjGenLinGroup.mk.comp (exponentialGL s)

/-- Diagonal matrices fix the coordinate flags. -/
theorem diagonalShift_smul (s : ℂ) (σ : Equiv.Perm (Fin 3)) (c : Multiplicative ℂ) :
    diagonalShift s c • ((permGL σ : GL (Fin 3) ℂ) : Flag ℂ 3) = (permGL σ : GL (Fin 3) ℂ) := by
  refine (projGenLinGroup_smul_flag_eq_iff _ _).2 fun i j hij => ?_
  rw [mul_permGL]
  show ((1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix σ id *
    diagonal (exponential s c)) i (σ j) = 0
  simp [Matrix.mul_apply, Matrix.one_apply, (ne_of_lt (show j < i from hij)).symm]

/-- Diagonal monodromy, framed by the coordinate lines in the order `σ`. -/
def diagonalSystem (s : ℂ) (σ : Equiv.Perm (Fin 3)) : FramedLocalSystem ℂ 3 origin where
  localSystem := windingSystem (diagonalShift s)
  flag _ _ := ((permGL σ : GL (Fin 3) ℂ) : Flag ℂ 3)
  flag_flat _ := ⟨Set.univ, univ_mem, fun _ _ _ _ => (diagonalShift_smul s σ _).symm⟩

/-- One turn of the system with exponent `1` has the monodromy `diag (1, 2, 3)`. -/
theorem exponential_turn :
    exponential 1 (.ofAdd (2 * Real.pi * Complex.I)) = ![1, 2, 3] := by
  funext i
  have h : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  fin_cases i <;>
    simp [exponential, Complex.exp_log]

/-- The exponents `s` and `-s` give inverse matrices. -/
theorem exponential_neg (s : ℂ) (c : Multiplicative ℂ) (i : Fin 3) :
    exponential (-s) c i * exponential s c i = 1 := by
  simp [exponential, ← Complex.exp_add, neg_div]

/-- No change of basis carries `diag (1, 2, 3)` to its inverse transpose up to a scalar: such a
scalar would be one of `1`, `2`, `3`, and the determinants give it the cube `36`. -/
theorem diagonal_not_conj_inverse :
    ¬ ∃ η : PGL(3, ℂ), η * diagonalShift 1 (.ofAdd (2 * Real.pi * Complex.I)) * η⁻¹ =
      diagonalShift (-1) (.ofAdd (2 * Real.pi * Complex.I)) := by
  rintro ⟨η, h⟩
  induction η using ProjGenLinGroup.induction_on with
  | mk g =>
    set c : Multiplicative ℂ := .ofAdd (2 * Real.pi * Complex.I)
    rw [mul_inv_eq_iff_eq_mul] at h
    simp only [diagonalShift, MonoidHom.comp_apply, ← map_mul] at h
    have hc : (g * exponentialGL 1 c)⁻¹ * (exponentialGL (-1) c * g) ∈
        Subgroup.center (GL (Fin 3) ℂ) := QuotientGroup.eq.1 h
    rw [GeneralLinearGroup.center_eq_range_scalar] at hc
    obtain ⟨u, hu⟩ := hc
    have e : g * exponentialGL 1 c * GeneralLinearGroup.scalar (Fin 3) u =
        exponentialGL (-1) c * g := by
      rw [hu, mul_inv_cancel_left]
    have em := congrArg (fun z : GL (Fin 3) ℂ => (z : Matrix (Fin 3) (Fin 3) ℂ)) e
    simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, exponentialGL, MonoidHom.coe_mk,
      OneHom.coe_mk, GeneralLinearGroup.val_mkOfDetNeZero] at em
    set a : Fin 3 → ℂ := exponential 1 c with ha
    have hinv : ∀ i, exponential (-1) c i * a i = 1 := exponential_neg 1 c
    have hva : a = ![1, 2, 3] := exponential_turn
    have hd := congrArg Matrix.det em
    rw [det_mul, det_mul, det_mul, scalar_apply, det_diagonal, det_diagonal, det_diagonal,
      Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three] at hd
    have hg : (g : Matrix (Fin 3) (Fin 3) ℂ).det ≠ 0 := g.det_ne_zero
    have hcube : (u : ℂ) * u * u * 36 = 1 := by
      have h0 := hinv 0
      have h1 := hinv 1
      have h2 := hinv 2
      simp [hva] at h0 h1 h2
      have b1 : exponential (-1) c 1 = 1 / 2 := by
        field_simp
        linear_combination h1
      have b2 : exponential (-1) c 2 = 1 / 3 := by
        field_simp
        linear_combination h2
      have a0 : a 0 = 1 := congrFun hva 0
      have a1 : a 1 = 2 := congrFun hva 1
      have a2 : a 2 = 3 := congrFun hva 2
      rw [h0, b1, b2, a0, a1, a2] at hd
      field_simp at hd
      linear_combination hd
    obtain ⟨i, hi⟩ : ∃ i, (g : Matrix (Fin 3) (Fin 3) ℂ) i 0 ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hg (det_eq_zero_of_column_eq_zero 0 hn)
    have he := congrFun (congrFun em i) 0
    simp [scalar_apply, Matrix.mul_apply, diagonal_apply] at he
    have h1 : (u : ℂ) * a i = 1 := by
      refine mul_left_cancel₀ hi ?_
      have hb := hinv i
      have h00 : a 0 = 1 := congrFun hva 0
      rw [h00, mul_one] at he
      linear_combination (a i) * he + (g : Matrix (Fin 3) (Fin 3) ℂ) i 0 * hb
    rw [hva] at h1
    fin_cases i <;> simp at h1
    · rw [h1] at hcube; norm_num at hcube
    · rw [show (u : ℂ) = 1 / 2 by linear_combination h1 / 2] at hcube; norm_num at hcube
    · rw [show (u : ℂ) = 1 / 3 by linear_combination h1 / 3] at hcube; norm_num at hcube

end FurtherTheory.DualPuncture
