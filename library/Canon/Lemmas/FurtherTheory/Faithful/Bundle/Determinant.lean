/-
The determinant line of idempotent matrices over the representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Compound
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Idempotent
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.RankOne
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The determinant line over the representations

A power of the determinant of the images of the matrices of a
`FurtherTheory.Faithful.RelatorIdempotent` is the image of an idempotent matrix of rank one on an
exterior power.  These lines have a connection with the curvature of the prequantum line bundle.

## Main definitions

* `RelatorIdempotent.lineIdem`: the idempotent matrix of rank one.
* `RelatorIdempotent.lineForm`: the one-form of the connection.

## Main results

* `RelatorIdempotent.connectionForm_lineForm`: the connection form along a family of unit vectors.
* `RelatorIdempotent.curvature_lineForm`: the curvature.
-/

open FlatConnection QuantumRep.SUn Matrix SUnitEquation
open scoped ContDiff Topology Real Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

/-- The product with a row, as a continuous linear map. -/
def vecMulCLM {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    Matrix ι ι ℂ →L[ℝ] ι → ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => u ᵥ* X
      map_add' := fun X Y => vecMul_add X Y u
      map_smul' := fun r X => vecMul_smul u r X }

section Copies

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Copies of a matrix along the diagonal. -/
def copies (κ : Type*) [Fintype κ] [DecidableEq κ] (l : ℕ) : Matrix κ κ ℂ →⋆ₐ[ℂ]
    Matrix (Fin (Fintype.card (κ × Fin l))) (Fin (Fintype.card (κ × Fin l))) ℂ where
  toFun X := (X ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ)).submatrix (Fintype.equivFin _).symm
    (Fintype.equivFin _).symm
  map_one' := by rw [one_kronecker_one, submatrix_one_equiv]
  map_mul' X Y := by rw [submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]
  map_zero' := by rw [zero_kronecker]; rfl
  map_add' X Y := by rw [add_kronecker]; rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one,
      Algebra.algebraMap_eq_smul_one]
    exact congrArg (fun M : Matrix (Fin _) (Fin _) ℂ => c • M) (submatrix_one_equiv _)
  map_star' X := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_submatrix,
      conjTranspose_kronecker, conjTranspose_one]

theorem trace_copies (l : ℕ) (X : Matrix κ κ ℂ) :
    Matrix.trace (copies κ l X) = l * Matrix.trace X := by
  change Matrix.trace ((X ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ)).submatrix _ _) = _
  rw [Matrix.trace, ← (Fintype.equivFin (κ × Fin l)).sum_comp]
  simp [Matrix.trace, Fintype.sum_prod_type, mul_comm, Finset.mul_sum]

end Copies

variable {g n : ℕ} {d : ZMod n}

namespace RelatorIdempotent

variable (D : RelatorIdempotent g n d)

instance : Fintype D.κ := D.fintype

instance : DecidableEq D.κ := D.decidableEq

/-- The order of the exterior power that contains the line. -/
abbrev order : ℕ := ampleMultiple n d * D.rank

/-- The coordinates of the exterior power that contains the line. -/
abbrev LineIndex : Type := Sub (Fin (Fintype.card (D.κ × Fin (ampleMultiple n d)))) D.order

/-- The action of a matrix on the exterior power. -/
def extPower (X : Matrix D.κ D.κ ℂ) : Matrix D.LineIndex D.LineIndex ℂ :=
  compound D.order (copies D.κ (ampleMultiple n d) X)

theorem extPower_mul (X Y : Matrix D.κ D.κ ℂ) :
    D.extPower (X * Y) = D.extPower X * D.extPower Y := by
  rw [extPower, map_mul, compound_mul]
  rfl

theorem extPower_one : D.extPower 1 = 1 := by
  rw [extPower, map_one, compound_one]

theorem extPower_star (X : Matrix D.κ D.κ ℂ) : D.extPower (star X) = star (D.extPower X) := by
  rw [extPower, map_star, compound_star]
  rfl

theorem hasFDerivAt_extPower (X : Matrix D.κ D.κ ℂ) : HasFDerivAt D.extPower
    ((fderiv ℝ (compound D.order) (copies D.κ (ampleMultiple n d) X)).comp
      (LinearMap.toContinuousLinearMap
        ((copies D.κ (ampleMultiple n d)).toAlgHom.toLinearMap.restrictScalars ℝ))) X :=
  (contDiff_compound.differentiable (by simp) _).hasFDerivAt.comp X
    (LinearMap.toContinuousLinearMap
        ((copies D.κ (ampleMultiple n d)).toAlgHom.toLinearMap.restrictScalars ℝ)).hasFDerivAt

theorem contDiff_extPower : ContDiff ℝ ∞ D.extPower :=
  contDiff_compound.comp (LinearMap.toContinuousLinearMap
    ((copies D.κ (ampleMultiple n d)).toAlgHom.toLinearMap.restrictScalars ℝ)).contDiff

theorem fderiv_extPower (X Z : Matrix D.κ D.κ ℂ) : fderiv ℝ D.extPower X Z =
    fderiv ℝ (compound D.order) (copies D.κ (ampleMultiple n d) X)
      (copies D.κ (ampleMultiple n d) Z) := by
  rw [(D.hasFDerivAt_extPower X).fderiv]
  rfl

section Idempotent

variable {D} {Q : Matrix D.κ D.κ ℂ} (hQ : Q * Q = Q) (hr : Matrix.trace Q = D.rank)

include hQ in
theorem copies_mul_self : copies D.κ (ampleMultiple n d) Q * copies D.κ (ampleMultiple n d) Q =
    copies D.κ (ampleMultiple n d) Q := by
  rw [← map_mul, hQ]

include hr in
theorem trace_copies_eq : Matrix.trace (copies D.κ (ampleMultiple n d) Q) = D.order := by
  rw [trace_copies, hr, Nat.cast_mul]

include hQ hr

theorem exists_extPower_eq : ∃ v h, star v ⬝ᵥ v = 1 ∧ h ⬝ᵥ v = 1 ∧
    D.extPower Q = vecMulVec v h := by
  obtain ⟨u, w, h, hw⟩ := exists_compound_eq_vecMulVec (copies_mul_self hQ) (trace_copies_eq hr)
  obtain ⟨v, h', hv, hh, he⟩ := exists_unit_vecMulVec hw
  exact ⟨v, h', hv, hh, h.trans he⟩

theorem trace_extPower_mul_fderiv (Z : Matrix D.κ D.κ ℂ) :
    Matrix.trace (D.extPower Q * fderiv ℝ D.extPower 1 Z) =
      ampleMultiple n d * Matrix.trace (Q * Z) := by
  rw [fderiv_extPower, map_one, extPower,
    trace_compound_mul_fderiv (copies_mul_self hQ) (trace_copies_eq hr), ← map_mul, trace_copies]

theorem trace_extPower_commutator {X Y : Matrix D.κ D.κ ℂ} (hX : X * Q + Q * X = X)
    (hY : Y * Q + Q * Y = Y) :
    Matrix.trace (D.extPower Q * (fderiv ℝ D.extPower Q X * fderiv ℝ D.extPower Q Y -
      fderiv ℝ D.extPower Q Y * fderiv ℝ D.extPower Q X)) =
      ampleMultiple n d * Matrix.trace (Q * (X * Y - Y * X)) := by
  rw [fderiv_extPower, fderiv_extPower, extPower, trace_compound_commutator (copies_mul_self hQ)
    (trace_copies_eq hr) (by rw [← map_mul, ← map_mul, ← map_add, hX])
    (by rw [← map_mul, ← map_mul, ← map_add, hY]), ← map_mul, ← map_mul, ← map_sub, ← map_mul,
    trace_copies]

end Idempotent

/-! ### The line over a representation -/

/-- The idempotent of rank one whose range is the line. -/
def lineIdem (e : Fin g × Fin 2 → Fin n → Fin n → ℂ) : Matrix D.LineIndex D.LineIndex ℂ :=
  D.extPower (D.idem e)

theorem contDiffAt_idem' (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    ContDiffAt ℝ ∞ D.idem (entries ρ) :=
  contDiffAt_matrix_iff.2 (D.contDiffAt_idem ρ)

theorem contDiffAt_lineIdem (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    ContDiffAt ℝ ∞ D.lineIdem (entries ρ) :=
  D.contDiff_extPower.contDiffAt.comp (entries ρ) (D.contDiffAt_idem' ρ)

/-- The one-form of the connection in the lines. -/
def lineForm (e e' : Fin g × Fin 2 → Fin n → Fin n → ℂ) : ℝ :=
  ampleMultiple n d * D.form e e' -
    (Matrix.trace (rangeProj (D.lineIdem e) * fderiv ℝ D.lineIdem e e')).im

section Line

variable {D} {ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)}

theorem exists_lineIdem_eq (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    ∃ v h, star v ⬝ᵥ v = 1 ∧ h ⬝ᵥ v = 1 ∧ D.lineIdem (entries ρ) = vecMulVec v h :=
  exists_extPower_eq (D.mul_self ρ) (D.trace_idem ρ)

/-- The covector of a unit vector in the line. -/
theorem lineIdem_eq_vecMulVec {x : D.LineIndex → ℂ} (hx : star x ⬝ᵥ x = 1)
    (h : rangeProj (D.lineIdem (entries ρ)) *ᵥ x = x) :
    vecMulVec x (star x ᵥ* D.lineIdem (entries ρ)) = D.lineIdem (entries ρ) ∧
      (star x ᵥ* D.lineIdem (entries ρ)) ⬝ᵥ x = 1 := by
  obtain ⟨v, w, hv, hw, he⟩ := D.exists_lineIdem_eq ρ
  rw [he] at h ⊢
  exact eq_vecMulVec_of_mulVec_eq hv hw hx h

theorem rangeProj_lineIdem {x : D.LineIndex → ℂ} (hx : star x ⬝ᵥ x = 1)
    (h : rangeProj (D.lineIdem (entries ρ)) *ᵥ x = x) :
    rangeProj (D.lineIdem (entries ρ)) = vecMulVec x (star x) := by
  obtain ⟨h1, h2⟩ := lineIdem_eq_vecMulVec hx h
  rw [← h1, rangeProj_vecMulVec hx h2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The connection form is the product of the covector and the derivative of the vector. -/
theorem connectionForm_lineForm
    {F : E → centralHolonomyVariety g _ (specialUnitaryCentre n d)} {v : E → D.LineIndex → ℂ}
    {z : E}
    (hF : DifferentiableAt ℝ (fun y => entries (F y)) z) (hv : DifferentiableAt ℝ v z)
    (h : ∀ᶠ y in 𝓝 z, star (v y) ⬝ᵥ v y = 1 ∧
      rangeProj (D.lineIdem (entries (F y))) *ᵥ v y = v y) (a : E) :
    connectionForm D.lineForm (entries (F z)) (fderiv ℝ (fun y => entries (F y)) z a) (v z)
        (fderiv ℝ v z a) =
      ((star (v z) ᵥ* D.lineIdem (entries (F z))) ⬝ᵥ fderiv ℝ v z a).im +
        ampleMultiple n d * D.form (entries (F z)) (fderiv ℝ (fun y => entries (F y)) z a) := by
  have hz := h.self_of_nhds
  have hq : DifferentiableAt ℝ D.lineIdem (entries (F z)) :=
    (D.contDiffAt_lineIdem (F z)).differentiableAt (by simp)
  have hqF : HasFDerivAt (fun y => D.lineIdem (entries (F y))) _ z :=
    HasFDerivAt.comp (g := D.lineIdem) (f := fun y => entries (F y)) z hq.hasFDerivAt
      hF.hasFDerivAt
  have hS : HasFDerivAt (fun y => star (v z) ᵥ* D.lineIdem (entries (F y))) _ z :=
    (vecMulCLM (star (v z))).hasFDerivAt.comp z hqF
  have h1 : (fun y => (star (v z) ᵥ* D.lineIdem (entries (F y))) ⬝ᵥ v y) =ᶠ[𝓝 z]
      fun y => star (v z) ⬝ᵥ v y := by
    filter_upwards [h] with y hy
    obtain ⟨h2, h3⟩ := lineIdem_eq_vecMulVec hy.1 hy.2
    rw [← dotProduct_mulVec, ← h2, vecMulVec_mulVec, h3, MulOpposite.op_one, one_smul]
  have h2 := DFunLike.congr_fun (h1.fderiv_eq (𝕜 := ℝ)) a
  rw [fderiv_dotProduct hS.differentiableAt hv, fderiv_dotProduct (differentiableAt_const _) hv,
    hS.fderiv, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, zero_dotProduct, zero_add] at h2
  replace h2 : (star (v z) ᵥ* fderiv ℝ D.lineIdem (entries (F z))
      (fderiv ℝ (fun y => entries (F y)) z a)) ⬝ᵥ v z + _ = _ := h2
  rw [connectionForm, lineForm, rangeProj_lineIdem hz.1 hz.2, vecMulVec_mul, trace_vecMulVec,
    dotProduct_comm (v z), ← h2, Complex.add_im]
  ring

end Line

end RelatorIdempotent

section Calculus

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] {z : E}

theorem differentiableAt_dotProduct {f g : E → ι → ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : DifferentiableAt ℝ (fun y => f y ⬝ᵥ g y) z :=
  DifferentiableAt.fun_sum fun i _ =>
    (differentiableAt_pi.1 hf i).fun_mul (differentiableAt_pi.1 hg i)

variable [DecidableEq ι]

theorem hasFDerivAt_matrix_apply {X : E → Matrix ι ι ℂ} (hX : DifferentiableAt ℝ X z) (i j : ι) :
    HasFDerivAt (fun y => X y i j) (((ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.proj i).comp (matrixCLE ι).symm.toContinuousLinearMap)).comp
        (fderiv ℝ X z)) z :=
  ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp
    (matrixCLE ι).symm.toContinuousLinearMap)).hasFDerivAt.comp z hX.hasFDerivAt

theorem fderiv_matrix_apply {X : E → Matrix ι ι ℂ} (hX : DifferentiableAt ℝ X z) (a : E) (i j : ι) :
    fderiv ℝ X z a i j = fderiv ℝ (fun y => X y i j) z a := by
  rw [(hasFDerivAt_matrix_apply hX i j).fderiv]
  rfl

theorem differentiableAt_vecMul {u : E → ι → ℂ} {X : E → Matrix ι ι ℂ}
    (hu : DifferentiableAt ℝ u z) (hX : DifferentiableAt ℝ X z) :
    DifferentiableAt ℝ (fun y => u y ᵥ* X y) z :=
  differentiableAt_pi.2 fun j => differentiableAt_dotProduct hu
    (differentiableAt_pi.2 fun i => (hasFDerivAt_matrix_apply hX i j).differentiableAt)

theorem fderiv_vecMulVec {v h : E → ι → ℂ} (hv : DifferentiableAt ℝ v z)
    (hh : DifferentiableAt ℝ h z) (a : E) :
    fderiv ℝ (fun y => vecMulVec (v y) (h y)) z a =
      vecMulVec (fderiv ℝ v z a) (h z) + vecMulVec (v z) (fderiv ℝ h z a) := by
  have hvi := fun i => hasFDerivAt_pi'.1 hv.hasFDerivAt i
  have hhi := fun i => hasFDerivAt_pi'.1 hh.hasFDerivAt i
  have hd : DifferentiableAt ℝ (fun y => vecMulVec (v y) (h y)) z :=
    (matrixCLE ι).differentiableAt.comp z (f := fun y i j => v y i * h y j)
      (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
        ((hvi i).mul (hhi j)).differentiableAt)
  ext i j
  rw [fderiv_matrix_apply hd]
  refine (DFunLike.congr_fun ((hvi i).mul (hhi j)).fderiv a).trans ?_
  simp [vecMulVec_apply, mul_comm, add_comm]

end Calculus

namespace RelatorIdempotent

variable {D : RelatorIdempotent g n d}

/-- The curvature of the connection in the lines. -/
theorem curvature_lineForm (F : ℝ × ℝ → IrreducibleRep g n d) (v : ℝ × ℝ → D.LineIndex → ℂ)
    (c c' : (F 0).tangentCocycles)
    (h : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (fun q => entries (F q).1) q ∧ ContDiffAt ℝ ∞ v q ∧
      star (v q) ⬝ᵥ v q = 1 ∧ rangeProj (D.lineIdem (entries (F q).1)) *ᵥ v q = v q)
    (hc : ∀ x, c.1 (FreeGroup.of x) = Matrix.of (fderiv ℝ (fun q => entries (F q).1) 0 (1, 0) x) *
      star ((F 0).holonomy (FreeGroup.of x)))
    (hc' : ∀ x, c'.1 (FreeGroup.of x) = Matrix.of (fderiv ℝ (fun q => entries (F q).1) 0 (0, 1) x) *
      star ((F 0).holonomy (FreeGroup.of x))) :
    fderiv ℝ (fun q => connectionForm D.lineForm (entries (F q).1)
        (fderiv ℝ (fun q => entries (F q).1) q (0, 1)) (v q) (fderiv ℝ v q (0, 1))) 0 (1, 0) -
      fderiv ℝ (fun q => connectionForm D.lineForm (entries (F q).1)
        (fderiv ℝ (fun q => entries (F q).1) q (1, 0)) (v q) (fderiv ℝ v q (1, 0))) 0 (0, 1) =
      -(2 * π) * (2 * ampleMultiple n d * atiyahBottPairing c c') := by
  have h0 := h.self_of_nhds
  let w : ℝ × ℝ → D.LineIndex → ℂ := fun q => star (v q) ᵥ* D.lineIdem (entries (F q).1)
  have hG : ContDiffAt ℝ ∞ (fun q => entries (F q).1) 0 := h0.1
  have hq : DifferentiableAt ℝ (fun q => D.lineIdem (entries (F q).1)) 0 :=
    (ContDiffAt.comp (g := D.lineIdem) (f := fun q => entries (F q).1) (0 : ℝ × ℝ)
      (D.contDiffAt_lineIdem (F 0).1) hG).differentiableAt (by simp)
  have hv : DifferentiableAt ℝ v 0 := h0.2.1.differentiableAt (by simp)
  have hw : DifferentiableAt ℝ w 0 := differentiableAt_vecMul hv.star hq
  have hform : ∀ b, DifferentiableAt ℝ (fun q => D.form (entries (F q).1)
      (fderiv ℝ (fun q => entries (F q).1) q b)) 0 := fun b =>
    (ContDiffAt.comp (g := Function.uncurry D.form) (f := fun q => (entries (F q).1,
      fderiv ℝ (fun q => entries (F q).1) q b)) (0 : ℝ × ℝ) (D.contDiffAt_form (F 0).1 _)
      (hG.prodMk ((hG.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const))).differentiableAt
        (by simp)
  have hdv : ∀ b, DifferentiableAt ℝ (fun q => w q ⬝ᵥ fderiv ℝ v q b) 0 := fun b =>
    differentiableAt_dotProduct hw (((h0.2.1.fderiv_right (m := ∞) le_rfl).differentiableAt
      (by simp)).clm_apply (differentiableAt_const b))
  have key : ∀ a b, fderiv ℝ (fun q => connectionForm D.lineForm (entries (F q).1)
        (fderiv ℝ (fun q => entries (F q).1) q b) (v q) (fderiv ℝ v q b)) 0 a =
      (fderiv ℝ (fun q => w q ⬝ᵥ fderiv ℝ v q b) 0 a).im + ampleMultiple n d *
        fderiv ℝ (fun q => D.form (entries (F q).1)
          (fderiv ℝ (fun q => entries (F q).1) q b)) 0 a := fun a b => by
    have he : (fun q => connectionForm D.lineForm (entries (F q).1)
        (fderiv ℝ (fun q => entries (F q).1) q b) (v q) (fderiv ℝ v q b)) =ᶠ[𝓝 0] fun q =>
          (w q ⬝ᵥ fderiv ℝ v q b).im + ampleMultiple n d * D.form (entries (F q).1)
            (fderiv ℝ (fun q => entries (F q).1) q b) := by
      filter_upwards [h.eventually_nhds] with q hq
      have hq0 := hq.self_of_nhds
      exact connectionForm_lineForm (F := fun q => (F q).1) (hq0.1.differentiableAt (by simp))
        (hq0.2.1.differentiableAt (by simp)) (hq.mono fun y hy => hy.2.2) b
    rw [he.fderiv_eq]
    have h1 : HasFDerivAt (fun q => (w q ⬝ᵥ fderiv ℝ v q b).im) _ 0 :=
      Complex.imCLM.hasFDerivAt.comp (0 : ℝ × ℝ) (hdv b).hasFDerivAt
    exact DFunLike.congr_fun (h1.add ((hform b).hasFDerivAt.const_mul _)).fderiv a
  have hI : DifferentiableAt ℝ (fun q => D.idem (entries (F q).1)) 0 :=
    (ContDiffAt.comp (g := D.idem) (f := fun q => entries (F q).1) (0 : ℝ × ℝ)
      (D.contDiffAt_idem' (F 0).1) hG).differentiableAt (by simp)
  have hQQ : ∀ a, fderiv ℝ (fun q => D.idem (entries (F q).1)) 0 a * D.idem (entries (F 0).1) +
      D.idem (entries (F 0).1) * fderiv ℝ (fun q => D.idem (entries (F q).1)) 0 a =
        fderiv ℝ (fun q => D.idem (entries (F q).1)) 0 a := fun a => by
    have h1 := hI.hasFDerivAt.fun_mul' hI.hasFDerivAt
    rw [funext fun q => D.mul_self (F q).1] at h1
    have h2 := DFunLike.congr_fun (h1.unique hI.hasFDerivAt) a
    rw [add_comm]
    exact h2
  have hE : ∀ a, fderiv ℝ D.extPower (D.idem (entries (F 0).1))
      (fderiv ℝ (fun q => D.idem (entries (F q).1)) 0 a) =
        vecMulVec (fderiv ℝ v 0 a) (w 0) + vecMulVec (v 0) (fderiv ℝ w 0 a) := fun a => by
    have he : (fun q => vecMulVec (v q) (w q)) =ᶠ[𝓝 0] fun q => D.extPower
        (D.idem (entries (F q).1)) := by
      filter_upwards [h] with q hq
      exact (lineIdem_eq_vecMulVec hq.2.2.1 hq.2.2.2).1
    rw [← fderiv_vecMulVec hv hw, he.fderiv_eq]
    have h1 : HasFDerivAt (fun q => D.extPower (D.idem (entries (F q).1))) _ 0 :=
      HasFDerivAt.comp (g := D.extPower) (f := fun q => D.idem (entries (F q).1)) (0 : ℝ × ℝ)
        (D.hasFDerivAt_extPower _).differentiableAt.hasFDerivAt hI.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have hw1 : ∀ a, fderiv ℝ w 0 a ⬝ᵥ v 0 + w 0 ⬝ᵥ fderiv ℝ v 0 a = 0 := fun a => by
    have he : (fun q => w q ⬝ᵥ v q) =ᶠ[𝓝 0] fun _ => 1 := by
      filter_upwards [h] with q hq
      exact (lineIdem_eq_vecMulVec hq.2.2.1 hq.2.2.2).2
    rw [← fderiv_dotProduct hw hv, he.fderiv_eq]
    simp
  have hC := D.curvature F c c' (fderiv ℝ (fun q => D.idem (entries (F q).1)) 0 (1, 0))
    (fderiv ℝ (fun q => D.idem (entries (F q).1)) 0 (0, 1)) (h.mono fun _ hq => hq.1)
    (fun i j => fderiv_matrix_apply hI _ i j) (fun i j => fderiv_matrix_apply hI _ i j) hc hc'
  have hT := trace_extPower_commutator (D.mul_self (F 0).1) (D.trace_idem (F 0).1) (hQQ (1, 0))
    (hQQ (0, 1))
  have h1 := lineIdem_eq_vecMulVec h0.2.2.1 h0.2.2.2
  rw [hE, hE, show D.extPower (D.idem (entries (F 0).1)) = vecMulVec (v 0) (w 0) from h1.1.symm,
    trace_vecMulVec_mul_commutator h1.2 (hw1 _) (hw1 _),
    ← fderiv_dotProduct_fderiv hw h0.2.1] at hT
  replace hT := congrArg Complex.im hT
  rw [Complex.sub_im, ← Complex.ofReal_natCast, Complex.im_ofReal_mul] at hT
  rw [key, key]
  linear_combination hT + ampleMultiple n d * hC

end RelatorIdempotent

end FurtherTheory.Faithful
