import Canon.ClassicalLanglands.AdjointComodule
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearLie
import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.Twist
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Points of `SL₂` with values in an algebra acting on its tangent vectors

A point of `SL_n` with values in an algebra `A` acts on `A ⊗ Lie` by conjugation of matrices.  So
in the basis `e, h, f` of the tangent vectors of `SL₂` the point `diag(s, t)` multiplies by
`s², 1, t²`.

## Main definitions

* `LanglandsTheory.RunDetExamples.sl2Basis`: the basis `e, h, f`.
* `LanglandsTheory.RunDetExamples.entryValues`: the matrix of an element of `A ⊗ Lie`.

## Main results

* `LanglandsTheory.RunDetExamples.entryValues_coefficientTwist`
* `LanglandsTheory.RunDetExamples.coefficientTwist_diagonal`
-/

noncomputable section

open TensorProduct WithConv HopfAlgebra HopfAlgebra.SpecialLinearFunctions Matrix ClassicalLanglands

namespace LanglandsTheory.RunDetExamples

section Matrices

variable {k : Type} [Field k] {n : ℕ} {A : Type} [CommRing A] [Algebra k A]

/-- The matrix of a point is multiplicative. -/
theorem mapMatrix_mul (p q : WithConv (SpecialLinearFunctions k n →ₐ[k] A)) :
    (p * q).ofConv.mapMatrix (generic k n) =
      p.ofConv.mapMatrix (generic k n) * q.ofConv.mapMatrix (generic k n) := by
  ext i j
  have hc : Coalgebra.comul (R := k) (entry k n i j) =
      ∑ l, entry k n i l ⊗ₜ[k] entry k n l j := comulAlg_entry k n i j
  change (p * q).ofConv (entry k n i j) = _
  rw [AlgHom.convMul_apply, hc, Matrix.mul_apply, map_sum]
  simp [generic]

/-- The unit has the unit matrix. -/
theorem mapMatrix_one :
    (1 : WithConv (SpecialLinearFunctions k n →ₐ[k] A)).ofConv.mapMatrix (generic k n) = 1 := by
  ext i j
  change algebraMap k A (counitAlg k n (entry k n i j)) = _
  rw [counitAlg_entry]
  rcases eq_or_ne i j with rfl | h <;> simp [*]

/-- Points with inverse product have adjugate matrices. -/
theorem mapMatrix_eq_adjugate {p q : WithConv (SpecialLinearFunctions k n →ₐ[k] A)}
    (h : p * q = 1) :
    q.ofConv.mapMatrix (generic k n) = (p.ofConv.mapMatrix (generic k n)).adjugate := by
  have hd : (p.ofConv.mapMatrix (generic k n)).det = 1 := by
    rw [← AlgHom.map_det, det_generic, map_one]
  have h' : p.ofConv.mapMatrix (generic k n) * q.ofConv.mapMatrix (generic k n) = 1 := by
    rw [← mapMatrix_mul, h, mapMatrix_one]
  calc q.ofConv.mapMatrix (generic k n)
      = (p.ofConv.mapMatrix (generic k n)).adjugate * p.ofConv.mapMatrix (generic k n) *
          q.ofConv.mapMatrix (generic k n) := by rw [adjugate_mul, hd, one_smul, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h', Matrix.mul_one]

/-- Conjugation on the matrix entries. -/
theorem conjugatedForm_entry (ξ : PointDerivation k (SpecialLinearFunctions k n)) (i j : Fin n) :
    conjugatedForm ξ (entry k n i j) =
      (generic k n * (tangentMatrix ξ).map (algebraMap k (SpecialLinearFunctions k n)) *
        (generic k n).adjugate : Matrix (Fin n) (Fin n) (SpecialLinearFunctions k n)) i j := by
  let H := SpecialLinearFunctions k n
  let r : WithConv (H →ₐ[k] H ⊗[k] H) := toConv Algebra.TensorProduct.includeRight
  let l : WithConv (H →ₐ[k] H ⊗[k] H) := toConv Algebra.TensorProduct.includeLeft
  let R := Points.ofAlgHom k H (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
  have hR : R.val = r := Points.val_ofAlgHom _
  have hinv := mapMatrix_eq_adjugate (p := r) (q := R⁻¹.val) (by rw [← hR]; exact R.mul_inv)
  have hc : conjugationAlgHom k H = (r * l * R⁻¹.val).ofConv := by
    unfold conjugationAlgHom
    rw [Units.val_mul, Units.val_mul, Points.val_ofAlgHom, Points.val_ofAlgHom]
  rw [conjugatedForm_apply, hc]
  change (TensorProduct.lid k H) ((PointDerivation.toForm k H ξ).rTensor H
    ((r * l * R⁻¹.val).ofConv.mapMatrix (generic k n) i j)) = _
  rw [mapMatrix_mul, mapMatrix_mul, hinv, ← AlgHom.map_adjugate]
  simp [r, l, H, Matrix.mul_apply, generic, map_sum, Finset.sum_mul,
    Algebra.TensorProduct.tmul_mul_tmul, tangentMatrix_apply, Algebra.smul_def, mul_assoc,
    Matrix.map_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (A) in
/-- The matrix of values at the entries of an element of `A ⊗ Lie`. -/
def entryValues [Algebra.FiniteType k (SpecialLinearFunctions k n)] :
    A ⊗[k] adjointComodule k (SpecialLinearFunctions k n) →ₗ[A] Matrix (Fin n) (Fin n) A :=
  LinearMap.liftBaseChange A
    ((Algebra.linearMap k A).mapMatrix.comp (tangentMatrix (k := k) (n := n)))

@[simp]
theorem entryValues_tmul (a : A) (ξ : adjointComodule k (SpecialLinearFunctions k n)) :
    entryValues A (a ⊗ₜ ξ) = a • (tangentMatrix ξ).map (algebraMap k A) :=
  LinearMap.liftBaseChange_tmul _ _ _ _

/-- **A point acts by conjugation of matrices.** -/
theorem entryValues_coefficientTwist (φ : WithConv (SpecialLinearFunctions k n →ₐ[k] A))
    (z : A ⊗[k] adjointComodule k (SpecialLinearFunctions k n)) :
    entryValues A (coefficientTwist (adjointComodule k (SpecialLinearFunctions k n)) φ z) =
      φ.ofConv.mapMatrix (generic k n) * entryValues A z *
        (φ.ofConv.mapMatrix (generic k n)).adjugate := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, Matrix.mul_add, Matrix.add_mul]
  | tmul a ξ =>
    rw [coefficientTwist_tmul, map_smul, entryValues_tmul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext i j
    let P := PointDerivation k (SpecialLinearFunctions k n)
    have h : ∀ w : P ⊗[k] SpecialLinearFunctions k n,
        LinearMap.liftBaseChange A ((Algebra.linearMap k A).mapMatrix.comp
            (tangentMatrix (k := k) (n := n)))
          (TensorProduct.comm k P A (φ.ofConv.toLinearMap.lTensor P w)) i j =
          φ.ofConv (evalTensor k (SpecialLinearFunctions k n) _ w (entry k n i j)) := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp [P]
      | add x y hx hy => simp only [map_add, Matrix.add_apply, LinearMap.add_apply, hx, hy]
      | tmul η x => simp [P, tangentMatrix_apply, Algebra.smul_def, mul_comm]
    refine (h _).trans ((congrArg φ.ofConv ((DFunLike.congr_fun (evalTensor_adjointCoact ξ) _).trans
      (conjugatedForm_entry ξ i j))).trans ?_)
    rw [← AlgHom.map_adjugate]
    simp [Matrix.mul_apply, map_sum, Matrix.map_apply]

end Matrices

section Two

variable {k : Type} [Field k]

/-- The upper, diagonal and lower entries of a tangent vector of `SL₂`. -/
def sl2Coordinates : PointDerivation k (SpecialLinearFunctions k 2) →ₗ[k] Fin 3 → k :=
  LinearMap.pi ![Matrix.entryLinearMap k k 0 1 ∘ₗ tangentMatrix,
    Matrix.entryLinearMap k k 0 0 ∘ₗ tangentMatrix, Matrix.entryLinearMap k k 1 0 ∘ₗ tangentMatrix]

/-- Tangent vectors of `SL₂` are given by the three entries. -/
theorem bijective_sl2Coordinates : Function.Bijective (sl2Coordinates (k := k)) := by
  constructor
  · intro ξ η h
    refine tangentMatrix_injective ?_
    have h0 : tangentMatrix ξ 0 1 = tangentMatrix η 0 1 := congrFun h 0
    have h1 : tangentMatrix ξ 0 0 = tangentMatrix η 0 0 := congrFun h 1
    have h2 : tangentMatrix ξ 1 0 = tangentMatrix η 1 0 := congrFun h 2
    have hξ := trace_tangentMatrix ξ
    have hη := trace_tangentMatrix η
    rw [Matrix.trace_fin_two] at hξ hη
    refine Matrix.ext ?_
    simp only [Fin.forall_fin_two]
    exact ⟨⟨h1, h0⟩, h2, by linear_combination hξ - hη - h1⟩
  · intro v
    obtain ⟨ξ, hξ⟩ := exists_tangent (k := k) (M := !![v 1, v 0; v 2, -v 1])
      (by simp [Matrix.trace_fin_two])
    exact ⟨ξ, funext fun i => by fin_cases i <;> simp [sl2Coordinates, hξ]⟩

variable (k) in
/-- The basis `e, h, f` of the tangent vectors of `SL₂`. -/
def sl2Basis : Module.Basis (Fin 3) k (adjointComodule k (SpecialLinearFunctions k 2)) :=
  .ofEquivFun (LinearEquiv.ofBijective sl2Coordinates bijective_sl2Coordinates)

/-- The matrices of `e, h, f`. -/
theorem tangentMatrix_sl2Basis (i : Fin 3) :
    tangentMatrix (sl2Basis k i) = ![!![0, 1; 0, 0], !![1, 0; 0, -1], !![0, 0; 1, 0]] i := by
  have h : sl2Coordinates (sl2Basis k i) = Pi.single i 1 :=
    (congrArg sl2Coordinates (congrFun (Module.Basis.coe_ofEquivFun
      (LinearEquiv.ofBijective sl2Coordinates bijective_sl2Coordinates)) i)).trans
      ((LinearEquiv.ofBijective _ bijective_sl2Coordinates).apply_symm_apply _)
  have ht := trace_tangentMatrix (k := k) (sl2Basis k i)
  rw [Matrix.trace_fin_two] at ht
  have h0 : tangentMatrix (sl2Basis k i) 0 1 = _ := congrFun h 0
  have h1 : tangentMatrix (sl2Basis k i) 0 0 = _ := congrFun h 1
  have h2 : tangentMatrix (sl2Basis k i) 1 0 = _ := congrFun h 2
  have h3 : tangentMatrix (sl2Basis k i) 1 1 = _ := eq_neg_of_add_eq_zero_right ht
  rw [h1] at h3
  refine Matrix.ext ?_
  simp only [Fin.forall_fin_two]
  revert h0 h1 h2 h3
  fin_cases i <;> intro h0 h1 h2 h3 <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp_all

variable {A : Type} [CommRing A] [Algebra k A]

/-- An element of `A ⊗ Lie` is determined by its matrix. -/
theorem entryValues_injective : Function.Injective (entryValues (k := k) (n := 2) A) := by
  intro x y h
  let B := Algebra.TensorProduct.basis A (sl2Basis k)
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  have key : ∀ z, entryValues A z = ∑ l, B.repr z l •
      (![!![0, 1; 0, 0], !![1, 0; 0, -1], !![0, 0; 1, 0]] l : Matrix (Fin 2) (Fin 2) k).map
        (algebraMap k A) := fun z => by
    conv_lhs => rw [← B.sum_repr z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, Algebra.TensorProduct.basis_apply, entryValues_tmul, one_smul,
      tangentMatrix_sl2Basis]
  rw [key, key] at h
  have h0 := congrFun (congrFun h 0) 1
  have h1 := congrFun (congrFun h 0) 0
  have h2 := congrFun (congrFun h 1) 0
  fin_cases i
  · simpa [Fin.sum_univ_three] using h0
  · simpa [Fin.sum_univ_three] using h1
  · simpa [Fin.sum_univ_three] using h2

/-- **The point `diag(s, t)` scales `e, h, f` by `s², 1, t²`.** -/
theorem coefficientTwist_diagonal {s t : A} (φ : WithConv (SpecialLinearFunctions k 2 →ₐ[k] A))
    (hφ : φ.ofConv.mapMatrix (generic k 2) = !![s, 0; 0, t]) (hst : s * t = 1) (i : Fin 3) :
    coefficientTwist (adjointComodule k (SpecialLinearFunctions k 2)) φ
        ((1 : A) ⊗ₜ[k] sl2Basis k i) =
      ![s ^ 2, 1, t ^ 2] i • ((1 : A) ⊗ₜ[k] sl2Basis k i) := by
  refine entryValues_injective ?_
  rw [entryValues_coefficientTwist, map_smul, entryValues_tmul, one_smul, tangentMatrix_sl2Basis,
    hφ, Matrix.adjugate_fin_two_of]
  refine Matrix.ext ?_
  simp only [Fin.forall_fin_two]
  fin_cases i <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply, sq, hst,
      mul_comm t s]

end Two

end LanglandsTheory.RunDetExamples
