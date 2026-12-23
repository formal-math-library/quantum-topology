/-
The matrices of sl2 foams between webs given by heights.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.FoamEntries
import Canon.Lemmas.FoamCategories.Sl2.Webs.MoveValues
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingDual
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamComposite

/-!
# Foams as operators

A foam in space between two webs acts on functions of pairs of heights by a matrix.  Composites have
the products of the matrices.  A combination of composites of membranes and dots has the values of
a foam, however closed off, exactly if its operator is given by the matrix of the foam.

* `FoamCat.Sl2.familyMatrix`, `FoamCat.Sl2.familyMatrix_stack`: the matrix of a foam.
* `FoamCat.Sl2.HasMatrix`: combinations of elementary foams with a given matrix.
* `FoamCat.Sl2.HasMatrix.value_eq`, `FoamCat.Sl2.hasMatrix_of_value_eq`: **their values.**
-/

open GlFoam GlFoam.Brick FoamBetween
open MvPolynomial (X)
open scoped Matrix Polynomial

noncomputable section

namespace FoamCat.Sl2

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {H₀ H H' : ℤ × ℤ →₀ ℤ}
  {g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2}

/-- The vector of a foam into a web on its pairs of heights. -/
def familyVector (φ : MvPolynomial (Fin 2) ℤ →+* K)
    (g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2) (A : FoamBetween PlaneWeb.empty (web H))
    (b : HeightFamily H 2) : K :=
  specialValue φ (colourVector 2 A (familyColouring H b.1)) * specialValue φ (g H b)

/-- The matrix of a foam between two webs on their pairs of heights.  The factors of the pairs are
those of the matrices of membranes. -/
def familyMatrix (φ : MvPolynomial (Fin 2) ℤ →+* K)
    (g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2) (V : FoamBetween (web H₀) (web H)) :
    Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K := fun b₀ b =>
  foamEntry φ V b₀ b * specialValue φ (g H b) / specialValue φ (g H₀ b₀)

section Gauge

variable (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
include hφ hg

/-- The functional of a foam into a web. -/
theorem vectorSum_eq_dotProduct (A : FoamBetween PlaneWeb.empty (web H))
    (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) :
    vectorSum φ g A v = familyVector φ g A ⬝ᵥ fun b => v b.1 := by
  rw [vectorSum_apply]
  exact Finset.sum_congr rfl fun b _ => congrArg (· * _) (specialValue_mul
    (colourVector_mem_specialisable (injective_of_ne hφ) A _)
      (hg.isSpecialUnit (injective_of_ne hφ) b).1)

/-- **A foam on top** of another one acts by its matrix. -/
theorem familyVector_stack (A : FoamBetween PlaneWeb.empty (web H₀))
    (V : FoamBetween (web H₀) (web H)) :
    familyVector φ g (A.stack V) = familyVector φ g A ᵥ* familyMatrix φ g V := by
  funext b
  simp only [familyVector, specialValue_colourVector_stack hφ, Finset.sum_mul, Matrix.vecMul,
    dotProduct, familyMatrix]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  have := (hg.isSpecialUnit (injective_of_ne hφ) b₀).2
  field_simp

/-- Functions on the pairs of heights of a web are determined by their products with the vectors of
homogeneous foams. -/
theorem eq_of_dotProduct_eq {u v : HeightFamily H 2 → K}
    (h : ∀ A : FoamBetween PlaneWeb.empty (web H), A.toDecoratedFoam.IsHomogeneous →
      familyVector φ g A ⬝ᵥ u = familyVector φ g A ⬝ᵥ v) : u = v := by
  classical
  let L : (HeightFamily H 2 → K) → (HeightFamily H 2 → K) →ₗ[K] K := fun u =>
    ∑ b : HeightFamily H 2, (specialValue φ (g H b) * u b) • LinearMap.proj b
  have hL : ∀ u x, L u x = (fun b => x b * specialValue φ (g H b)) ⬝ᵥ u := fun u x => by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  have e : L u = L v := LinearMap.ext_on_range (span_family_eq_top
    ((hasIntegralSplitting_web 2 H).span_homogeneous_eq_top (injective_of_ne hφ)).1
      (w := fun _ => 1) (fun _ => one_ne_zero) fun _ _ _ => (mul_one _).symm) fun A =>
    (hL u _).trans ((h A.1 A.2).trans (hL v _).symm)
  funext b
  have := DFunLike.congr_fun e (Pi.single b 1)
  simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at this
  exact mul_left_cancel₀ (hg.isSpecialUnit (injective_of_ne hφ) b).2 this

/-- Matrices are determined by their products with the vectors of foams. -/
theorem eq_of_vecMul_eq {ι : Type*} {M M' : Matrix (HeightFamily H 2) ι K}
    (h : ∀ A : FoamBetween PlaneWeb.empty (web H),
      familyVector φ g A ᵥ* M = familyVector φ g A ᵥ* M') : M = M' := by
  ext b i
  exact congrFun (eq_of_dotProduct_eq hφ hg (u := fun b => M b i) (v := fun b => M' b i)
    fun A _ => congrFun (h A) i) b

end Gauge

/-- The colour matrix of a composite. -/
theorem colourMatrix_stack (V : FoamBetween (web H₀) (web H)) (V' : FoamBetween (web H) (web H')) :
    colourMatrix 2 (V.stack V') = colourMatrix 2 V * colourMatrix 2 V' := by
  have dual : ∀ H, IsDualWeb 2 (web H) := fun H => (hasIntegralSplitting_web 2 H).isDualWeb
  rw [← SlabFoam.colourMatrix_toSlab _ (dual H₀).isFillable (dual H').isFillable,
    SlabFoam.toSlab_stack, SlabFoam.colourMatrix_stack _ _ (dual H).isFillable,
    SlabFoam.colourMatrix_toSlab _ (dual H₀).isFillable (dual H).isFillable,
    SlabFoam.colourMatrix_toSlab _ (dual H).isFillable (dual H').isFillable]

/-- Foams with the same colour vector have the same vector. -/
theorem familyVector_congr {A A' : FoamBetween PlaneWeb.empty (web H)}
    (h : colourVector 2 A = colourVector 2 A') : familyVector φ g A = familyVector φ g A' := by
  funext b
  rw [familyVector, familyVector, h]

/-- **Composites of foams** have the products of the matrices. -/
theorem familyMatrix_stack (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    (V : FoamBetween (web H₀) (web H)) (V' : FoamBetween (web H) (web H')) :
    familyMatrix φ g (V.stack V') = familyMatrix φ g V * familyMatrix φ g V' := by
  refine eq_of_vecMul_eq hφ hg fun A => ?_
  rw [← familyVector_stack hφ hg, ← Matrix.vecMul_vecMul, ← familyVector_stack hφ hg,
    ← familyVector_stack hφ hg]
  refine familyVector_congr ?_
  rw [colourVector_stack, colourVector_stack, colourVector_stack, colourMatrix_stack,
    Matrix.vecMul_vecMul]

/-! ### Combinations of elementary foams -/

/-- The operator of the combination `F` of composites of elementary foams is given by the matrix `M`
on functions of the pairs of heights of two webs. -/
def HasMatrix (φ : MvPolynomial (Fin 2) ℤ →+* K) (F : FreeAlgebra (SymPoly 2 ℤ) Move)
    (M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K) : Prop :=
  ∀ (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) (b₀ : HeightFamily H₀ 2),
    moveHom φ F v b₀.1 = ∑ b, M b₀ b * v b.1

variable {F F' : FreeAlgebra (SymPoly 2 ℤ) Move} {R : Set (ℤ × ℤ)} {d : ℤ}
  {M N : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
  {M' : Matrix (HeightFamily H 2) (HeightFamily H' 2) K}

/-- The matrix is determined. -/
theorem HasMatrix.unique (h : HasMatrix φ F M) (h' : HasMatrix φ F N) : M = N := by
  classical
  ext b₀ b
  have e := (h (Pi.single b.1 1) b₀).symm.trans (h' (Pi.single b.1 1) b₀)
  simpa [Pi.single_apply, Subtype.val_inj] using e

/-- Products. -/
theorem HasMatrix.mul (h : HasMatrix φ F M) (h' : HasMatrix φ F' M') :
    HasMatrix φ (F * F') (M * M') := fun v b => by
  rw [map_mul, Module.End.mul_apply, h]
  simp only [h' v, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- Sums. -/
theorem HasMatrix.add (h : HasMatrix φ F M) (h' : HasMatrix φ F' N) :
    HasMatrix φ (F + F') (M + N) := fun v b => by
  rw [map_add, LinearMap.add_apply, Pi.add_apply, h, h', ← Finset.sum_add_distrib]
  simp only [Matrix.add_apply, add_mul]

/-- The sum of no foams. -/
theorem HasMatrix.zero : HasMatrix φ 0 (0 : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K) :=
  fun v b => by simp

/-- Multiples by values of closed foams. -/
theorem HasMatrix.smul (h : HasMatrix φ F M) (s : SymPoly 2 ℤ) :
    HasMatrix φ (s • F) (φ s.1 • M) := fun v b => by
  rw [moveHom_smul, LinearMap.smul_apply, Pi.smul_apply, h, Finset.smul_sum]
  simp only [Matrix.smul_apply, smul_mul_assoc]

/-- Integral multiples. -/
theorem HasMatrix.zsmul (h : HasMatrix φ F M) (a : ℤ) : HasMatrix φ (a • F) (a • M) := fun v b => by
  rw [map_zsmul, LinearMap.smul_apply, Pi.smul_apply, h, Finset.smul_sum]
  simp only [Matrix.smul_apply, smul_mul_assoc]

/-- The operator of a composite is given by the matrix of its foam. -/
theorem IsComposite.hasMatrix (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g) {l : List Move}
    {T : Continuation H₀ H} (h : IsComposite R l T d) {D : FoamBetween (web H₀) (web H)}
    (hD : ∀ A : FoamBetween PlaneWeb.empty (web H₀),
      colourVector 2 (T _ A) = colourVector 2 (A.stack D)) :
    HasMatrix φ (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod (familyMatrix φ g D) := fun v b₀ => by
  refine congrFun (eq_of_dotProduct_eq hφ hg (u := fun b₀ : HeightFamily H₀ 2 => moveHom φ _ v b₀.1)
    (v := familyMatrix φ g D *ᵥ fun b => v b.1) fun A _ => ?_) b₀
  rw [← vectorSum_eq_dotProduct hφ hg, ← h.vectorSum_eq hφ hg, vectorSum_eq_dotProduct hφ hg,
    familyVector_congr (hD A), familyVector_stack hφ hg, Matrix.dotProduct_mulVec]

/-! ### Values -/

/-- Values of combinations of composites of different degrees. -/
theorem map_iSup_compositeValue {θ : ℤ[X] →+* K}
    (hφθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    {f} (h : (F, f) ∈ ⨆ d, compositeValues R H₀ H d) (A : FoamBetween PlaneWeb.empty (web H₀))
    (B : FoamBetween (web H) PlaneWeb.empty) :
    θ (f A B) = vectorSum φ g A (moveHom φ F (covectorFun φ g B)) := by
  refine Submodule.iSup_induction (p := fun d => compositeValues R H₀ H d) (motive := fun x =>
    θ (x.2 A B) = vectorSum φ g A (moveHom φ x.1 (covectorFun φ g B))) h
    (fun d x hx => map_compositeValue hφθ hφ hg hx A B) (by simp) fun x y hx hy => ?_
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, LinearMap.add_apply, hx, hy]

/-- The value of a closure of a foam. -/
theorem map_value_eq (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    (A : FoamBetween PlaneWeb.empty (web H₀)) (V : FoamBetween (web H₀) (web H))
    (B : FoamBetween (web H) PlaneWeb.empty) :
    φ (((A.stack V).stack B).toDecoratedFoam.polynomialValue 2 ℤ).1 =
      familyVector φ g A ⬝ᵥ familyMatrix φ g V *ᵥ fun b => covectorFun φ g B b.1 := by
  rw [← vectorSum_covectorFun hφ hg, vectorSum_eq_dotProduct hφ hg, familyVector_stack hφ hg,
    Matrix.dotProduct_mulVec]

/-- **The values of a foam** are those of a combination of elementary foams whose operator is given
by its matrix. -/
theorem HasMatrix.value_eq {θ : ℤ[X] →+* K} (hθ : Function.Injective θ)
    (hφθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    {V : FoamBetween (web H₀) (web H)} (h : HasMatrix φ F (familyMatrix φ g V)) {f}
    (hF : (F, f) ∈ ⨆ d, compositeValues R H₀ H d) : f = fun A B =>
      oppositeValue (((A.stack V).stack B).toDecoratedFoam.polynomialValue 2 ℤ) := by
  funext A B
  refine hθ ?_
  rw [map_iSup_compositeValue hφθ hφ hg hF, ← hφθ, map_value_eq hφ hg,
    vectorSum_eq_dotProduct hφ hg]
  exact congrArg (familyVector φ g A ⬝ᵥ ·) (funext fun b₀ => h _ b₀)

/-- The functions of homogeneous foams out of a web span all functions on its pairs of heights. -/
theorem span_covectorFun_eq_top (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g) (H : ℤ × ℤ →₀ ℤ) :
    Submodule.span K (Set.range fun
      (B : {B : FoamBetween (web H) PlaneWeb.empty // B.toDecoratedFoam.IsHomogeneous})
      (b : HeightFamily H 2) => covectorFun φ g B.1 b.1) = ⊤ := by
  have hφ' := injective_of_ne hφ
  have hu := fun b : HeightFamily H 2 => (hg.isSpecialUnit hφ' b).inv
  refine span_family_eq_top ((hasIntegralSplitting_web 2 H).span_homogeneous_eq_top hφ').2
    (w := fun b => specialValue φ (g H b)⁻¹) (fun b => (hu b).2) fun B b _ => ?_
  rw [covectorFun, dif_pos b.2, div_eq_mul_inv]
  exact specialValue_mul (colourCovector_mem_specialisable hφ' B.1 _) (hu b).1

/-- Functions that are equal on the pairs of heights of the upper web have images that are equal on
those of the lower one. -/
theorem moveHom_congr_iSup {f} (h : (F, f) ∈ ⨆ d, compositeValues R H₀ H d)
    {v w : (Fin 2 → ℤ × ℤ →₀ ℤ) → K} (hv : ∀ a : HeightFamily H 2, v a.1 = w a.1)
    (b : HeightFamily H₀ 2) : moveHom φ F v b.1 = moveHom φ F w b.1 := by
  refine Submodule.iSup_induction (p := fun d => compositeValues R H₀ H d) (motive := fun x =>
    moveHom φ x.1 v b.1 = moveHom φ x.1 w b.1) h (fun d x hx => moveHom_congr hx hv b) (by simp)
      fun x y hx hy => ?_
  simp only [Prod.fst_add, map_add, LinearMap.add_apply, Pi.add_apply, hx, hy]

/-- A combination acts by a matrix that gives its values on homogeneous closures. -/
theorem hasMatrix_of_forall {θ : ℤ[X] →+* K}
    (hφθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    {f} (h : (F, f) ∈ ⨆ d, compositeValues R H₀ H d) (hM : ∀ A B, A.toDecoratedFoam.IsHomogeneous →
      B.toDecoratedFoam.IsHomogeneous → θ (f A B) =
        familyVector φ g A ⬝ᵥ M *ᵥ fun b => covectorFun φ g B b.1) : HasMatrix φ F M := by
  intro v b₀
  have hinj : Function.Injective (Subtype.val : HeightFamily H 2 → _) := Subtype.val_injective
  let E := Function.ExtendByZero.linearMap K (Subtype.val : HeightFamily H 2 → _)
  have hE : ∀ (u : HeightFamily H 2 → K) b, E u b.1 = u b := fun u b => hinj.extend_apply u 0 b
  have key : (LinearMap.proj b₀.1 ∘ₗ moveHom φ F) ∘ₗ E = ∑ b, M b₀ b • LinearMap.proj b :=
    LinearMap.ext_on_range (span_covectorFun_eq_top hφ hg H) fun B => by
      have e := congrFun (eq_of_dotProduct_eq hφ hg (u := fun b₀ : HeightFamily H₀ 2 =>
        moveHom φ F (covectorFun φ g B.1) b₀.1) (v := M *ᵥ fun b => covectorFun φ g B.1 b.1)
          fun A hA => by
            rw [← vectorSum_eq_dotProduct hφ hg, ← map_iSup_compositeValue hφθ hφ hg h,
              hM A B.1 hA B.2]) b₀
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      rw [moveHom_congr_iSup h (hE _)]
      exact e
  have := DFunLike.congr_fun key fun b => v b.1
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul] at this
  rwa [moveHom_congr_iSup h (hE _)] at this

/-- **A combination with the values of a foam** on homogeneous closures acts by the matrix of the
foam. -/
theorem hasMatrix_of_value_eq {θ : ℤ[X] →+* K}
    (hφθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    {V : FoamBetween (web H₀) (web H)} {f} (h : (F, f) ∈ ⨆ d, compositeValues R H₀ H d)
    (hf : ∀ A B, A.toDecoratedFoam.IsHomogeneous → B.toDecoratedFoam.IsHomogeneous → f A B =
      oppositeValue (((A.stack V).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) :
    HasMatrix φ F (familyMatrix φ g V) :=
  hasMatrix_of_forall hφθ hφ hg h fun A B hA hB => by rw [hf A B hA hB, ← hφθ, map_value_eq hφ hg]

/-- **A combination with the value zero**, however it is closed off, acts by zero. -/
theorem moveHom_eq_zero {θ : ℤ[X] →+* K} (hφθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s))
    (hφ : φ (X 0) ≠ φ (X 1)) (h : (F, 0) ∈ ⨆ d, compositeValues R H₀ H d)
    (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) (b : HeightFamily H₀ 2) : moveHom φ F v b.1 = 0 := by
  obtain ⟨g, hg⟩ := exists_gauge 2
  simpa using hasMatrix_of_forall (M := 0) hφθ hφ hg h (fun A B _ _ => by simp) v b

end FoamCat.Sl2
