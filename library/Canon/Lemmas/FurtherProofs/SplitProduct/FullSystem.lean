/-
Families of foams whose values see every colouring of a web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexReduce
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Full systems of foams

Finitely many foams into a web and out of it form a full system when the table of their values
has the rank of the number of colourings of the web, witnessed integrally.  Then every pairing
factors through them: they span the state space over the integers and separate it.  Only the
table of values enters, so the foams may be replaced by others with the same values.

* `FurtherProofs.SplitProduct.IsFull`: the property.
* `FurtherProofs.SplitProduct.exists_isFull`: a web with an integral splitting has one.
* `FurtherProofs.SplitProduct.IsFull.foamClass_eq_sum`: the foams into the web span.
* `FurtherProofs.SplitProduct.IsFull.eq_zero`: the foams out of the web separate.
-/

namespace FurtherProofs.SplitProduct

open GlFoam GlFoam.FoamBetween

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ : PlaneWeb} {ι ο : Type}

/-- The table of values of foams into a web against foams out of it. -/
noncomputable def gram (N : ℕ) (F : ι → FoamBetween PlaneWeb.empty Γ)
    (G : ο → FoamBetween Γ PlaneWeb.empty) : Matrix ι ο (SymPoly N ℤ) :=
  Matrix.of fun i o => ((F i).stack (G o)).toDecoratedFoam.polynomialValue N ℤ

/-- The table of colour vectors of foams into a web. -/
noncomputable def vectors (N : ℕ) (F : ι → FoamBetween PlaneWeb.empty Γ) :
    Matrix ι {γ // γ ∈ Γ.colourings N} (RatFunInt N) :=
  Matrix.of fun i γ => colourVector N (F i) γ.1

/-- The table of colour covectors of foams out of a web. -/
noncomputable def covectors (N : ℕ) (G : ο → FoamBetween Γ PlaneWeb.empty) :
    Matrix {γ // γ ∈ Γ.colourings N} ο (RatFunInt N) :=
  Matrix.of fun γ o => colourCovector N (G o) γ.1

theorem gram_map (F : ι → FoamBetween PlaneWeb.empty Γ)
    (G : ο → FoamBetween Γ PlaneWeb.empty) :
    (gram N F G).map (algebraMap (SymPoly N ℤ) (RatFunInt N)) = vectors N F * covectors N G := by
  ext i o
  exact (algebraMap_polynomialValue_int (F i) (G o)).trans
    (sum_colourings_colourVector_mul (F i) (G o)).symm

variable [Fintype ι] [Fintype ο]

/-- The table of values of the foams has, integrally, the rank of the number of colourings: it is
cut down to the identity of the colourings by two tables whose product is `T`. -/
def IsFull (N : ℕ) (F : ι → FoamBetween PlaneWeb.empty Γ)
    (G : ο → FoamBetween Γ PlaneWeb.empty) (T : Matrix ο ι (SymPoly N ℤ)) : Prop :=
  ∃ (P : Matrix {γ // γ ∈ Γ.colourings N} ι (RatFunInt N))
    (R : Matrix ο {γ // γ ∈ Γ.colourings N} (RatFunInt N)),
    P * (gram N F G).map (algebraMap (SymPoly N ℤ) (RatFunInt N)) * R = 1 ∧
      R * P = T.map (algebraMap (SymPoly N ℤ) (RatFunInt N))

omit [Fintype ι] [Fintype ο] in
/-- A row of degree `d` is the vector of a combination of foams. -/
theorem exists_finsupp_of_mem_rowPart {d : ℤ}
    {x : {γ // γ ∈ Γ.colourings N} → RatFunInt N} (hx : x ∈ rowPart N Γ d) :
    ∃ c : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℤ,
      Finsupp.linearCombination (SymPoly N ℤ) (fun F γ => colourVector N F γ.1) c = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, -, -, -, rfl⟩ := hx
    exact ⟨Finsupp.single F p, by
      rw [Finsupp.linearCombination_single]; funext γ; rw [Pi.smul_apply, Algebra.smul_def]⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    exact ⟨c + c', map_add _ c c'⟩
  | smul a x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨a • c, map_zsmul _ a c⟩

omit [Fintype ι] [Fintype ο] in
/-- A column of degree `d` is the covector of a combination of foams. -/
theorem exists_finsupp_of_mem_columnPart {d : ℤ}
    {x : {γ // γ ∈ Γ.colourings N} → RatFunInt N} (hx : x ∈ columnPart N Γ d) :
    ∃ c : FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℤ,
      Finsupp.linearCombination (SymPoly N ℤ) (fun G γ => colourCovector N G γ.1) c = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, G, -, -, -, rfl⟩ := hx
    exact ⟨Finsupp.single G p, by
      rw [Finsupp.linearCombination_single]; funext γ; rw [Pi.smul_apply, Algebra.smul_def]⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    exact ⟨c + c', map_add _ c c'⟩
  | smul a x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨a • c, map_zsmul _ a c⟩

/-- **A web with an integral splitting has a full system of foams.** -/
theorem exists_isFull (h : HasIntegralSplitting N Γ) :
    ∃ (ι ο : Type) (_ : Fintype ι) (_ : Fintype ο) (F : ι → FoamBetween PlaneWeb.empty Γ)
      (G : ο → FoamBetween Γ PlaneWeb.empty) (T : Matrix ο ι (SymPoly N ℤ)),
      IsFull N F G T := by
  classical
  obtain ⟨n, d, C, X, hC, hX, hCX⟩ := h
  choose cC hcC using fun a => exists_finsupp_of_mem_columnPart (hC a)
  choose cX hcX using fun a => exists_finsupp_of_mem_rowPart (hX a)
  let sG := Finset.univ.biUnion fun a => (cC a).support
  let sF := Finset.univ.biUnion fun a => (cX a).support
  let ι := {F // F ∈ sF}
  let ο := {G // G ∈ sG}
  let F : ι → FoamBetween PlaneWeb.empty Γ := Subtype.val
  let G : ο → FoamBetween Γ PlaneWeb.empty := Subtype.val
  let f := algebraMap (SymPoly N ℤ) (RatFunInt N)
  let A : Matrix ο (Fin n) (SymPoly N ℤ) := Matrix.of fun o a => cC a o.1
  let B : Matrix (Fin n) ι (SymPoly N ℤ) := Matrix.of fun a i => cX a i.1
  have eA : covectors N G * A.map f = C := by
    ext γ a
    conv_rhs => rw [← congrFun (hcC a) γ, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_apply]
    rw [Finset.sum_subset (Finset.subset_biUnion_of_mem (fun a => (cC a).support)
      (Finset.mem_univ a)) fun x _ hx => by simp [Finsupp.notMem_support_iff.1 hx]]
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun o _ => by
      rw [Pi.smul_apply, Algebra.smul_def, mul_comm]; rfl
  have eB : B.map f * vectors N F = X := by
    ext a γ
    conv_rhs => rw [← congrFun (hcX a) γ, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_apply]
    rw [Finset.sum_subset (Finset.subset_biUnion_of_mem (fun a => (cX a).support)
      (Finset.mem_univ a)) fun x _ hx => by simp [Finsupp.notMem_support_iff.1 hx]]
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Pi.smul_apply, Algebra.smul_def]; rfl
  have hone : covectors N G * ((A * B).map f * vectors N F) = 1 := by
    rw [Matrix.map_mul, Matrix.mul_assoc, eB, ← Matrix.mul_assoc, eA, hCX]
  refine ⟨ι, ο, inferInstance, inferInstance, F, G, A * B * gram N F G * (A * B),
    covectors N G * (A * B).map f, (A * B).map f * vectors N F, ?_, ?_⟩
  · simp only [gram_map, Matrix.mul_assoc] at hone ⊢
    rw [hone, Matrix.mul_one, hone]
  · simp only [Matrix.map_mul, gram_map, Matrix.mul_assoc, f]

namespace IsFull

variable {F : ι → FoamBetween PlaneWeb.empty Γ} {G : ο → FoamBetween Γ PlaneWeb.empty}
  {T : Matrix ο ι (SymPoly N ℤ)} (h : IsFull N F G T)

include h

/-- Every pairing factors through a full system. -/
theorem value_eq (F₀ : FoamBetween PlaneWeb.empty Γ) (G₀ : FoamBetween Γ PlaneWeb.empty) :
    (F₀.stack G₀).toDecoratedFoam.polynomialValue N ℤ =
      ∑ o, ∑ i, (F₀.stack (G o)).toDecoratedFoam.polynomialValue N ℤ * T o i *
        ((F i).stack G₀).toDecoratedFoam.polynomialValue N ℤ := by
  classical
  obtain ⟨P, R, h1, h2⟩ := h
  let f := algebraMap (SymPoly N ℤ) (RatFunInt N)
  have hinv : covectors N G * R * (P * vectors N F) = 1 :=
    mul_eq_one_comm.1 (by
      rw [← h1, gram_map]
      simp only [Matrix.mul_assoc])
  have hT : covectors N G * (T.map f * vectors N F) = 1 := by
    rw [← hinv, ← h2]
    simp only [Matrix.mul_assoc]
  refine Subtype.ext (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N) ?_)
  show f _ = f _
  let v : {γ // γ ∈ Γ.colourings N} → RatFunInt N := fun γ => colourVector N F₀ γ.1
  let c : {γ // γ ∈ Γ.colourings N} → RatFunInt N := fun γ => colourCovector N G₀ γ.1
  have e : dotProduct v c = dotProduct (Matrix.vecMul (Matrix.vecMul v (covectors N G))
      (T.map f)) (Matrix.mulVec (vectors N F) c) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
      hT, Matrix.vecMul_one]
  rw [algebraMap_polynomialValue_int, ← sum_colourings_colourVector_mul]
  refine e.trans ?_
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Matrix.map_apply, Finset.sum_mul,
    map_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [f, algebraMap_polynomialValue_int, ← sum_colourings_colourVector_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

/-- **The foams into the web of a full system span.** -/
theorem foamClass_eq_sum (F₀ : FoamBetween PlaneWeb.empty Γ) :
    StateSpace.foamClass N ℤ F₀ =
      ∑ i, (∑ o, (F₀.stack (G o)).toDecoratedFoam.polynomialValue N ℤ * T o i) •
        StateSpace.foamClass N ℤ (F i) := by
  refine sub_eq_zero.1 (StateSpace.eq_zero_of_pairingWith N ℤ fun G₀ => ?_)
  rw [map_sub, map_sum, sub_eq_zero, StateSpace.pairingWith_foamClass, h.value_eq F₀ G₀,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, StateSpace.pairingWith_foamClass, smul_eq_mul, Finset.sum_mul]

/-- **The foams out of the web of a full system separate.** -/
theorem eq_zero {x : StateSpace N ℤ Γ}
    (hx : ∀ o, StateSpace.pairingWith N ℤ (G o) x = 0) : x = 0 := by
  refine StateSpace.eq_zero_of_pairingWith N ℤ fun G₀ => ?_
  have e : StateSpace.pairingWith N ℤ G₀ = ∑ o, (∑ i, T o i *
      ((F i).stack G₀).toDecoratedFoam.polynomialValue N ℤ) •
        StateSpace.pairingWith N ℤ (G o) := by
    refine StateSpace.linearMap_ext fun F₀ => ?_
    rw [StateSpace.pairingWith_foamClass, h.value_eq F₀ G₀, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [LinearMap.smul_apply, StateSpace.pairingWith_foamClass, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun o _ => by rw [LinearMap.smul_apply, hx o, smul_zero]

end IsFull

end FurtherProofs.SplitProduct
