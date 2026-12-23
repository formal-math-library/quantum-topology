/-
Deformations of a fibre of a free algebra along tangent vectors.
-/
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Deformations of a fibre

Let `A` be an algebra, free of finite rank over a central subring `R`, and let `x` be a point of
`R`.  A tangent vector `D` at `x` gives a self-extension of the fibre of `A` at `x` on which a
function `z` acts by `x z + D z ε`.

* `FurtherProofs.QuiverAzumaya.exists_fibre_deformation`.
-/

noncomputable section

open Matrix TrivSqZeroExt
open scoped DualNumber

namespace FurtherProofs.QuiverAzumaya

variable {k R A ι : Type} [Field k] [CommRing R] [Algebra k R] [Ring A] [Algebra R A] [Fintype ι]

/-- Matrices of dual numbers multiply multiples of `ε` by their constant terms. -/
theorem mulVec_inr (N : Matrix ι ι k[ε]) (v : ι → k) :
    N *ᵥ (fun i => inr (v i)) = fun i => (inr ((N.map fst *ᵥ v) i) : k[ε]) := by
  funext i
  ext
  · simp [mulVec, dotProduct, fst_sum]
  · simp [mulVec, dotProduct, snd_sum, mul_comm]

/-- The constant terms of a product of a matrix and a vector of dual numbers. -/
theorem fst_mulVec (N : Matrix ι ι k[ε]) (w : ι → k[ε]) :
    (fun i => fst ((N *ᵥ w) i)) = N.map fst *ᵥ fun i => fst (w i) := by
  funext i
  simp [mulVec, dotProduct, fst_sum]

variable [DecidableEq ι] (b : Module.Basis ι R A)

/-- The fibre over a homomorphism from the central subring, in coordinates. -/
abbrev fibreModule {T : Type} [CommRing T] (y : R →+* T) : Module A (ι → T) :=
  Module.compHom (ι → T) (y.mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom)

/-- The action on the fibre in coordinates. -/
theorem fibreModule_smul {T : Type} [CommRing T] (y : R →+* T) (a : A) (v : ι → T) :
    letI := fibreModule b y
    a • v = (Algebra.leftMulMatrix b a).map y *ᵥ v := rfl

/-- The fibre at a point, in coordinates. -/
theorem exists_fibreEquiv (x : R →ₐ[k] k) :
    letI := fibreModule b (x : R →+* k)
    Nonempty ((A ⧸ Submodule.span A (algebraMap R A '' {z | x z = 0})) ≃ₗ[A] (ι → k)) := by
  let := fibreModule b (x : R →+* k)
  let c : A →ₗ[A] ι → k :=
    { toFun := fun a i => x (b.repr a i)
      map_add' := fun a a' => funext fun i => by simp
      map_smul' := fun a a' => funext fun i => by
        rw [smul_eq_mul, ← Algebra.leftMulMatrix_mulVec_repr, RingHom.id_apply, fibreModule_smul]
        exact RingHom.map_mulVec (x : R →+* k) _ _ i }
  have hc : Function.Surjective c := fun v =>
    ⟨∑ i, algebraMap k R (v i) • b i, funext fun j => by
      simp [c, Finsupp.single_apply, apply_ite x]⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ (le_antisymm (Submodule.span_le.2 ?_) fun a ha => ?_)).trans
    (c.quotKerEquivOfSurjective hc)⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine funext fun i => ?_
    show x (b.repr (algebraMap R A z) i) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
      show x z = 0 from hz, zero_mul]
  · rw [← b.sum_repr a]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def, Algebra.commutes]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, congrFun ha i, rfl⟩)

include b in
/-- **Deformations of the fibre** along tangent vectors. -/
theorem exists_fibre_deformation (x : R →ₐ[k] k) (D : R →ₗ[k] k)
    (hD : ∀ y z, D (y * z) = x y * D z + x z * D y) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module A W)
      (ι : (A ⧸ Submodule.span A (algebraMap R A '' {z | x z = 0})) →ₗ[A] W)
      (p : W →ₗ[A] A ⧸ Submodule.span A (algebraMap R A '' {z | x z = 0})),
      Function.Injective ι ∧ Function.Surjective p ∧ Function.Exact ι p ∧
        ∀ z w, algebraMap R A z • w = algebraMap R A (algebraMap k R (x z)) • w +
          algebraMap R A (algebraMap k R (D z)) • ι (p w) := by
  have hD1 : D 1 = 0 := by simpa using hD 1 1
  have hDc : ∀ c, D (algebraMap k R c) = 0 := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hD1, smul_zero]
  let y : R →+* k[ε] :=
    { toFun := fun z => inl (x z) + inr (D z)
      map_one' := by simp [hD1]
      map_mul' := fun z z' => by
        rw [map_mul, hD]
        ext <;> simp [mul_comm]
      map_zero' := by simp
      map_add' := fun z z' => by ext <;> simp }
  let := fibreModule b y
  let := fibreModule b (x : R →+* k)
  obtain ⟨g⟩ := exists_fibreEquiv b x
  have hy : ∀ a, ((Algebra.leftMulMatrix b a).map y).map fst = (Algebra.leftMulMatrix b a).map x :=
    fun a => Matrix.ext fun i j => by simp [y]
  let i : (ι → k) →ₗ[A] ι → k[ε] :=
    { toFun := fun v i => inr (v i)
      map_add' := fun v w => funext fun i => inr_add _ _ _
      map_smul' := fun a v => by
        rw [RingHom.id_apply, fibreModule_smul, fibreModule_smul, mulVec_inr, hy]
        rfl }
  let p : (ι → k[ε]) →ₗ[A] ι → k :=
    { toFun := fun w i => fst (w i)
      map_add' := fun v w => rfl
      map_smul' := fun a v => by
        rw [RingHom.id_apply, fibreModule_smul, fibreModule_smul, fst_mulVec, hy]
        rfl }
  refine ⟨ι → k[ε], inferInstance, inferInstance, i ∘ₗ g.toLinearMap, g.symm.toLinearMap ∘ₗ p,
    ?_, ?_, ?_, fun z w => ?_⟩
  · intro v w h
    refine g.injective (funext fun j => ?_)
    exact congrArg snd (congrFun h j)
  · intro v
    exact ⟨fun j => inl (g v j), g.symm_apply_apply v⟩
  · intro w
    constructor
    · intro hw
      have h : p w = 0 := by simpa using hw
      refine ⟨g.symm fun j => snd (w j), funext fun j => ?_⟩
      show inr (g (g.symm fun j => snd (w j)) j) = w j
      rw [g.apply_symm_apply]
      exact TrivSqZeroExt.ext (congrFun h j).symm rfl
    · rintro ⟨v, rfl⟩
      exact g.symm.map_zero
  · have hz : ∀ (z : R) (w : ι → k[ε]), algebraMap R A z • w = fun j => y z * w j := fun z w => by
      rw [fibreModule_smul, AlgHom.commutes, Matrix.algebraMap_eq_diagonal, diagonal_map y.map_zero]
      exact funext fun j => mulVec_diagonal _ _ _
    have hp : (i ∘ₗ g.toLinearMap) ((g.symm.toLinearMap ∘ₗ p) w) = fun j => inr (fst (w j)) :=
      congrArg i (g.apply_symm_apply (p w))
    rw [hp, hz, hz, hz]
    refine funext fun j => ?_
    ext
    · simp [y]
    · simp [y, hDc, mul_comm, add_comm]

end FurtherProofs.QuiverAzumaya
