/-
Matrices over an algebra in Rep_q(G) that the quantum group gauges are morphisms.
-/
import Canon.Lemmas.FurtherNotions.QuantumQuiver.AlgebraInRep
import Canon.Lemmas.FurtherNotions.QuiverTensor.MatrixCoordinates
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionCoeff

/-!
# Matrices over an algebra in `Rep_q(G)` as morphisms

Let the entries of a matrix over an algebra in `Rep_q(G)` transform as the products of the vectors
of a basis of `X` and the covectors of a basis of `Y`.  Then it is the matrix of a morphism from `X`
to the product of the algebra and `Y`.

* `FurtherNotions.QuiverTensor.exists_hasEntryMatrix`: this statement.
-/

open CategoryTheory MonoidalCategory MonObj TensorProduct QuantumGroup Coalgebra
open QuantumGroup.QuiverFrobenius ChainFactorization

noncomputable section

namespace FurtherNotions.QuiverTensor

open ModuliAlgebra QuantumQuiver

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {A X Y : LocallyFiniteLusztigRep G ℂ q}
  [MonObj A] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {b : Module.Basis ι ℂ X.obj.V} {c : Module.Basis κ ℂ Y.obj.V}
  {ρ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Matrix ι ι ℂ}
  {σ τ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Matrix κ κ ℂ} {P : Matrix ι κ (Carrier A)}

/-- The products of the entries with the coefficients of a representation. -/
theorem sum_act_entry (hτ : colCoeff (Carrier A) τ * rowCoeff (Carrier A) σ = 1)
    (hP : IsGaugedBy ρ τ (actionHom (moduleAlgebraOfMonObj A)) P)
    (u : RestrictedUq G.latticeDatum ℂ q) (i : ι) (l : κ) :
    ∑ j, ∑ n ∈ (ℛ ℂ u).index, σ ((ℛ ℂ u).right n) l j •
      (moduleAlgebraOfMonObj A).act ((ℛ ℂ u).left n) (P i j) = ∑ a, ρ u a i • P a l := by
  have h : P.map (actionHom (moduleAlgebraOfMonObj A)) * rowCoeff (Carrier A) σ =
      rowCoeff (Carrier A) ρ * P.map constHom := by
    rw [show P.map _ = _ from hP, Matrix.mul_assoc, hτ, Matrix.mul_one]
  have h1 := congrArg (fun f => f.ofConv u) (congrFun (congrFun h i) l)
  simpa only [Matrix.mul_apply, WithConv.ofConv_sum, LinearMap.sum_apply, Matrix.map_apply,
    rowCoeff_apply, mul_formHom_apply, formHom_mul_constHom, actionHom_apply,
    LinearMap.smulRight_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Matrix.entryLinearMap_apply] using h1

omit [MonObj A] [DecidableEq ι] in
/-- A vector of weight `x` in terms of the components of weight `x` of the basis vectors. -/
theorem eq_sum_of_mem_weight {x : Λ} {v : X.obj.V} (hv : v ∈ X.obj.weight x) :
    v = ∑ i, b.repr v i • X.obj.proj x (b i) := by
  conv_lhs => rw [← X.obj.proj_of_mem hv, ← b.sum_repr v, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

/-- **A matrix that the quantum group gauges is that of a morphism.** -/
theorem exists_hasEntryMatrix (hb : ∀ u i, X.obj.ρ u (b i) = ∑ a, ρ u a i • b a)
    (hc : ∀ u j, Y.obj.ρ u (c j) = ∑ l, σ u l j • c l)
    (hτ : colCoeff (Carrier A) τ * rowCoeff (Carrier A) σ = 1)
    (hP : IsGaugedBy ρ τ (actionHom (moduleAlgebraOfMonObj A)) P) {w : ι → Λ} {w' : κ → Λ}
    (hw : ∀ i, b i ∈ X.obj.weight (w i)) (hw' : ∀ j, c j ∈ Y.obj.weight (w' j))
    (hPw : ∀ i j, P i j ∈ A.obj.weight (w i - w' j)) :
    ∃ T : X ⟶ A ⊗ Y, HasEntryMatrix b c P T := by
  let T : X.obj.V →ₗ[ℂ] A.obj.V ⊗[ℂ] Y.obj.V :=
    b.constr ℂ fun i => ∑ j, (P i j ⊗ₜ[ℂ] c j : A.obj.V ⊗[ℂ] Y.obj.V)
  have hT : ∀ i, T (b i) = ∑ j, (P i j ⊗ₜ[ℂ] c j : A.obj.V ⊗[ℂ] Y.obj.V) := b.constr_basis ℂ _
  have key : ∀ u i, T (X.obj.ρ u (b i)) = (∑ n ∈ (ℛ ℂ u).index, TensorProduct.map
      (A.obj.ρ ((ℛ ℂ u).left n)) (Y.obj.ρ ((ℛ ℂ u).right n))) (T (b i)) := fun u i => by
    have h : ∀ l, ∑ j, ∑ n ∈ (ℛ ℂ u).index, σ ((ℛ ℂ u).right n) l j •
        (A.obj.ρ ((ℛ ℂ u).left n) (P i j)) = ∑ a, ρ u a i • (P a l : A.obj.V) :=
      fun l => sum_act_entry hτ hP u i l
    have e1 : T (X.obj.ρ u (b i)) = ∑ l, (∑ a, ρ u a i • (P a l : A.obj.V)) ⊗ₜ[ℂ] c l := by
      rw [hb, map_sum]
      simp only [map_smul, hT, Finset.smul_sum, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
      exact Finset.sum_comm
    rw [e1, hT]
    simp only [← h, LinearMap.sum_apply, map_sum, TensorProduct.map_tmul, hc,
      TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.sum_tmul,
      ← TensorProduct.smul_tmul']
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hTw : ∀ i, T (b i) ∈ (A ⊗ Y).obj.weight (w i) := fun i => by
    rw [hT]
    refine Submodule.sum_mem _ fun j _ => ?_
    have h := Submodule.tmul_mem_tensorGrading (hPw i j) (hw' j)
    rwa [sub_add_cancel] at h
  refine ⟨ObjectProperty.homMk ⟨T, fun u => b.ext (key u · |>.trans (LinearMap.congr_fun
    (tensorObj_rho_apply A.obj Y.obj u) _).symm), fun x v hv => ?_⟩, hT⟩
  have hv' : T v ∈ (A ⊗ Y).obj.weight x := by
    rw [eq_sum_of_mem_weight (b := b) hv, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases h : w i = x
    · rw [X.obj.proj_of_mem (h ▸ hw i)]
      exact h ▸ hTw i
    · rw [X.obj.proj_of_mem_of_ne (hw i) h, map_zero]
      exact Submodule.zero_mem _
  exact hv'

end FurtherNotions.QuiverTensor

end
