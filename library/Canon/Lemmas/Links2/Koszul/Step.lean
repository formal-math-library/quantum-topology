/-
Koszul factorizations are iterated total factorizations.
-/
import Canon.Published2.Koszul.Basic
import Canon.Published3.MatrixFactorization.KoszulTensor
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Koszul factorizations are iterated total factorizations

The Koszul factorization of `m + 1` pairs is the total factorization of `K --a--> K --b--> K`, for
`K` the Koszul factorization of the first `m` pairs and `(a, b)` the last pair.

## Main results

* `Published2.Koszul.nonempty_iso_koszulTensor`: the isomorphism.
-/

universe v u

open CategoryTheory TensorProduct Published3.Factorization

namespace Published2.Koszul

variable {R : Type u} [CommRing R] (N : Type v) [AddCommGroup N] [Module R N]

/-- Linear isomorphisms that commute with the differentials form an isomorphism. -/
private theorem nonempty_iso {w : R} {M K : Duplex.{v} R w} (e₀ : M.X₀ ≃ₗ[R] K.X₀)
    (e₁ : M.X₁ ≃ₗ[R] K.X₁) (h₀ : e₁.toLinearMap ∘ₗ M.d₀ = K.d₀ ∘ₗ e₀.toLinearMap)
    (h₁ : e₀.toLinearMap ∘ₗ M.d₁ = K.d₁ ∘ₗ e₁.toLinearMap) : Nonempty (M ≅ K) :=
  ⟨{hom := ⟨e₀, e₁, h₀, h₁⟩
    inv := ⟨e₀.symm, e₁.symm,
      LinearMap.ext fun x => e₁.symm_apply_eq.2 (by
        simpa using (LinearMap.congr_fun h₀ (e₀.symm x)).symm),
      LinearMap.ext fun x => e₀.symm_apply_eq.2 (by
        simpa using (LinearMap.congr_fun h₁ (e₁.symm x)).symm)⟩
    hom_inv_id := Duplex.Hom.ext (LinearMap.ext e₀.symm_apply_apply)
      (LinearMap.ext e₁.symm_apply_apply)
    inv_hom_id := Duplex.Hom.ext (LinearMap.ext e₀.apply_symm_apply)
      (LinearMap.ext e₁.apply_symm_apply)}⟩

/-- The tensor product with `A ⊕ B`, each summand written as a tensor product with `R`. -/
private noncomputable def splitEquiv (A B : Type*) [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] : (N ⊗[R] ((A ⊗[R] R) × (B ⊗[R] R))) ≃ₗ[R] (N ⊗[R] A) × (N ⊗[R] B) :=
  (LinearEquiv.lTensor N ((TensorProduct.rid R A).prodCongr (TensorProduct.rid R B))).trans
    (TensorProduct.prodRight R R N A B)

private theorem splitEquiv_tmul {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (n : N) (x : A ⊗[R] R) (y : B ⊗[R] R) : splitEquiv N A B (n ⊗ₜ (x, y)) =
      (n ⊗ₜ TensorProduct.rid R A x, n ⊗ₜ TensorProduct.rid R B y) := by
  simp [splitEquiv]

private theorem rid_smul {A : Type*} [AddCommGroup A] [Module R A] (c : R) (x : A ⊗[R] R) :
    TensorProduct.rid R A (map .id (c • .id) x) = c • TensorProduct.rid R A x :=
  LinearMap.congr_fun (f := (TensorProduct.rid R A).toLinearMap ∘ₗ map .id (c • .id))
    (g := c • (TensorProduct.rid R A).toLinearMap)
    (TensorProduct.ext' fun x r => by simp [smul_smul]) x

private theorem rid_map {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (x : A ⊗[R] R) :
    TensorProduct.rid R B (map f .id x) = f (TensorProduct.rid R A x) :=
  LinearMap.congr_fun (f := (TensorProduct.rid R B).toLinearMap ∘ₗ map f .id)
    (g := f ∘ₗ (TensorProduct.rid R A).toLinearMap) (TensorProduct.ext' fun x r => by simp) x

/-- The Koszul factorization of `m + 1` pairs is the total factorization that the last pair makes
out of the Koszul factorization of the other pairs. -/
theorem nonempty_iso_koszulTensor : ∀ {m : ℕ} (a b : Fin (m + 1) → R),
    Nonempty (factorization N a b ≅ koszulTensor (a (Fin.last m)) (b (Fin.last m))
      ((add_comm _ _).trans (Fin.sum_univ_castSucc fun i => a i * b i).symm)
      (factorization N (fun i => a i.castSucc) fun i => b i.castSucc))
  | 0, a, b => by
    have : Subsingleton (N ⊗[R] PUnit.{u + 1}) := inferInstance
    let e₀ : (N ⊗[R] R) ≃ₗ[R] (N ⊗[R] R) × (N ⊗[R] PUnit.{u + 1}) :=
      { toFun x := (x, 0)
        invFun x := x.1
        map_add' x y := by simp
        map_smul' r x := by simp
        left_inv x := rfl
        right_inv x := Prod.ext rfl (Subsingleton.elim _ _) }
    let e₁ : (N ⊗[R] R) ≃ₗ[R] (N ⊗[R] PUnit.{u + 1}) × (N ⊗[R] R) :=
      { toFun x := (0, x)
        invFun x := x.2
        map_add' x y := by simp
        map_smul' r x := by simp
        left_inv x := rfl
        right_inv x := Prod.ext (Subsingleton.elim _ _) rfl }
    refine nonempty_iso (M := factorization N a b) e₀ e₁ (LinearMap.ext fun (x : N ⊗[R] R) => ?_)
      (LinearMap.ext fun (x : N ⊗[R] R) => ?_)
    · refine Prod.ext (this.elim _ _) ?_
      change LinearMap.lTensor N (a 0 • LinearMap.id) x =
        a 0 • x + -LinearMap.lTensor N (0 : PUnit.{u + 1} →ₗ[R] R) 0
      simp
    · refine Prod.ext ?_ (this.elim _ _)
      change LinearMap.lTensor N (b 0 • LinearMap.id) x =
        LinearMap.lTensor N (0 : PUnit.{u + 1} →ₗ[R] R) 0 + b 0 • x
      simp
  | m + 1, a, b => by
    let K := Duplex.koszulFactorization (m + 1) (fun i => a i.castSucc) fun i => b i.castSucc
    let s := splitEquiv (R := R) N K.X₀ K.X₁
    refine nonempty_iso (M := factorization N a b)
      (s.trans ((LinearEquiv.refl R _).prodCongr (LinearEquiv.neg R)))
      (s.trans (LinearEquiv.prodComm R _ _))
      (TensorProduct.ext' fun n (x : (K.X₀ ⊗[R] R) × (K.X₁ ⊗[R] R)) => ?_)
      (TensorProduct.ext' fun n (x : (K.X₀ ⊗[R] R) × (K.X₁ ⊗[R] R)) => ?_)
    · change (s (n ⊗ₜ (map .id (a (Fin.last _) • .id) x.1 + map K.d₁ .id x.2,
          map K.d₀ .id x.1 + -map .id (b (Fin.last _) • .id) x.2))).swap =
        (K.d₀.lTensor N (s (n ⊗ₜ x)).1 + b (Fin.last _) • -(s (n ⊗ₜ x)).2,
          a (Fin.last _) • (s (n ⊗ₜ x)).1 + -K.d₁.lTensor N (-(s (n ⊗ₜ x)).2))
      rw [splitEquiv_tmul, show s (n ⊗ₜ x) = _ from splitEquiv_tmul N n x.1 x.2]
      simp [rid_smul, rid_map, tmul_add, tmul_neg]
    · change ((s (n ⊗ₜ (map .id (b (Fin.last _) • .id) x.1 + map K.d₁ .id x.2,
          map K.d₀ .id x.1 + -map .id (a (Fin.last _) • .id) x.2))).1,
        -(s (n ⊗ₜ (map .id (b (Fin.last _) • .id) x.1 + map K.d₁ .id x.2,
          map K.d₀ .id x.1 + -map .id (a (Fin.last _) • .id) x.2))).2) =
        (K.d₁.lTensor N (s (n ⊗ₜ x)).2 + b (Fin.last _) • (s (n ⊗ₜ x)).1,
          a (Fin.last _) • (s (n ⊗ₜ x)).2 + -K.d₀.lTensor N (s (n ⊗ₜ x)).1)
      rw [splitEquiv_tmul, show s (n ⊗ₜ x) = _ from splitEquiv_tmul N n x.1 x.2]
      simp [rid_smul, rid_map, tmul_add, tmul_neg]
      exact add_comm _ _

end Published2.Koszul
