import Canon.Lemmas.Quantum.Lattice.OnSiteAction
import Canon.Lemmas.SmallIndexSubfactors.GroupModel.KernelSymmetry
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Permutation matrices acting on the infinite tensor power

The proof that the kernels of small permutation groups give subfactors lets a permutation of `Fin n`
act on the algebraic infinite tensor power of the `n × n` matrices, by its permutation matrix at
every site. The infinite tensor power is the dense subalgebra of local operators of every official
quasi-local algebra with `n` levels at the sites `0, 1, 2, …`, and this action is the restriction of
the official on-site action of the permutation matrices.

## Main definitions and results

* `localEmbedding`: the infinite tensor power inside a quasi-local algebra.
* `localEmbedding_injective`, `range_localEmbedding`: its image are the local operators.
* `isOnSiteAction_iff_permAut`, `existsUnique_isOnSiteAction_permHom`: the official on-site action
  is the action of the proof on local operators.
-/

open Quantum.Lattice SmallIndexSubfactors TensorTower

namespace Published2.Links.SmallIndexSubfactors

variable {n : ℕ}

/-- The permutation matrices as a unitary representation of the permutations of `Fin n`. -/
noncomputable def permUnitary (n : ℕ) : Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin n) ℂ :=
  (Matrix.permMatrixHom (n := Fin n) (R := ℂ)).codRestrict _ fun σ ↦ by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.permMatrixHom_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_inv, mul_inv_cancel,
      Matrix.permMatrix_one]

/-- The entries of a permutation matrix: it sends the basis vector `j` to the basis vector `σ j`. -/
theorem permUnitary_apply (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (permUnitary n σ : Matrix (Fin n) (Fin n) ℂ) i j = if i = σ j then 1 else 0 := by
  change (σ⁻¹).permMatrix ℂ i j = _
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  refine if_congr ?_ rfl rfl
  rw [Option.mem_some_iff, Equiv.Perm.inv_eq_iff_eq]

variable {A : Type*} [CStarAlgebra A] {κ : ∀ X : Finset ℕ, VolumeOp (fun _ ↦ n) X →⋆ₐ[ℂ] A}

private theorem includeOp_toEuclideanCLM {T T' : Finset ℕ} (h : T ⊆ T') (x : Loc n T) :
    includeOp (d := fun _ ↦ n) h (Matrix.toEuclideanCLM (𝕜 := ℂ) x) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (incl h x) := by
  refine opMatrix_injective (Matrix.ext fun a b ↦ ?_)
  rw [opMatrix_includeOp, opMatrix, opMatrix, StarAlgEquiv.symm_apply_apply,
    StarAlgEquiv.symm_apply_apply]
  rfl

/-- The local operators with a given matrix on a finite set of sites. -/
private noncomputable def localHom (κ : ∀ X : Finset ℕ, VolumeOp (fun _ ↦ n) X →⋆ₐ[ℂ] A)
    (T : Finset ℕ) : Loc n T →⋆ₐ[ℂ] A :=
  (κ T).comp (Matrix.toEuclideanCLM (n := T → Fin n) (𝕜 := ℂ)).toStarAlgHom

/-- The algebraic infinite tensor power of the `n × n` matrices as a subalgebra of a quasi-local
algebra with `n` levels at every site: a matrix on a finite set of sites goes to the local operator
with this matrix. -/
noncomputable def localEmbedding (hκ : IsQuasiLocalAlgebra (fun _ ↦ n) κ) :
    TensorTower n →⋆ₐ[ℂ] A where
  toFun := DirectLimit.lift (fun _ _ (h : _ ≤ _) ↦ incl (n := n) h) (fun T ↦ localHom κ T)
    (fun _ _ h x ↦ (hκ.apply_includeOp h _).symm.trans
      (congrArg (κ _) (includeOp_toEuclideanCLM h x)))
  map_one' := by
    rw [← map_one (of (n := n) ∅)]
    exact map_one (localHom κ ∅)
  map_mul' x y := by
    obtain ⟨T, x, y, rfl, rfl⟩ := exists_of₂ x y
    rw [← map_mul]
    exact map_mul (localHom κ T) x y
  map_zero' := by
    rw [← map_zero (of (n := n) ∅)]
    exact map_zero (localHom κ ∅)
  map_add' x y := by
    obtain ⟨T, x, y, rfl, rfl⟩ := exists_of₂ x y
    rw [← map_add]
    exact map_add (localHom κ T) x y
  commutes' c := by
    rw [← AlgHomClass.commutes (of (n := n) ∅) c]
    exact AlgHomClass.commutes (localHom κ ∅) c
  map_star' x := by
    obtain ⟨T, x, rfl⟩ := exists_of x
    rw [← map_star]
    exact map_star (localHom κ T) x

variable (hκ : IsQuasiLocalAlgebra (fun _ ↦ n) κ)

/-- The local operator of a matrix on a finite set of sites. -/
theorem localEmbedding_of (T : Finset ℕ) (x : Loc n T) :
    localEmbedding hκ (of T x) = κ T (Matrix.toEuclideanCLM (𝕜 := ℂ) x) :=
  rfl

/-- The infinite tensor power is embedded in the quasi-local algebra. -/
theorem localEmbedding_injective : Function.Injective (localEmbedding hκ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨T, x, rfl⟩ := exists_of x
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) x = 0 := hκ.injective T (hx.trans (map_zero _).symm)
  rw [(EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ))) (h.trans (map_zero _).symm), map_zero]

/-- The image of the infinite tensor power are the local operators, which are dense in the
quasi-local algebra. -/
theorem range_localEmbedding : Set.range (localEmbedding hκ) = ⋃ X, Set.range (κ X) := by
  ext a
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨T, x, rfl⟩ := exists_of x
    exact ⟨T, _, rfl⟩
  · rintro ⟨T, x, rfl⟩
    refine ⟨of T ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm x), ?_⟩
    rw [localEmbedding_of, StarAlgEquiv.apply_symm_apply]

/-- The permutation matrix of a permutation at every site of a finite set. -/
private def sitePerm (σ : Equiv.Perm (Fin n)) (T : Finset ℕ) : Loc n T :=
  Matrix.of fun p q ↦ if (configPerm σ T).symm p = q then 1 else 0

private theorem productOp_permUnitary (σ : Equiv.Perm (Fin n)) (T : Finset ℕ) :
    (productOp (d := fun _ ↦ n) fun _ ↦ (permUnitary n σ : Matrix (Fin n) (Fin n) ℂ) :
      VolumeOp (fun _ ↦ n) T) = Matrix.toEuclideanCLM (n := T → Fin n) (𝕜 := ℂ) (sitePerm σ T) := by
  refine congrArg (Matrix.toEuclideanCLM (n := T → Fin n) (𝕜 := ℂ)) (Matrix.ext fun p q ↦ ?_)
  change ∏ x, (permUnitary n σ : Matrix (Fin n) (Fin n) ℂ) (p x) (q x) = _
  simp_rw [permUnitary_apply]
  rw [Fintype.prod_boole]
  refine if_congr ?_ rfl rfl
  rw [Equiv.symm_apply_eq, funext_iff]
  rfl

private theorem sitePerm_conj (σ : Equiv.Perm (Fin n)) (T : Finset ℕ) (x : Loc n T) :
    sitePerm σ T * x * star (sitePerm σ T) =
      x.submatrix (configPerm σ T).symm (configPerm σ T).symm := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.star_apply, sitePerm, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, apply_ite star, star_one,
    star_zero, mul_ite, mul_one, mul_zero, Matrix.submatrix_apply]

/-- Conjugation of a local operator by the permutation matrix at every site permutes the entries of
its matrix. -/
private theorem productOp_conj (σ : Equiv.Perm (Fin n)) (T : Finset ℕ) (x : Loc n T)
    {P : VolumeOp (fun _ ↦ n) T}
    (hP : P = productOp (d := fun _ ↦ n) fun _ ↦ (permUnitary n σ : Matrix (Fin n) (Fin n) ℂ)) :
    P * Matrix.toEuclideanCLM (n := T → Fin n) (𝕜 := ℂ) x * star P =
      Matrix.toEuclideanCLM (n := T → Fin n) (𝕜 := ℂ)
        (x.submatrix (configPerm σ T).symm (configPerm σ T).symm) := by
  rw [hP, productOp_permUnitary, ← sitePerm_conj]
  have h := (Matrix.toEuclideanCLM (n := T → Fin n) (𝕜 := ℂ)).map_star' (sitePerm σ T)
  have h2 := map_mul (Matrix.toEuclideanCLM (n := T → Fin n) (𝕜 := ℂ)) (sitePerm σ T) x
  have h3 := map_mul (Matrix.toEuclideanCLM (n := T → Fin n) (𝕜 := ℂ)) (sitePerm σ T * x)
    (star (sitePerm σ T))
  exact (h3.trans (congrArg₂ (· * ·) h2 h)).symm

/-- Automorphisms of a quasi-local algebra with `n` levels at the sites `0, 1, 2, …`, one for each
permutation of `Fin n`, are the official on-site action of the permutation matrices on all sites if
and only if on the local operators they are the action of the proof on the infinite tensor power. -/
theorem isOnSiteAction_iff_permAut (β : Equiv.Perm (Fin n) → A ≃⋆ₐ[ℂ] A) :
    hκ.IsOnSiteAction (permUnitary n) Set.univ β ↔
      ∀ σ x, β σ (localEmbedding hκ x) = localEmbedding hκ (permAut σ x) := by
  have key : ∀ σ (T : Finset ℕ) (x : Loc n T), localEmbedding hκ (permAut σ (of T x)) =
      κ T (productOp (d := fun _ ↦ n) (fun _ ↦ (permUnitary n σ : Matrix (Fin n) (Fin n) ℂ)) *
        Matrix.toEuclideanCLM (n := T → Fin n) (𝕜 := ℂ) x *
        star (productOp (d := fun _ ↦ n) fun _ ↦
          (permUnitary n σ : Matrix (Fin n) (Fin n) ℂ))) := fun σ T x ↦ by
    rw [productOp_conj σ T x rfl, permAut_of, localEmbedding_of]
  constructor
  · intro h σ x
    obtain ⟨T, x, rfl⟩ := exists_of x
    rw [key, localEmbedding_of, h σ T]
    simp only [Set.mem_univ, if_true]
  · intro h σ T a
    obtain ⟨x, rfl⟩ := (Matrix.toEuclideanCLM (n := T → Fin n) (𝕜 := ℂ)).surjective a
    have := h σ (of T x)
    rw [key, localEmbedding_of] at this
    simp only [Set.mem_univ, if_true]
    exact this

/-- For every quasi-local algebra with `n` levels at the sites `0, 1, 2, …` there is exactly one
official on-site action of the permutation matrices on all sites, and on the local operators it is
the action of the proof, given there by the endomorphism of each permutation. -/
theorem existsUnique_isOnSiteAction_permHom :
    ∃! β : Equiv.Perm (Fin n) → A ≃⋆ₐ[ℂ] A, hκ.IsOnSiteAction (permUnitary n) Set.univ β ∧
      ∀ σ x, β σ (localEmbedding hκ x) = localEmbedding hκ (permHom σ x) := by
  obtain ⟨β, hβ, huniq⟩ := hκ.existsUnique_isOnSiteAction (permUnitary n) Set.univ
  exact ⟨β, ⟨hβ, (isOnSiteAction_iff_permAut hκ β).1 hβ⟩, fun β' h ↦ huniq β' h.1⟩

end Published2.Links.SmallIndexSubfactors
