import Canon.Lemmas.MatrixRep.Module
import Canon.Other.Proofs.Algebra.CentralCharacter

/-!
# Classes of irreducible representations in two versions

Let `A` be an algebra over a field `k`. The library has two sets of equivalence classes of
finite-dimensional irreducible representations of `A`.

* A class in `Canon.Irrep k A` contains algebra maps to the endomorphisms of `kⁿ`, and two of them
  are equivalent when a linear isomorphism intertwines them.
* A class in `MatrixRep.Irrep k A` contains algebra maps to the `n × n` matrices, and two of them
  are equivalent when an invertible matrix conjugates one to the other.

Taking the matrix of an endomorphism gives a bijection of the two sets. It respects the dimensions
and, over an algebraically closed field, the central characters.

## Main definitions

* `Published.Links.Irrep.matrixRep`: the matrices of a representation on `kⁿ`.
* `Published.Links.Irrep.equiv`: the bijection from `Canon.Irrep k A` to `MatrixRep.Irrep k A`.

## Main results

* `Published.Links.Irrep.dim_equiv`: corresponding classes have the same dimension.
* `Published.Links.Irrep.centralCharacter_equiv`: corresponding classes have the same central
  character.
-/

namespace Published.Links.Irrep

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {n m : ℕ}

/-- The matrices of a representation on `kⁿ`: an algebra map to the endomorphisms of `kⁿ`, followed
by the isomorphism of the endomorphisms with the `n × n` matrices. -/
def matrixRep (ρ : A →ₐ[k] Module.End k (Fin n → k)) : A →ₐ[k] Matrix (Fin n) (Fin n) k :=
  (LinearMap.toMatrixAlgEquiv' : Module.End k (Fin n → k) ≃ₐ[k] _).toAlgHom.comp ρ

theorem matrixRep_mulVec (ρ : A →ₐ[k] Module.End k (Fin n → k)) (a : A) (v : Fin n → k) :
    (matrixRep ρ a).mulVec v = ρ a v :=
  LinearMap.toMatrix'_mulVec _ _

/-- Every matrix representation is the matrix representation of a representation on `kⁿ`. -/
theorem exists_matrixRep_eq (σ : A →ₐ[k] Matrix (Fin n) (Fin n) k) :
    ∃ ρ : A →ₐ[k] Module.End k (Fin n → k), matrixRep ρ = σ :=
  ⟨(LinearMap.toMatrixAlgEquiv' : Module.End k (Fin n → k) ≃ₐ[k] _).symm.toAlgHom.comp σ,
    AlgHom.ext fun a => LinearMap.toMatrixAlgEquiv'.apply_symm_apply (σ a)⟩

/-- A representation on `kⁿ` is irreducible exactly when its matrix representation is irreducible in
the sense of `MatrixRep.IsIrreducible`. -/
theorem isIrreducible_matrixRep_iff (ρ : A →ₐ[k] Module.End k (Fin n → k)) :
    MatrixRep.IsIrreducible (matrixRep ρ) ↔
      Representation.IsIrreducible (ρ : A →* Module.End k (Fin n → k)) := by
  constructor
  · rintro ⟨hn, h⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
    · exact bot_ne_top (α := Submodule k (Fin n → k)) (congrArg Subrepresentation.toSubmodule e)
    · exact (h W.toSubmodule fun a v hv => matrixRep_mulVec ρ a v ▸ W.apply_mem_toSubmodule a hv).imp
        (fun e => Subrepresentation.toSubmodule_injective e)
        fun e => Subrepresentation.toSubmodule_injective e
  · intro h
    have := Canon.nontrivial_of_isIrreducible h
    refine ⟨Nat.pos_of_ne_zero ?_, fun W hW => ?_⟩
    · rintro rfl
      exact not_subsingleton (Fin 0 → k) inferInstance
    · exact (eq_bot_or_eq_top (⟨W, fun a v hv => matrixRep_mulVec ρ a v ▸ hW a v hv⟩ :
        Subrepresentation (ρ : A →* Module.End k (Fin n → k)))).imp
        (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)

/-- Two representations on `kⁿ` and `kᵐ` are equivalent exactly when the spaces of column vectors of
their matrix representations are isomorphic modules. -/
theorem nonempty_equiv_iff (ρ : A →ₐ[k] Module.End k (Fin n → k))
    (σ : A →ₐ[k] Module.End k (Fin m → k)) :
    Nonempty (Representation.Equiv (ρ : A →* Module.End k (Fin n → k))
      (σ : A →* Module.End k (Fin m → k))) ↔
      Nonempty (MatrixRep.asModule (matrixRep ρ) ≃ₗ[A] MatrixRep.asModule (matrixRep σ)) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨{ e.toLinearEquiv.toAddEquiv with
      map_smul' := fun a v => (congrArg e.toLinearEquiv (matrixRep_mulVec ρ a v)).trans
        ((LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' a) v).trans
          (matrixRep_mulVec σ a _).symm) }⟩
  · rintro ⟨e⟩
    exact ⟨Representation.Equiv.mk (e.restrictScalars k : (Fin n → k) ≃ₗ[k] (Fin m → k)) fun a =>
      LinearMap.ext fun v => (congrArg e (matrixRep_mulVec ρ a v).symm).trans
        ((e.map_smul a v).trans (matrixRep_mulVec σ a _))⟩

/-- The class in `MatrixRep.Irrep` of a finite-dimensional irreducible representation. -/
def toMatrixIrrep (ρ : Canon.FinDimIrrep k A) : MatrixRep.Irrep k A :=
  MatrixRep.Irrep.mk (matrixRep ρ.rep) ((isIrreducible_matrixRep_iff _).2 ρ.isIrreducible)

/-- Two finite-dimensional irreducible representations have the same class in `MatrixRep.Irrep`
exactly when they are equivalent. -/
theorem toMatrixIrrep_eq_iff (ρ σ : Canon.FinDimIrrep k A) :
    toMatrixIrrep ρ = toMatrixIrrep σ ↔ ρ.IsEquivalent σ :=
  (MatrixRep.Irrep.mk_eq_mk_iff_nonempty_linearEquiv _ _).trans (nonempty_equiv_iff _ _).symm

variable (k A) in
/-- **The two sets of irreducible representations.** The bijection from `Canon.Irrep k A` to
`MatrixRep.Irrep k A` that takes the class of a representation on `kⁿ` to the class of its matrix
representation. -/
noncomputable def equiv : Canon.Irrep k A ≃ MatrixRep.Irrep k A :=
  Equiv.ofBijective (Quotient.lift toMatrixIrrep fun ρ σ h => (toMatrixIrrep_eq_iff ρ σ).2 h) <| by
    constructor
    · rintro ⟨ρ⟩ ⟨σ⟩ h
      exact Quotient.sound ((toMatrixIrrep_eq_iff ρ σ).1 h)
    · intro x
      obtain ⟨n, σ, hσ, rfl⟩ := MatrixRep.Irrep.exists_mk_eq x
      obtain ⟨ρ, rfl⟩ := exists_matrixRep_eq σ
      exact ⟨Canon.Irrep.mk ⟨n, ρ, (isIrreducible_matrixRep_iff ρ).1 hσ⟩, rfl⟩

theorem equiv_mk (ρ : Canon.FinDimIrrep k A) :
    equiv k A (Canon.Irrep.mk ρ) = MatrixRep.Irrep.mk (matrixRep ρ.rep)
      ((isIrreducible_matrixRep_iff _).2 ρ.isIrreducible) :=
  rfl

/-- The dimensions `Canon.Irrep.dim` and `MatrixRep.Irrep.dim` of corresponding classes are
equal. -/
theorem dim_equiv (x : Canon.Irrep k A) : (equiv k A x).dim = x.dim := by
  induction x using Quotient.inductionOn with
  | _ ρ => rfl

/-- An algebra map from the centre to the field is the central character of a representation on `kⁿ`
exactly when it is the central character of its matrix representation. -/
theorem hasCentralCharacter_matrixRep_iff (ρ : A →ₐ[k] Module.End k (Fin n → k))
    (τ : Subalgebra.center k A →ₐ[k] k) :
    MatrixRep.HasCentralCharacter (matrixRep ρ) τ ↔ Canon.IsCentralCharacter ρ τ := by
  refine forall_congr' fun z => ?_
  rw [← LinearMap.toMatrixAlgEquiv'.injective.eq_iff, AlgEquiv.commutes,
    Algebra.algebraMap_eq_smul_one]
  rfl

/-- Over an algebraically closed field the central characters `Canon.Irrep.centralCharacter` and
`MatrixRep.Irrep.centralCharacter` of corresponding classes are equal. -/
theorem centralCharacter_equiv [IsAlgClosed k] (x : Canon.Irrep k A) :
    (equiv k A x).centralCharacter = x.centralCharacter := by
  induction x using Quotient.inductionOn with
  | _ ρ =>
    exact (MatrixRep.Irrep.centralCharacter_mk_eq_iff _ _ _).2
      ((hasCentralCharacter_matrixRep_iff _ _).2
        (Classical.choose_spec ρ.existsUnique_isCentralCharacter).1)

end Published.Links.Irrep
