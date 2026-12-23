/-
Integrable highest weight modules of a weight lattice in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.HighestWeight
import Canon.Lemmas.Links2.Proofs.QuantumGroup.IntegerForm
import Canon.Lemmas.QuantumGroup.IntegrableWeightLattice

/-!
# Integrable highest weight modules in the two parts of the library

For natural numbers `n i`, the module `Canon.QuantumGroup.HighestWeightModule D n` over the generic
quantum group of the root lattice is the official module `V(λ)`, for every dominant weight `λ` of
a weight lattice with `⟨h_i, λ⟩ = n i`; such a weight exists for all numbers `n i`.

## Main definitions

* `Published2.Links.QuantumGroup.highestWeightModule`: the isomorphism.

## Main statements

* `Published2.Links.QuantumGroup.highestWeightModule_vector`: the highest weight vectors.
* `Published2.Links.QuantumGroup.highestWeightModule_smul`: the action of the quantum group.
* `Published2.Links.QuantumGroup.exists_labels_eq`: all numbers `n i` occur.
-/

noncomputable section

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup _root_.QuantumGroup.IntegrableModule

variable {I : Type*} {D : Canon.CartanDatum I} {P : Type*} [AddCommGroup P]
  (W : WeightLattice (cartanDatum D) P) (lam : P) (hlam : W.IsDominant lam)

/-- The integrable highest weight module of the numbers `⟨h_i, λ⟩` is the module `V(λ)` of the
dominant weight `λ`. -/
def highestWeightModule :
    Canon.QuantumGroup.HighestWeightModule D (labels W lam) ≃ₗ[RatFunc ℚ]
      IntegrableModule W lam hlam :=
  RootForm.ofOther (cartanDatum D) (labels W lam)

/-- The highest weight vectors correspond. -/
@[simp]
theorem highestWeightModule_vector :
    highestWeightModule W lam hlam (Canon.QuantumGroup.highestWeightVector D (labels W lam)) =
      vector W lam hlam :=
  RootForm.ofOther_vector (cartanDatum D) (labels W lam)

/-- The torus elements of the simple roots correspond. -/
theorem highestWeightModule_K_root_smul (i : I)
    (v : Canon.QuantumGroup.HighestWeightModule D (labels W lam)) :
    highestWeightModule W lam hlam
        ((Canon.QuantumGroup.K (Finsupp.single i 1) : Canon.GenericQuantumGroup D) • v) =
      Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (cartanDatum D))
        (Finsupp.single i 1) • highestWeightModule W lam hlam v := by
  refine (RootForm.ofOther_K_smul (cartanDatum D) (labels W lam) i v).trans ?_
  rw [rootLattice_K_smul, K_smul]
  exact (DFunLike.congr_fun (opTorus_root (cartanDatum D) (labels W lam) W.torusDatum
    (eval_torus_root W lam hlam) i) _).symm.trans (by simp [WeightLattice.torusDatum]; rfl)

/-- The torus elements correspond. -/
theorem highestWeightModule_K_smul (μ : I →₀ ℤ)
    (v : Canon.QuantumGroup.HighestWeightModule D (labels W lam)) :
    highestWeightModule W lam hlam
        ((Canon.QuantumGroup.K μ : Canon.GenericQuantumGroup D) • v) =
      Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (cartanDatum D)) μ •
        highestWeightModule W lam hlam v := by
  let S : AddSubgroup (I →₀ ℤ) :=
    { carrier := {μ | ∀ v, highestWeightModule W lam hlam
        ((Canon.QuantumGroup.K μ : Canon.GenericQuantumGroup D) • v) =
          Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (cartanDatum D)) μ •
            highestWeightModule W lam hlam v}
      zero_mem' := fun v => by rw [Canon.QuantumGroup.K_zero, Uq.K_zero, one_smul, one_smul]
      add_mem' := fun {a b} ha hb v => by
        rw [← Canon.QuantumGroup.K_mul_K, ← Uq.K_mul_K, mul_smul, mul_smul, ha, hb]
      neg_mem' := fun {a} ha v => by
        have h := ha ((Canon.QuantumGroup.K (-a) : Canon.GenericQuantumGroup D) • v)
        rw [← mul_smul, Canon.QuantumGroup.K_mul_K_neg, one_smul] at h
        rw [h, ← mul_smul, Uq.K_neg_mul_K, one_smul] }
  suffices h : μ ∈ S from h v
  induction μ using Finsupp.induction_linear with
  | zero => exact zero_mem S
  | add a b ha hb => exact add_mem ha hb
  | single i m =>
    have h := zsmul_mem (K := S) (x := Finsupp.single i 1)
      (highestWeightModule_K_root_smul W lam hlam i) m
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h

/-- The isomorphism respects the actions of the quantum group of the root lattice. -/
theorem highestWeightModule_smul
    (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (cartanDatum D)))
    (v : Canon.QuantumGroup.HighestWeightModule D (labels W lam)) :
    highestWeightModule W lam hlam (genericQuantumGroup D u • v) =
      u • highestWeightModule W lam hlam v := by
  induction u using Uq.induction_on generalizing v with
  | algebraMap r => rw [AlgEquiv.commutes, algebraMap_smul, algebraMap_smul, map_smul]
  | E i =>
    rw [genericQuantumGroup_E, rootLattice_E_smul, E_smul]
    exact RootForm.ofOther_E_smul (cartanDatum D) (labels W lam) i v
  | F i =>
    rw [genericQuantumGroup_F, rootLattice_F_smul, F_smul]
    exact RootForm.ofOther_F_smul (cartanDatum D) (labels W lam) i v
  | K μ =>
    rw [genericQuantumGroup_K]
    exact highestWeightModule_K_smul W lam hlam μ v
  | add a b ha hb => rw [map_add, add_smul, map_add, ha, hb, add_smul]
  | mul a b ha hb => rw [map_mul, mul_smul, ha, hb, mul_smul]

/-- The simple coroots of a weight lattice with a weight of given numbers `n i`: the lattice is
generated by the simple roots, the fundamental weights and that weight. -/
private def freeCoroot (D : Canon.CartanDatum I) (n : I → ℕ) (i : I) :
    (I →₀ ℤ) × (I →₀ ℤ) × ℤ →+ ℤ :=
  (Finsupp.liftAddHom fun j => zmultiplesHom ℤ (D.a i j)).comp (AddMonoidHom.fst _ _) +
    ((Finsupp.applyAddHom i).comp ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)) +
      (zmultiplesHom ℤ (n i : ℤ)).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))

/-- The value of a simple coroot on a simple root. -/
private theorem freeCoroot_root (D : Canon.CartanDatum I) (n : I → ℕ) (i j : I) :
    freeCoroot D n i (Finsupp.single j 1, 0) = D.a i j := by
  simp [freeCoroot]

/-- A weight lattice with a weight of given numbers `n i`. -/
private def freeWeightLattice (D : Canon.CartanDatum I) (n : I → ℕ) :
    WeightLattice (cartanDatum D) ((I →₀ ℤ) × (I →₀ ℤ) × ℤ) where
  free := inferInstance
  root i := (Finsupp.single i 1, 0)
  fundamental i := (0, Finsupp.single i 1, 0)
  coroot := freeCoroot D n
  form := (Finsupp.liftAddHom fun i => zmultiplesHom _
    (D.d i • (Int.castAddHom ℚ).comp (freeCoroot D n i))).comp (AddMonoidHom.fst _ _)
  form_root_self i := by simp [freeCoroot_root, D.a_self, mul_comm]
  coroot_eq i lam := by
    have : (D.d i : ℚ) ≠ 0 := by exact_mod_cast (D.d_pos i).ne'
    simp [freeCoroot_root, D.a_self]
    field_simp
  coroot_root i j := freeCoroot_root D n i j
  coroot_fundamental_self i := by simp [freeCoroot]
  coroot_fundamental_of_ne i j h := by simp [freeCoroot, h]

/-- All natural numbers `n i` are the numbers `⟨h_i, λ⟩` of a dominant weight `λ` of a weight
lattice. -/
theorem exists_labels_eq (D : Canon.CartanDatum I) (n : I → ℕ) :
    ∃ (W : WeightLattice (cartanDatum D) ((I →₀ ℤ) × (I →₀ ℤ) × ℤ))
      (lam : (I →₀ ℤ) × (I →₀ ℤ) × ℤ), W.IsDominant lam ∧ labels W lam = n := by
  have h i : (freeWeightLattice D n).coroot i (0, 0, 1) = n i := by
    simp [freeWeightLattice, freeCoroot]
  exact ⟨freeWeightLattice D n, (0, 0, 1), fun i => by simp [h],
    funext fun i => by simp [labels, h]⟩

end Published2.Links.QuantumGroup
