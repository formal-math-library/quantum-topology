/-
The group algebra of the Klein four-group: idempotent basis and the R-matrix of the double of
the group of order two.
-/
import Canon.Lemmas.Hopf.Bicharacter
import Canon.Lemmas.Hopf.Contraction
import Canon.Lemmas.Hopf.TensorForm
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Module

/-!
# The group algebra of `ℤ/2 × ℤ/2` and the R-matrix of the double of `ℤ/2`

The group algebra `k[ℤˣ × ℤˣ]` with generators `a = (-1, 1)` and `b = (1, -1)` is the quantum
double of the group algebra of the group of order two when `2` is invertible, with universal
R-matrix `R = ½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` (`Hopf.Bicharacter.rMatrix k a b`).

* `Hopf.KleinFour.idemBasis`: the basis of the four orthogonal idempotents
  `¼ (1 ± a) (1 ± b)`.
* `Hopf.KleinFour.comm_rMatrix_mul_rMatrix`: the monodromy `R₂₁ R`, explicitly.
* `Hopf.KleinFour.comm_rMatrix_mul_rMatrix_eq_sum`: the monodromy is `∑ bₛ ⊗ b'ₛ` for the basis
  of group elements and the basis of idempotents, so its contraction is bijective
  (`Hopf.KleinFour.bijective_contractSnd_comm_rMatrix_mul_rMatrix`).
* `Hopf.KleinFour.comm_rMatrix_mul_rMatrix_ne_one`: the monodromy is not `1 ⊗ 1`.
* `Hopf.KleinFour.not_surjective_contractSnd_rMatrix`: the contraction of `R` itself is not
  surjective.
-/

open TensorProduct

namespace Hopf

namespace KleinFour

variable (k : Type*) [CommRing k]

/-- The generator `a = (-1, 1)` of the group algebra of `ℤˣ × ℤˣ`. -/
noncomputable def genA : MonoidAlgebra k (ℤˣ × ℤˣ) := MonoidAlgebra.of k (ℤˣ × ℤˣ) (-1, 1)

/-- The generator `b = (1, -1)` of the group algebra of `ℤˣ × ℤˣ`. -/
noncomputable def genB : MonoidAlgebra k (ℤˣ × ℤˣ) := MonoidAlgebra.of k (ℤˣ × ℤˣ) (1, -1)

/-- `a² = 1`. -/
theorem genA_mul_self : genA k * genA k = 1 := by
  rw [genA, ← map_mul, show (((-1, 1) : ℤˣ × ℤˣ) * (-1, 1)) = 1 from by decide, map_one]

/-- `b² = 1`. -/
theorem genB_mul_self : genB k * genB k = 1 := by
  rw [genB, ← map_mul, show (((1, -1) : ℤˣ × ℤˣ) * (1, -1)) = 1 from by decide, map_one]

/-- `a` is group-like. -/
theorem isGroupLikeElem_genA : IsGroupLikeElem k (genA k) :=
  MonoidAlgebra.isGroupLikeElem_of _

/-- `b` is group-like. -/
theorem isGroupLikeElem_genB : IsGroupLikeElem k (genB k) :=
  MonoidAlgebra.isGroupLikeElem_of _

/-- A sum over the group `ℤˣ` of order two. -/
theorem sum_units {M : Type*} [AddCommMonoid M] (F : ℤˣ → M) : ∑ x, F x = F 1 + F (-1) := by
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]

/-- A sum over the group `ℤˣ × ℤˣ` of order four. -/
theorem sum_units_prod {M : Type*} [AddCommMonoid M] (F : ℤˣ × ℤˣ → M) :
    ∑ x, F x = F (1, 1) + F (1, -1) + (F (-1, 1) + F (-1, -1)) := by
  rw [Fintype.sum_prod_type, sum_units, sum_units, sum_units]

/-- The four group elements in terms of the generators. -/
theorem of_one_one : MonoidAlgebra.of k (ℤˣ × ℤˣ) (1, 1) = 1 := map_one _

/-- The product `a b` is the group element `(-1, -1)`. -/
theorem of_neg_neg : MonoidAlgebra.of k (ℤˣ × ℤˣ) (-1, -1) = genA k * genB k := by
  rw [genA, genB, ← map_mul]; rfl

/-- The unnormalised idempotents `(1 + s₁ a) (1 + s₂ b)`, for signs `s₁`, `s₂`. -/
noncomputable def idem (s : ℤˣ × ℤˣ) : MonoidAlgebra k (ℤˣ × ℤˣ) :=
  (1 + ((s.1 : ℤˣ) : ℤ) • genA k) * (1 + ((s.2 : ℤˣ) : ℤ) • genB k)

/-- The linear map sending the group element `s` to `(1 + s₁ a) (1 + s₂ b)`. -/
noncomputable def fourier : MonoidAlgebra k (ℤˣ × ℤˣ) →ₗ[k] MonoidAlgebra k (ℤˣ × ℤˣ) :=
  (MonoidAlgebra.basis (ℤˣ × ℤˣ) k).constr k (idem k)

/-- The value of `fourier` on a group element. -/
theorem fourier_of (s : ℤˣ × ℤˣ) : fourier k (MonoidAlgebra.of k (ℤˣ × ℤˣ) s) = idem k s := by
  have := (MonoidAlgebra.basis (ℤˣ × ℤˣ) k).constr_basis k (idem k) s
  rwa [MonoidAlgebra.basis_apply] at this

/-- The value of `fourier` on `1`. -/
theorem fourier_one : fourier k 1 = (1 + genA k) * (1 + genB k) := by
  have h := fourier_of k (1, 1)
  rw [of_one_one] at h
  rw [h, idem]
  simp only [Units.val_one, one_zsmul]

/-- The value of `fourier` on `a`. -/
theorem fourier_genA : fourier k (genA k) = (1 - genA k) * (1 + genB k) := by
  rw [genA, fourier_of, idem]
  simp only [Units.val_one, Units.val_neg, one_zsmul, neg_zsmul, ← sub_eq_add_neg]
  rfl

/-- The value of `fourier` on `b`. -/
theorem fourier_genB : fourier k (genB k) = (1 + genA k) * (1 - genB k) := by
  rw [genB, fourier_of, idem]
  simp only [Units.val_one, Units.val_neg, one_zsmul, neg_zsmul, ← sub_eq_add_neg]
  rfl

/-- The value of `fourier` on `a b`. -/
theorem fourier_genA_mul_genB :
    fourier k (genA k * genB k) = (1 - genA k) * (1 - genB k) := by
  rw [← of_neg_neg, fourier_of, idem]
  simp only [Units.val_one, Units.val_neg, one_zsmul, neg_zsmul, ← sub_eq_add_neg]

/-- The map `fourier` squares to `4`. -/
theorem fourier_fourier (z : MonoidAlgebra k (ℤˣ × ℤˣ)) :
    fourier k (fourier k z) = (4 : k) • z := by
  have h : fourier k ∘ₗ fourier k = (4 : k) • LinearMap.id := by
    apply (MonoidAlgebra.basis (ℤˣ × ℤˣ) k).ext
    intro s
    have e1 : ∀ x y : MonoidAlgebra k (ℤˣ × ℤˣ), (1 + x) * (1 + y) = 1 + x + y + x * y := by
      intro x y; ring
    have e2 : ∀ x y : MonoidAlgebra k (ℤˣ × ℤˣ), (1 - x) * (1 + y) = 1 - x + y - x * y := by
      intro x y; ring
    have e3 : ∀ x y : MonoidAlgebra k (ℤˣ × ℤˣ), (1 + x) * (1 - y) = 1 + x - y - x * y := by
      intro x y; ring
    have e4 : ∀ x y : MonoidAlgebra k (ℤˣ × ℤˣ), (1 - x) * (1 - y) = 1 - x - y + x * y := by
      intro x y; ring
    obtain ⟨s₁, s₂⟩ := s
    have h4 : algebraMap k (MonoidAlgebra k (ℤˣ × ℤˣ)) 4 = 4 := map_ofNat _ 4
    rcases Int.units_eq_one_or s₁ with rfl | rfl <;> rcases Int.units_eq_one_or s₂ with rfl | rfl
    · rw [MonoidAlgebra.basis_apply, ← MonoidAlgebra.of_apply, of_one_one, LinearMap.comp_apply,
        fourier_one, e1, map_add, map_add, map_add, fourier_one, fourier_genA, fourier_genB,
        fourier_genA_mul_genB, LinearMap.smul_apply, LinearMap.id_apply, Algebra.smul_def, h4]
      ring
    · rw [MonoidAlgebra.basis_apply, ← MonoidAlgebra.of_apply, ← genB, LinearMap.comp_apply,
        fourier_genB, e3, map_sub, map_sub, map_add, fourier_one, fourier_genA, fourier_genB,
        fourier_genA_mul_genB, LinearMap.smul_apply, LinearMap.id_apply, Algebra.smul_def, h4]
      ring
    · rw [MonoidAlgebra.basis_apply, ← MonoidAlgebra.of_apply, ← genA, LinearMap.comp_apply,
        fourier_genA, e2, map_sub, map_add, map_sub, fourier_one, fourier_genA, fourier_genB,
        fourier_genA_mul_genB, LinearMap.smul_apply, LinearMap.id_apply, Algebra.smul_def, h4]
      ring
    · rw [MonoidAlgebra.basis_apply, ← MonoidAlgebra.of_apply, of_neg_neg, LinearMap.comp_apply,
        fourier_genA_mul_genB, e4, map_add, map_sub, map_sub, fourier_one, fourier_genA,
        fourier_genB, fourier_genA_mul_genB, LinearMap.smul_apply, LinearMap.id_apply,
        Algebra.smul_def, h4]
      ring
  exact LinearMap.congr_fun h z

variable [Invertible (2 : k)]

/-- `¼ fourier`, as a linear automorphism of the group algebra; its inverse is `fourier`. -/
noncomputable def fourierEquiv : MonoidAlgebra k (ℤˣ × ℤˣ) ≃ₗ[k] MonoidAlgebra k (ℤˣ × ℤˣ) :=
  LinearEquiv.ofLinearMap ((⅟2 * ⅟2 : k) • fourier k) (fourier k)
    (by
      ext z
      have h4 : (⅟2 * ⅟2 : k) * 4 = 1 := by
        rw [show (4 : k) = 2 * 2 by norm_num, mul_mul_mul_comm, invOf_mul_self, one_mul]
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, fourier_fourier, smul_smul, h4,
        one_smul, LinearMap.id_apply])
    (by
      ext z
      have h4 : (⅟2 * ⅟2 : k) * 4 = 1 := by
        rw [show (4 : k) = 2 * 2 by norm_num, mul_mul_mul_comm, invOf_mul_self, one_mul]
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, fourier_fourier,
        smul_smul, h4, one_smul, LinearMap.id_apply])

/-- The basis of normalised idempotents `¼ (1 + s₂ a) (1 + s₁ b)` of the group algebra of
`ℤˣ × ℤˣ`. -/
noncomputable def idemBasis : Module.Basis (ℤˣ × ℤˣ) k (MonoidAlgebra k (ℤˣ × ℤˣ)) :=
  ((MonoidAlgebra.basis (ℤˣ × ℤˣ) k).map (fourierEquiv k)).reindex (Equiv.prodComm ℤˣ ℤˣ)

/-- The elements of the basis of idempotents. -/
theorem idemBasis_apply (s : ℤˣ × ℤˣ) :
    idemBasis k s = (⅟2 * ⅟2 : k) • idem k (s.2, s.1) := by
  rw [idemBasis, Module.Basis.reindex_apply, Module.Basis.map_apply, MonoidAlgebra.basis_apply,
    ← MonoidAlgebra.of_apply]
  change (⅟2 * ⅟2 : k) • fourier k _ = _
  rw [fourier_of]
  rfl

/-- The monodromy `R₂₁ R` of the R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` of the double of
the group of order two. -/
theorem comm_rMatrix_mul_rMatrix :
    TensorProduct.comm k (MonoidAlgebra k (ℤˣ × ℤˣ)) (MonoidAlgebra k (ℤˣ × ℤˣ))
        (Bicharacter.rMatrix k (genA k) (genB k)) * Bicharacter.rMatrix k (genA k) (genB k) =
      (⅟2 * ⅟2 : k) • ((1 : MonoidAlgebra k (ℤˣ × ℤˣ)) ⊗ₜ[k] ((1 + genA k) * (1 + genB k)) +
        genB k ⊗ₜ[k] ((1 - genA k) * (1 + genB k)) +
        (genA k ⊗ₜ[k] ((1 + genA k) * (1 - genB k)) +
        (genA k * genB k) ⊗ₜ[k] ((1 - genA k) * (1 - genB k)))) := by
  have e : ∀ x y : MonoidAlgebra k (ℤˣ × ℤˣ), x ⊗ₜ[k] y =
      (Algebra.TensorProduct.includeLeft : _ →ₐ[k] MonoidAlgebra k (ℤˣ × ℤˣ) ⊗[k] _) x *
        (Algebra.TensorProduct.includeRight : _ →ₐ[k] MonoidAlgebra k (ℤˣ × ℤˣ) ⊗[k] _) y := by
    intro x y
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [Bicharacter.comm_rMatrix, Bicharacter.rMatrix, Bicharacter.rMatrix, smul_mul_smul_comm,
    Bicharacter.tensor, Bicharacter.tensor]
  simp only [e, map_mul, map_add, map_sub, map_one]
  congr 1
  ring

/-- The monodromy of the R-matrix of the double of the group of order two, as a sum
`∑ bₛ ⊗ b'ₛ` over two bases. -/
theorem comm_rMatrix_mul_rMatrix_eq_sum :
    TensorProduct.comm k (MonoidAlgebra k (ℤˣ × ℤˣ)) (MonoidAlgebra k (ℤˣ × ℤˣ))
        (Bicharacter.rMatrix k (genA k) (genB k)) * Bicharacter.rMatrix k (genA k) (genB k) =
      ∑ s, MonoidAlgebra.basis (ℤˣ × ℤˣ) k s ⊗ₜ[k] idemBasis k s := by
  rw [comm_rMatrix_mul_rMatrix, sum_units_prod]
  simp only [idemBasis_apply, MonoidAlgebra.basis_apply, ← MonoidAlgebra.of_apply, of_one_one,
    of_neg_neg, idem, tmul_smul, ← smul_add, Units.val_one, Units.val_neg, one_zsmul, neg_zsmul,
    ← sub_eq_add_neg]
  rfl

/-- The Drinfeld–Reshetikhin map of the R-matrix of the double of the group of order two is
bijective. -/
theorem bijective_contractSnd_comm_rMatrix_mul_rMatrix :
    Function.Bijective (contractSnd k
      (TensorProduct.comm k (MonoidAlgebra k (ℤˣ × ℤˣ)) (MonoidAlgebra k (ℤˣ × ℤˣ))
        (Bicharacter.rMatrix k (genA k) (genB k)) * Bicharacter.rMatrix k (genA k) (genB k))) := by
  rw [comm_rMatrix_mul_rMatrix_eq_sum]
  exact bijective_contractSnd_sum_basis _ _

/-- The R-matrix of the double of the group of order two is not unitary: `R₂₁ R ≠ 1`. -/
theorem comm_rMatrix_mul_rMatrix_ne_one [Nontrivial k] :
    TensorProduct.comm k (MonoidAlgebra k (ℤˣ × ℤˣ)) (MonoidAlgebra k (ℤˣ × ℤˣ))
        (Bicharacter.rMatrix k (genA k) (genB k)) * Bicharacter.rMatrix k (genA k) (genB k) ≠
      1 := by
  intro h
  have h' := congrArg (tensorChar (signChar k (MonoidHom.fst ℤˣ ℤˣ))
    (signChar k (MonoidHom.snd ℤˣ ℤˣ))) h
  rw [comm_rMatrix_mul_rMatrix] at h'
  simp only [genA, genB, map_smul, map_add, map_sub, map_mul, map_one, tensorChar_tmul,
    signChar_of, MonoidHom.coe_fst, MonoidHom.coe_snd, Units.val_one, Units.val_neg,
    Int.cast_one, Int.cast_neg, smul_eq_mul] at h'
  have h2 : (2 : k) = 0 := by
    have h4 : (⅟2 * ⅟2 : k) * 4 = 1 := by
      rw [show (4 : k) = 2 * 2 by norm_num, mul_mul_mul_comm, invOf_mul_self, one_mul]
    linear_combination (-1 : k) * h' - h4
  have : (1 : k) = 0 := by
    calc (1 : k) = ⅟2 * 2 := (invOf_mul_self (2 : k)).symm
      _ = 0 := by linear_combination (⅟2 : k) * h2
  exact one_ne_zero this

/-- The contraction `f ↦ (id ⊗ f)(R)` of the R-matrix of the double of the group of order two
itself, rather than of its monodromy, is not surjective. -/
theorem not_surjective_contractSnd_rMatrix [Nontrivial k] :
    ¬ Function.Surjective (contractSnd k (Bicharacter.rMatrix k (genA k) (genB k))) := by
  intro h
  obtain ⟨f, hf⟩ := h (genB k)
  have h' := congrArg ((MonoidAlgebra.basis (ℤˣ × ℤˣ) k).coord (1, -1)) hf
  simp only [Bicharacter.rMatrix, Bicharacter.tensor, map_smul, map_add, map_sub,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, contractSnd_tmul,
    smul_eq_mul] at h'
  have e1 : (MonoidAlgebra.basis (ℤˣ × ℤˣ) k).coord (1, -1)
      (1 : MonoidAlgebra k (ℤˣ × ℤˣ)) = 0 := by
    rw [← of_one_one, MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (by decide)]
  have e2 : (MonoidAlgebra.basis (ℤˣ × ℤˣ) k).coord (1, -1) (genA k) = 0 := by
    rw [genA, MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (by decide)]
  have e3 : (MonoidAlgebra.basis (ℤˣ × ℤˣ) k).coord (1, -1) (genB k) = 1 := by
    rw [genB, MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [e1, e2, e3] at h'
  simp at h'

end KleinFour

end Hopf
