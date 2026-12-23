/-
Algebra automorphisms of an endomorphism algebra and the projective linear group.
-/
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.Algebra.Central.End
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Automorphisms of `End K V` and the projective linear group

For a vector space `V` over a field `K`, conjugation gives a group homomorphism from the group
`V ≃ₗ[K] V` of linear automorphisms to the group of `K`-algebra automorphisms of `Module.End K V`.
By the Skolem–Noether theorem (in Mathlib for endomorphism algebras) it is surjective, and its
kernel consists of the scalars, which form the centre of `V ≃ₗ[K] V`.  Hence the automorphism
group of the algebra `Module.End K V` is the projective linear group of `V`.

This is the dictionary between a projective representation `G → PGL(V)` and its adjoint form
`G → Aut (End V)`.

## Main definitions and results

* `LinearEquiv.conjAlgAut`: conjugation as a homomorphism `(V ≃ₗ[K] V) →* (End K V ≃ₐ[K] End K V)`.
* `LinearEquiv.conjAlgAut_surjective`: every algebra automorphism of `End K V` is inner.
* `LinearEquiv.conjAlgAut_eq_one_iff`: conjugation by `T` is trivial iff `T` is a scalar.
* `LinearEquiv.mem_center_iff`: the centre of `V ≃ₗ[K] V` consists of the scalars.
* `LinearEquiv.quotientCenterEquivAlgAut`: `(V ≃ₗ[K] V) ⧸ centre ≃* (End K V ≃ₐ[K] End K V)`.
* `Matrix.GeneralLinearGroup.conjAlgAut`, `Matrix.ProjGenLinGroup.equivAlgAut`: the matrix form,
  `PGL(n, K) ≃* (Matrix n n K ≃ₐ[K] Matrix n n K)` with Mathlib's `Matrix.ProjGenLinGroup`.
-/

open Module

namespace LinearEquiv

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

/-- Conjugation by linear automorphisms, as a group homomorphism from the group of linear
automorphisms of `V` to the group of algebra automorphisms of `End K V`:
`T ↦ (f ↦ T ∘ f ∘ T⁻¹)`. -/
def conjAlgAut : (V ≃ₗ[K] V) →* (End K V ≃ₐ[K] End K V) where
  toFun T := T.conjAlgEquiv K
  map_one' := by
    ext f v
    rfl
  map_mul' S T := by
    ext f v
    rfl

variable {K V}

theorem conjAlgAut_apply (T : V ≃ₗ[K] V) (f : End K V) :
    conjAlgAut K V T f = T.toLinearMap ∘ₗ f ∘ₗ T.symm.toLinearMap := rfl

variable (K V) in
/-- Skolem–Noether for `End K V`: every algebra automorphism is conjugation by a linear
automorphism. -/
theorem conjAlgAut_surjective : Function.Surjective (conjAlgAut K V) :=
  LinearEquiv.conjAlgEquiv_surjective K V V

/-- Two linear automorphisms induce the same conjugation iff one is a scalar multiple of the
other. -/
theorem conjAlgAut_eq_iff {S T : V ≃ₗ[K] V} :
    conjAlgAut K V S = conjAlgAut K V T ↔ ∃ a : K, ∀ v, S v = a • T v := by
  change S.conjAlgEquiv K = T.conjAlgEquiv K ↔ _
  rw [LinearEquiv.conjAlgEquiv_ext_iff]
  simp [funext_iff]

/-- Conjugation by `T` is the identity automorphism iff `T` is a scalar. -/
theorem conjAlgAut_eq_one_iff {T : V ≃ₗ[K] V} :
    conjAlgAut K V T = 1 ↔ ∃ a : K, ∀ v, T v = a • v := by
  rw [← map_one (conjAlgAut K V), conjAlgAut_eq_iff]
  rfl

/-- A linear automorphism of a vector space that commutes with every linear automorphism is a
scalar.  The proof tests it against transvections. -/
theorem exists_eq_smul_of_mem_center {T : V ≃ₗ[K] V}
    (hT : T ∈ Subgroup.center (V ≃ₗ[K] V)) : ∃ a : K, ∀ v, T v = a • v := by
  have key : ∀ v, ¬ LinearIndependent K ![v, T v] := by
    intro v hv
    have hv0 : v ≠ 0 := by
      have := hv.ne_zero 0
      simpa using this
    have hTv : T v ∉ Submodule.span K {v} := by
      intro hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have h2 := (LinearIndependent.pair_iff.mp hv) c (-1) (by simp [hc])
      simpa using h2.2
    obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hTv
    have hfv : f v = 0 := hker (Submodule.mem_span_singleton_self v)
    have hcomm := Subgroup.mem_center_iff.mp hT (LinearEquiv.transvection hfv)
    have h3 := congrArg (fun S : V ≃ₗ[K] V => S v) hcomm
    simp only [mul_apply, transvection.apply, hfv, zero_smul, add_zero] at h3
    have h4 : f (T v) • v = 0 := by simpa using h3.symm
    rcases smul_eq_zero.mp h4 with h | h
    · exact hf h
    · exact hv0 h
  obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := T.toLinearMap) key
  exact ⟨a, fun v => by simpa using congrArg (fun g : V →ₗ[K] V => g v) ha⟩

/-- The centre of the group of linear automorphisms of a vector space consists of the scalars. -/
theorem mem_center_iff {T : V ≃ₗ[K] V} :
    T ∈ Subgroup.center (V ≃ₗ[K] V) ↔ ∃ a : K, ∀ v, T v = a • v := by
  refine ⟨exists_eq_smul_of_mem_center, ?_⟩
  rintro ⟨a, ha⟩
  rw [Subgroup.mem_center_iff]
  intro S
  ext v
  simp [ha]

variable (K V) in
/-- The kernel of the conjugation homomorphism is the centre of the group of linear
automorphisms. -/
theorem ker_conjAlgAut : (conjAlgAut K V).ker = Subgroup.center (V ≃ₗ[K] V) := by
  ext T
  rw [MonoidHom.mem_ker, conjAlgAut_eq_one_iff, mem_center_iff]

variable (K V) in
/-- The projective linear group of `V`, that is, linear automorphisms modulo the centre, is
isomorphic to the group of algebra automorphisms of `End K V`; the class of `T` is sent to
conjugation by `T`. -/
noncomputable def quotientCenterEquivAlgAut :
    (V ≃ₗ[K] V) ⧸ Subgroup.center (V ≃ₗ[K] V) ≃* (End K V ≃ₐ[K] End K V) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_conjAlgAut K V).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (conjAlgAut K V) (conjAlgAut_surjective K V))

@[simp]
theorem quotientCenterEquivAlgAut_mk (T : V ≃ₗ[K] V) :
    quotientCenterEquivAlgAut K V (QuotientGroup.mk T) = conjAlgAut K V T := rfl

end LinearEquiv

namespace Matrix.GeneralLinearGroup

variable (n K : Type*) [Fintype n] [DecidableEq n] [Field K]

/-- Conjugation by invertible matrices, as a group homomorphism from `GL n K` to the group of
algebra automorphisms of the matrix algebra: `g ↦ (M ↦ g M g⁻¹)`. -/
def conjAlgAut : GL n K →* (Matrix n n K ≃ₐ[K] Matrix n n K) where
  toFun g :=
    { toFun := fun M => (g : Matrix n n K) * M * ((g⁻¹ : GL n K) : Matrix n n K)
      invFun := fun M => ((g⁻¹ : GL n K) : Matrix n n K) * M * (g : Matrix n n K)
      left_inv := fun M => by
        simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
      right_inv := fun M => by
        simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
      map_mul' := fun M N => by
        simp only [mul_assoc, Units.inv_mul_cancel_left]
      map_add' := fun M N => by rw [mul_add, add_mul]
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
          Units.mul_inv] }
  map_one' := by
    ext M : 1
    simp
  map_mul' g h := by
    ext M : 1
    simp [mul_assoc]

variable {n K}

theorem conjAlgAut_apply (g : GL n K) (M : Matrix n n K) :
    conjAlgAut n K g M = (g : Matrix n n K) * M * ((g⁻¹ : GL n K) : Matrix n n K) := rfl

/-- Conjugation by `g` is trivial iff `g` is central in `GL n K` (that is, a scalar matrix). -/
theorem conjAlgAut_eq_one_iff {g : GL n K} :
    conjAlgAut n K g = 1 ↔ g ∈ Subgroup.center (GL n K) := by
  constructor
  · intro h
    rw [Subgroup.mem_center_iff]
    intro x
    have h1 := congrArg (fun φ : Matrix n n K ≃ₐ[K] Matrix n n K => φ (x : Matrix n n K)) h
    simp only [conjAlgAut_apply, AlgEquiv.one_apply] at h1
    ext : 1
    rw [Units.val_mul, Units.val_mul]
    calc (x : Matrix n n K) * g = (g : Matrix n n K) * x * ((g⁻¹ : GL n K) : Matrix n n K) * g := by
          rw [h1]
      _ = g * x := by rw [mul_assoc, Units.inv_mul, mul_one]
  · intro h
    obtain ⟨a, ha⟩ := mem_center_iff_val_mem_range_scalar.mp h
    ext M : 1
    rw [conjAlgAut_apply, AlgEquiv.one_apply, ← ha]
    have : Matrix.scalar n a * M = M * Matrix.scalar n a :=
      (Matrix.scalar_commute a (fun r => Commute.all a r) M).eq
    rw [this, mul_assoc, ha, Units.mul_inv, mul_one]

variable (n K) in
/-- The kernel of the conjugation homomorphism is the centre of `GL n K`. -/
theorem ker_conjAlgAut : (conjAlgAut n K).ker = Subgroup.center (GL n K) := by
  ext g
  rw [MonoidHom.mem_ker, conjAlgAut_eq_one_iff]

variable (n K) in
/-- Skolem–Noether for matrix algebras: every algebra automorphism of `Matrix n n K` is
conjugation by an invertible matrix. -/
theorem conjAlgAut_surjective : Function.Surjective (conjAlgAut n K) := by
  intro φ
  let e : End K (n → K) ≃ₐ[K] Matrix n n K := LinearMap.toMatrixAlgEquiv'
  obtain ⟨T, hT⟩ := LinearEquiv.conjAlgAut_surjective K (n → K) (AlgEquiv.autCongr e.symm φ)
  have h1 : e T.toLinearMap * e T.symm.toLinearMap = 1 := by
    rw [← map_mul, Module.End.mul_eq_comp]
    simp [Module.End.one_eq_id]
  have h2 : e T.symm.toLinearMap * e T.toLinearMap = 1 := by
    rw [← map_mul, Module.End.mul_eq_comp]
    simp [Module.End.one_eq_id]
  refine ⟨⟨e T.toLinearMap, e T.symm.toLinearMap, h1, h2⟩, ?_⟩
  ext M : 1
  have h3 := congrArg (fun ψ : End K (n → K) ≃ₐ[K] End K (n → K) => e (ψ (e.symm M))) hT
  simp only [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.symm_symm,
    AlgEquiv.apply_symm_apply] at h3
  rw [← h3, conjAlgAut_apply, LinearEquiv.conjAlgAut_apply, ← Module.End.mul_eq_comp,
    ← Module.End.mul_eq_comp, map_mul, map_mul, AlgEquiv.apply_symm_apply, mul_assoc]
  rfl

end Matrix.GeneralLinearGroup

namespace Matrix.ProjGenLinGroup

variable (n K : Type*) [Fintype n] [DecidableEq n] [Field K]

/-- The projective general linear group `PGL(n, K)` of Mathlib is isomorphic to the group of
algebra automorphisms of the matrix algebra; the class of `g` is sent to conjugation by `g`. -/
noncomputable def equivAlgAut :
    Matrix.ProjGenLinGroup n K ≃* (Matrix n n K ≃ₐ[K] Matrix n n K) :=
  (QuotientGroup.quotientMulEquivOfEq (GeneralLinearGroup.ker_conjAlgAut n K).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (GeneralLinearGroup.conjAlgAut n K)
      (GeneralLinearGroup.conjAlgAut_surjective n K))

variable {n K}

@[simp]
theorem equivAlgAut_mk (g : GL n K) :
    equivAlgAut n K (mk g) = GeneralLinearGroup.conjAlgAut n K g := rfl

end Matrix.ProjGenLinGroup
