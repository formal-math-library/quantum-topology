import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Union
import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Vacuum
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating

/-!
# The dimension of Fock spaces

## Main results

* `FurtherNotions.Fock.two_pow_le_finrank`: the dimension of the Fock space is at least `2 ^ n`, where
  `n` is the dimension of the functionals of boundary values.
-/

noncomputable section

namespace FurtherNotions

open CliffordAlgebra (contractLeft involute)
open ExteriorAlgebra (ιMulti)
open Module (Dual finrank Basis)

variable {K : Type*} [Field K] {V P : Type*} [AddCommGroup V] [Module K V] [AddCommGroup P]
  [Module K P] {Q : QuadraticForm K V}

instance [FiniteDimensional K P] : FiniteDimensional K (ExteriorAlgebra K P) :=
  (Module.finBasis K P).ExteriorAlgebra.finiteDimensional_of_finite

theorem finrank_exteriorAlgebra [FiniteDimensional K P] :
    finrank K (ExteriorAlgebra K P) = 2 ^ finrank K P := by
  rw [Module.finrank_eq_card_basis (Module.finBasis K P).ExteriorAlgebra]
  simp

instance [FiniteDimensional K P] (D : Filling Q P) : FiniteDimensional K (Fock D) :=
  Module.Finite.of_surjective (Fock.mk D) (Fock.mk_surjective D)

/-- Contraction with a functional lowers the degree. -/
theorem contractLeft_mem_pow (d : Dual K P) {k : ℕ} {x : ExteriorAlgebra K P}
    (hx : x ∈ LinearMap.range (ExteriorAlgebra.ι K : P →ₗ[K] _) ^ (k + 1)) :
    contractLeft d x ∈ LinearMap.range (ExteriorAlgebra.ι K : P →ₗ[K] _) ^ k := by
  refine pow_induction (C := fun k x => k.casesOn (contractLeft d x = 0) fun j =>
    contractLeft d x ∈ LinearMap.range (ExteriorAlgebra.ι K : P →ₗ[K] _) ^ j)
    (fun r => CliffordAlgebra.contractLeft_algebraMap _ _ r) (fun k x y h h' => ?_)
    (fun k m x hx h => ?_) hx
  · obtain _ | k := k
    · exact (map_add _ _ _).trans ((congrArg₂ _ h h').trans (add_zero 0))
    · exact (map_add (contractLeft d) x y).symm ▸ add_mem h h'
  · have e : contractLeft d (ExteriorAlgebra.ι K m * x) =
        d m • x - ExteriorAlgebra.ι K m * contractLeft d x :=
      CliffordAlgebra.contractLeft_ι_mul _ _ x
    refine e ▸ sub_mem (Submodule.smul_mem _ _ hx) ?_
    obtain _ | k := k
    · rw [show contractLeft d x = 0 from h, mul_zero]
      exact zero_mem _
    · exact ι_mul_mem_pow m h

/-- The integral on an exterior algebra: a functional that vanishes on contractions. -/
theorem exists_integral [FiniteDimensional K P] : ∃ φ : ExteriorAlgebra K P →ₗ[K] K, φ ≠ 0 ∧
    ∀ (d : Dual K P) x, φ (contractLeft d x) = 0 := by
  let b := Module.finBasis K P
  let F (i : ℕ) : P [⋀^Fin i]→ₗ[K] K := if h : i = finrank K P then h ▸ b.det else 0
  let φ := ExteriorAlgebra.liftAlternating F
  have hF : F (finrank K P) = b.det := dif_pos rfl
  refine ⟨φ, fun h => ?_, fun d x => ?_⟩
  · have e := ExteriorAlgebra.liftAlternating_apply_ιMulti F b
    rw [hF, b.det_self] at e
    exact zero_ne_one ((LinearMap.congr_fun h (ιMulti K _ b)).symm.trans e)
  have key (j : ℕ) : LinearMap.range (ExteriorAlgebra.ι K : P →ₗ[K] _) ^ j ≤
      LinearMap.ker (φ ∘ₗ contractLeft d) := by
    refine pow_le_of_ιMulti_mem fun f => LinearMap.mem_ker.2 ?_
    obtain _ | j := j
    · rw [ExteriorAlgebra.ιMulti_zero_apply]
      exact (congrArg φ (CliffordAlgebra.contractLeft_one _ _)).trans (map_zero φ)
    by_cases hj : j = finrank K P
    · refine ((φ ∘ₗ contractLeft d).compAlternatingMap (ιMulti K (j + 1))).map_linearDependent f
        fun hf => ?_
      have := hf.fintype_card_le_finrank
      rw [Fintype.card_fin, ← hj] at this
      exact absurd this (Nat.not_succ_le_self j)
    · have h : LinearMap.range (ExteriorAlgebra.ι K : P →ₗ[K] _) ^ j ≤ LinearMap.ker φ :=
        pow_le_of_ιMulti_mem fun f => (ExteriorAlgebra.liftAlternating_apply_ιMulti F f).trans
          (DFunLike.congr_fun (dif_neg hj : F j = 0) f)
      exact h (contractLeft_mem_pow d (ιMulti_mem_pow f))
  exact iSup_le key ((CliffordAlgebra.iSup_ι_range_eq_top _).ge (Submodule.mem_top (x := x)))

namespace Filling

variable (D : Filling Q P)

/-- The spinors that are determined by boundary values. -/
def ofRange : Filling Q (LinearMap.range D.pair) where
  pair := D.pair.rangeRestrict
  extend := (LinearMap.range D.pair).subtype.dualMap ∘ₗ D.extend
  extend_pair := D.extend_pair
  pair_eq_zero v h := Subtype.ext (D.pair_eq_zero v fun w hw => h w (Subtype.ext hw))

/-- Spinors on a closed manifold. -/
def closed (C : Type*) [AddCommGroup C] [Module K C] :
    Filling (0 : QuadraticForm K PUnit.{1}) C where
  pair := 0
  extend := 0
  extend_pair _ := rfl
  pair_eq_zero _ _ := rfl

end Filling

theorem Fock.finrank_ofRange [FiniteDimensional K P] (D : Filling Q P) :
    finrank K (Fock D.ofRange) = 2 ^ finrank K (LinearMap.range D.pair) := by
  rw [← finrank_exteriorAlgebra]
  refine (LinearEquiv.ofBijective (mk D.ofRange)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, mk_surjective _⟩).finrank_eq.symm
  have h : contractions (LinearMap.range D.ofRange.pair) ≤ ⊥ := contractions_le fun d hd x => by
    obtain rfl : d = 0 := LinearMap.ext fun ⟨_, v, rfl⟩ => hd _ ⟨v, rfl⟩
    rw [map_zero, LinearMap.zero_apply]
    exact zero_mem _
  exact h (mk_eq_zero.1 hx)

theorem Fock.finrank_closed_pos (C : Type*) [AddCommGroup C] [Module K C] [FiniteDimensional K C] :
    0 < finrank K (Fock (Filling.closed (K := K) C)) := by
  obtain ⟨φ, hφ, h⟩ := exists_integral (K := K) (P := C)
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hφ
  have : Nontrivial (Fock (Filling.closed (K := K) C)) := ⟨mk _ x, 0, fun e => hx ?_⟩
  · exact Module.finrank_pos
  · exact (lift_mk _ φ (fun d _ x => h d x) x).symm.trans ((congrArg _ e).trans (map_zero _))

/-- The Fock space is at least as large as the exterior algebra of the functionals of boundary
values. -/
theorem Fock.two_pow_le_finrank [FiniteDimensional K P] (D : Filling Q P) :
    2 ^ finrank K (LinearMap.range D.pair) ≤ finrank K (Fock D) := by
  obtain ⟨C, hC⟩ := (LinearMap.range D.pair).exists_isCompl
  let f : Reduction D (D.ofRange.prod (Filling.closed C)) := .ofEquiv
    (LinearEquiv.prodUnique (R := K) (M := V) (M₂ := PUnit)).symm
    (Submodule.prodEquivOfIsCompl _ C hC).symm (fun v => (add_zero (Q v)).symm)
    fun v => Submodule.prodEquivOfIsCompl_symm_apply_left _ C hC ⟨D.pair v, v, rfl⟩
  have h := LinearMap.finrank_le_finrank_of_surjective f.map_surjective
  rw [← (LinearEquiv.ofBijective _ (bijective_wedge D.ofRange (Filling.closed C))).finrank_eq,
    Module.finrank_tensorProduct, finrank_ofRange] at h
  exact (Nat.le_mul_of_pos_right _ (finrank_closed_pos C)).trans h

end FurtherNotions

end
