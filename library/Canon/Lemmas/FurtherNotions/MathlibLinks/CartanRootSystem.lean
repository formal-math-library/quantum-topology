/-
The root system of a Cartan datum of finite type in the sense of Mathlib.
-/
import Canon.Lemmas.FurtherNotions.MathlibLinks.GeneratedRootPairing
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-!
# Cartan data of finite type and the root systems of Mathlib

The library attaches roots, coroots and a Weyl group to a Cartan datum `C`, in the coordinates of
the fundamental weights. For a datum of finite type they are those of a root system of Mathlib.

* `IsFiniteType.rootPairing`: the roots of `C` as a root pairing of Mathlib over any domain of
  characteristic zero; over a field it is a root system.
* `IsFiniteType.range_weylGroup_weightHom`: the Weyl group of Mathlib, as a group of automorphisms
  of the weight lattice, is `CartanDatum.weylGroup`.
* `IsFiniteType.isIrreducible_rootPairing_iff`: the root system is irreducible exactly when the
  datum is indecomposable.
* `exists_cartanDatum_equiv_rootPairing`: every finite reduced crystallographic root system over a
  field of characteristic zero is that of a Cartan datum of finite type.
-/

open Module Set QuantumGroup QuantumGroup.CartanDatum

namespace FurtherNotions

open FurtherNotions

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The pairing `∑ i, x i * y i` of the coordinate spaces is perfect. -/
instance isPerfPair_dotProductEquiv (R I : Type*) [CommRing R] [Fintype I] [DecidableEq I] :
    (dotProductEquiv R I).toLinearMap.IsPerfPair :=
  LinearMap.IsPerfPair.of_bijective _ (dotProductEquiv R I).bijective

/-- The pairings of the simple roots with the simple coroots, in coordinates. -/
theorem dotProductEquiv_simpleRoot_single (R : Type*) [CommRing R] (i j : I) :
    (dotProductEquiv R I).toLinearMap (fun k => (C.simpleRoot j k : R)) (Pi.single i 1) =
      C.cartan i j := by
  simp [simpleRoot]

section RootPairing

variable (R : Type*) [CommRing R] [IsDomain R] [CharZero R]

/-- The roots of a Cartan datum of finite type as a root pairing of Mathlib, with coefficients in
a domain `R` of characteristic zero. The weight space `I → R` has the coordinates in the
fundamental weights, the coweight space `I → R` those in the simple coroots, and a root is sent to
its weight and to the marks of its coroot. -/
noncomputable abbrev IsFiniteType.rootPairing (hC : C.IsFiniteType) :
    RootPairing C.roots R (I → R) (I → R) :=
  hC.rootPairingOf (dotProductEquiv R I).toLinearMap (dotProductEquiv_simpleRoot_single R)

variable {R} (hC : C.IsFiniteType)

/-- The roots of the root pairing are the weights of the roots of the datum. -/
theorem IsFiniteType.rootPairing_root_apply (β : C.roots) (i : I) :
    (hC.rootPairing R).root β i = C.toWeight β i := by
  rw [rootPairingOf_root, Finset.sum_apply, toWeight, Finset.sum_apply, Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Pi.smul_apply, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Int.cast_mul]

/-- The coroots of the root pairing, in the coordinates of the simple coroots. -/
theorem IsFiniteType.rootPairing_coroot_apply (β : C.roots) (i : I) :
    (hC.rootPairing R).coroot β i = C.corootPairing β (Pi.single i 1) := by
  rw [rootPairingOf_coroot, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Pi.smul_apply, Pi.single_eq_same, zsmul_one]
  · intro j _ hj
    rw [Pi.smul_apply, Pi.single_eq_of_ne hj.symm, smul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The pairing of a weight with the coroot of a root is `CartanDatum.corootPairing`. -/
theorem IsFiniteType.rootPairing_coroot'_intCast (β : C.roots) (x : I → ℤ) :
    (hC.rootPairing R).coroot' β (fun i => (x i : R)) = C.corootPairing β x := by
  change ∑ i, (x i : R) * (hC.rootPairing R).coroot β i = _
  simp_rw [rootPairing_coroot_apply]
  rw [corootPairing_eq_sum_of_mem_roots C β.2 x]
  push_cast
  rfl

end RootPairing

/-- The reflections of the root datum over the integers are those of the Cartan datum:
`x ↦ x - ⟨x, β^∨⟩ β`. -/
theorem IsFiniteType.rootPairing_reflection_apply (hC : C.IsFiniteType) (β : C.roots)
    (x : I → ℤ) : (hC.rootPairing ℤ).reflection β x =
      x - C.corootPairing β x • C.toWeight β := by
  have h := hC.rootPairing_coroot'_intCast (R := ℤ) β x
  simp only [Int.cast_id] at h
  rw [RootPairing.reflection_apply, h]
  funext i
  rw [Pi.sub_apply, Pi.smul_apply, rootPairing_root_apply]
  rfl

/-- **The Weyl group.** The Weyl group of a Cartan datum of finite type is the Weyl group of its
root datum in the sense of Mathlib, acting on the weight lattice. -/
theorem IsFiniteType.range_weylGroup_weightHom (hC : C.IsFiniteType) :
    ((RootPairing.Equiv.weightHom (hC.rootPairing ℤ)).domRestrict
      (hC.rootPairing ℤ).weylGroup).range = C.weylGroup := by
  have : Finite C.roots := hC.finite_roots
  have hs (i : I) : (hC.rootPairing ℤ).reflection (C.simpleIndex i) = C.weightReflection i :=
    LinearEquiv.ext fun x => by
      rw [rootPairing_reflection_apply, coe_simpleIndex, corootPairing_single_left,
        toWeight_single]
      rfl
  rw [RootPairing.range_weylGroup_weightHom]
  apply le_antisymm
  · refine (Subgroup.closure_le _).2 ?_
    rintro - ⟨β, rfl⟩
    refine (hC.baseOf _ (dotProductEquiv_simpleRoot_single ℤ)).induction_reflect β
      (p := fun β => (hC.rootPairing ℤ).reflection β ∈ C.weylGroup) ?_ ?_ ?_
    · intro β h
      rw [RootPairing.reflection_reflectionPerm]
      exact mul_mem (mul_mem h h) h
    · intro β h
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 h
      rw [hs]
      exact C.weightReflection_mem_weylGroup i
    · intro β γ h hγ
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hγ
      rw [RootPairing.reflection_reflectionPerm, hs]
      exact mul_mem (mul_mem (C.weightReflection_mem_weylGroup i) h)
        (C.weightReflection_mem_weylGroup i)
  · refine (Subgroup.closure_le _).2 ?_
    rintro s ⟨i, hi⟩
    refine Subgroup.subset_closure ⟨C.simpleIndex i, ?_⟩
    rw [hs]
    exact LinearEquiv.ext fun x => (hi x).symm

section Field

variable {K : Type*} [Field K] [CharZero K] (hC : C.IsFiniteType)

/-- The weights of the simple roots are linearly independent. -/
theorem IsFiniteType.linearIndependent_root_simpleIndex :
    LinearIndependent K fun i => (hC.rootPairing K).root (C.simpleIndex i) := by
  simp_rw [rootPairingOf_root_simpleIndex]
  exact hC.linearIndependent_simpleRoots _ (dotProductEquiv_simpleRoot_single K)

/-- The weights of the simple roots span the weight space. -/
theorem IsFiniteType.span_root_simpleIndex :
    Submodule.span K (range fun i => (hC.rootPairing K).root (C.simpleIndex i)) = ⊤ :=
  hC.linearIndependent_root_simpleIndex.span_eq_top_of_card_eq_finrank' (by simp)

/-- Over a field, the root pairing of a Cartan datum of finite type is a root system. -/
instance IsFiniteType.isRootSystem_rootPairing : (hC.rootPairing K).IsRootSystem where
  span_root_eq_top := top_le_iff.1 (hC.span_root_simpleIndex.ge.trans
    (Submodule.span_mono (range_subset_iff.2 fun i => mem_range_self (C.simpleIndex i))))
  span_coroot_eq_top := by
    refine top_le_iff.1 ((Pi.basisFun K I).span_eq.ge.trans (Submodule.span_mono ?_))
    rintro - ⟨i, rfl⟩
    exact ⟨C.simpleIndex i, by rw [rootPairingOf_coroot_simpleIndex, Pi.basisFun_apply]⟩

/-- The pairing of a weight with a simple coroot is its coordinate. -/
theorem IsFiniteType.rootPairing_coroot'_simpleIndex (i : I) (x : I → K) :
    (hC.rootPairing K).coroot' (C.simpleIndex i) x = x i := by
  change ∑ j, x j * (hC.rootPairing K).coroot (C.simpleIndex i) j = x i
  rw [rootPairingOf_coroot_simpleIndex]
  simp [Pi.single_apply]

/-- **Irreducible root systems.** A Cartan datum of finite type is indecomposable exactly when its
root system is irreducible. -/
theorem IsFiniteType.isIrreducible_rootPairing_iff :
    (hC.rootPairing K).IsIrreducible ↔ C.IsIndecomposable := by
  have : Finite C.roots := hC.finite_roots
  have hp (i j : I) : (hC.rootPairing K).coroot' (C.simpleIndex j)
      ((hC.rootPairing K).root (C.simpleIndex i)) = C.cartan j i := by
    rw [rootPairing_coroot'_simpleIndex, rootPairing_root_apply, coe_simpleIndex,
      toWeight_single]
    rfl
  constructor
  · intro h
    have hI : Nonempty I := by
      by_contra hI
      rw [not_nonempty_iff] at hI
      exact not_subsingleton_iff_nontrivial.2 h.nontrivial inferInstance
    refine ⟨hI, fun S hS h0 => Finset.eq_univ_of_forall fun j => ?_⟩
    let q := Submodule.span K
      ((fun i => (hC.rootPairing K).root (C.simpleIndex i)) '' (S : Set I))
    have hq : ∀ β, q ∈ Module.End.invtSubmodule ((hC.rootPairing K).reflection β) := by
      refine ((hC.baseOf _
        (dotProductEquiv_simpleRoot_single K)).forall_mem_support_invtSubmodule_iff q).1
        fun β hβ => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hβ
      rw [Module.End.mem_invtSubmodule, Submodule.span_le]
      rintro - ⟨i, hi, rfl⟩
      change (hC.rootPairing K).reflection (C.simpleIndex j)
        ((hC.rootPairing K).root (C.simpleIndex i)) ∈ q
      rw [RootPairing.reflection_apply, hp]
      refine sub_mem (Submodule.subset_span ⟨i, hi, rfl⟩) ?_
      by_cases hj : j ∈ S
      · exact q.smul_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      · rw [(C.cartan_eq_zero_iff i j).1 (h0 i hi j hj), Int.cast_zero, zero_smul]
        exact q.zero_mem
    obtain ⟨i, hi⟩ := hS
    have hi' : (hC.rootPairing K).root (C.simpleIndex i) ∈ q := Submodule.subset_span ⟨i, hi, rfl⟩
    have hqt : q = ⊤ := h.eq_top_of_invtSubmodule_reflection q hq fun h1 => by
      rw [h1, Submodule.mem_bot] at hi'
      exact (hC.rootPairing K).ne_zero _ hi'
    by_contra hj
    exact hC.linearIndependent_root_simpleIndex.notMem_span_image (R := K) hj
      (hqt.ge Submodule.mem_top)
  · intro h
    have := h.1
    refine RootPairing.IsIrreducible.mk' _ fun q hq hq0 => ?_
    have hker (j : I) (hj : (hC.rootPairing K).root (C.simpleIndex j) ∉ q) (x : I → K)
        (hx : x ∈ q) : x j = 0 := by
      have h1 := (Submodule.mem_invtSubmodule_reflection_iff
        ((hC.rootPairing K).flip.root_coroot_two (C.simpleIndex j))
        (Submodule.disjoint_span_singleton_of_notMem hj)).1 (hq (C.simpleIndex j)) hx
      exact (hC.rootPairing_coroot'_simpleIndex j x).symm.trans h1
    classical
    let S : Finset I := {i | (hC.rootPairing K).root (C.simpleIndex i) ∈ q}
    have hS : S = Finset.univ := by
      refine h.2 S ?_ fun i hi j hj => ?_
      · by_contra hS
        rw [Finset.not_nonempty_iff_eq_empty] at hS
        refine hq0 ((Submodule.eq_bot_iff _).2 fun x hx => funext fun j =>
          hker j (fun hj => ?_) x hx)
        have : j ∈ S := by simpa [S] using hj
        simp [hS] at this
      · have hi' : (hC.rootPairing K).root (C.simpleIndex i) ∈ q := by simpa [S] using hi
        have hj' : (hC.rootPairing K).root (C.simpleIndex j) ∉ q := by simpa [S] using hj
        have h1 := (hp i j).symm.trans ((hC.rootPairing_coroot'_simpleIndex j _).trans
          (hker j hj' _ hi'))
        exact (C.cartan_eq_zero_iff i j).2 (Int.cast_eq_zero.1 h1)
    rw [eq_top_iff, ← hC.span_root_simpleIndex, Submodule.span_le]
    rintro - ⟨i, rfl⟩
    have : i ∈ S := hS ▸ Finset.mem_univ i
    simpa [S] using this

/-- **All root systems arise.** For a finite reduced crystallographic root system `P` over a field
of characteristic zero with a base `b` there is a Cartan datum of finite type, indexed by `b`, with
the Cartan matrix of `b`, transposed, and the root system of this datum is isomorphic to `P`. -/
theorem exists_cartanDatum_equiv_rootPairing {ι M N : Type*} [Finite ι] [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] [DecidableEq ι] (b : P.Base) :
    ∃ (C : CartanDatum b.support) (hC : C.IsFiniteType), C.cartan = b.cartanMatrix.transpose ∧
      Nonempty (P.Equiv (hC.rootPairing K)) := by
  obtain ⟨C, hC, h⟩ := exists_cartan_eq_transpose_cartanMatrix b
  have : Finite C.roots := hC.finite_roots
  refine ⟨C, hC, h, ⟨b.equivOfCartanMatrixEq
    (hC.baseOf _ (dotProductEquiv_simpleRoot_single K)) (hC.supportEquiv _ _) fun i j => ?_⟩⟩
  rw [hC.cartanMatrix_baseOf _ (dotProductEquiv_simpleRoot_single K), h, Matrix.transpose_apply]

end Field

end QuantumGroup.CartanDatum

end FurtherNotions
