import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Other.Proofs.Lemmas.Subfactor.StandardForm
import Canon.Subfactor.Factor

/-!
# A subfactor of the proofs as an inclusion of von Neumann algebras

The II₁ factors and subfactors of the proofs are algebras with a trace and no Hilbert space; the
official ones are von Neumann algebras on a Hilbert space.  A II₁ factor `M` of the proofs acts on
its Hilbert space `L²(M)` by left multiplications, and this turns `M` and every subfactor of it into
official factors of type II₁.

## Main definitions

* `Published2.Links.Subfactor.onL2 N`: the left multiplications by the elements of `N`.
* `Published2.Links.Subfactor.onL2Equiv M`: the isomorphism of `M` with its left multiplications.

## Main results

* `Published2.Links.Subfactor.isIIOneFactor_onL2`: they are official factors of type II₁.
* `Published2.Links.Subfactor.isTrace_onL2`: the trace of `M` is an official trace.
-/

open scoped ComplexOrder InnerProductSpace

universe u

namespace Published2.Links.Subfactor

open Canon.FiniteVonNeumannAlgebra Canon.Subfactor

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]
  (N : Canon.Subfactor M)

/-- The von Neumann algebra on `L²(M)` of the left multiplications by the elements of a subfactor
`N` of `M`.  For `N = M` it consists of all left multiplications. -/
noncomputable def onL2 : VonNeumannAlgebra (L2 M) where
  toStarSubalgebra := N.toStarSubalgebra.map leftMul
  centralizer_centralizer' := by
    refine Set.Subset.antisymm (fun T hT => ?_) Set.subset_centralizer_centralizer
    obtain ⟨m, rfl⟩ := exists_leftMul_eq (T := T) fun a => (hT _ fun _ ⟨x, _, hx⟩ =>
      hx ▸ leftMul_comp_rightMul x a).symm
    have h := congrArg (fun S : L2 M →L[ℂ] L2 M => S (toL2 1)) (hT N.jonesProjection
      fun _ ⟨x, hx, h⟩ => h ▸ (N.jonesProjection_mul_leftMul ⟨x, hx⟩).symm)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, jonesProjection_toL2_one, leftMul_toL2, mul_one,
      jonesProjection_toL2] at h
    exact ⟨m, toL2_injective h ▸ (N.condExp m).2, rfl⟩

variable {N}

/-- The elements of `onL2 N` are the left multiplications by the elements of `N`. -/
theorem mem_onL2_iff {T : L2 M →L[ℂ] L2 M} : T ∈ onL2 N ↔ ∃ x ∈ N, leftMul x = T :=
  Iff.rfl

/-- The left multiplication by an element of `M` lies in `onL2 N` exactly when the element lies in
`N`. -/
@[simp] theorem leftMul_mem_onL2_iff {x : M} : leftMul x ∈ onL2 N ↔ x ∈ N :=
  ⟨fun ⟨_, hy, h⟩ => leftMul_injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

/-- The subfactor becomes a subalgebra. -/
theorem onL2_le_self : onL2 N ≤ onL2 (self M) :=
  fun _ ⟨x, _, h⟩ => ⟨x, mem_self x, h⟩

variable (M) in
/-- The isomorphism of `M` with the von Neumann algebra of its left multiplications. -/
noncomputable def onL2Equiv : M ≃⋆ₐ[ℂ] (onL2 (self M)).toStarSubalgebra :=
  StarAlgEquiv.ofBijective (leftMul.codRestrict _ fun x => leftMul_mem_onL2_iff.2 (mem_self x))
    ⟨fun _ _ h => leftMul_injective (congrArg Subtype.val h),
      fun ⟨_, x, _, h⟩ => ⟨x, Subtype.ext h⟩⟩

/-- The isomorphism sends an element to its left multiplication. -/
@[simp] theorem coe_onL2Equiv (x : M) : (onL2Equiv M x : L2 M →L[ℂ] L2 M) = leftMul x := rfl

omit [Canon.IIOneFactor M] in
/-- The trace is the vector functional of the unit. -/
theorem tr_eq_inner (x : M) : tr x = ⟪toL2 1, leftMul x (toL2 1)⟫_ℂ := by
  rw [leftMul_toL2, inner_toL2, mul_one, star_one, one_mul]

/-- The trace of `M`, as the vector functional of the unit, is an official trace of the von Neumann
algebra of all left multiplications. -/
theorem isTrace_onL2 : (onL2 (self M)).IsTrace fun T => ⟪toL2 1, T (toL2 1)⟫_ℂ := by
  refine ⟨⟨Pi.single 0 (toL2 1), ?_, fun T _ => ?_⟩, ?_, fun S hS T hT => ?_, fun T hT h => ?_⟩
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn => by
      rw [Pi.single_eq_of_ne (by simpa using hn)]; simp
  · rw [tsum_eq_single 0 fun n hn => by rw [Pi.single_eq_of_ne hn, inner_zero_left],
      Pi.single_eq_same]
  · simp only [← map_one (leftMul (M := M)), ← tr_eq_inner, tr_one]
  · obtain ⟨x, -, rfl⟩ := mem_onL2_iff.1 hS
    obtain ⟨y, -, rfl⟩ := mem_onL2_iff.1 hT
    simp only [← map_mul, ← tr_eq_inner, tr_mul_comm x]
  · obtain ⟨x, -, rfl⟩ := mem_onL2_iff.1 hT
    simp only [← map_star, ← map_mul, ← tr_eq_inner] at h
    by_contra hne
    exact (tr_star_mul_self_pos x fun h0 => hne (by rw [h0, map_zero])).ne' h

variable (N) in
/-- The left multiplications by the elements of a subfactor are an official factor of type II₁. -/
theorem isIIOneFactor_onL2 : (onL2 N).IsIIOneFactor := by
  refine ⟨fun T hT hc => ?_, fun h => N.not_finiteDimensional' ?_, _,
    isTrace_onL2.of_le onL2_le_self⟩
  · obtain ⟨x, hx, rfl⟩ := mem_onL2_iff.1 hT
    have hx' : (⟨x, hx⟩ : N.toStarSubalgebra) ∈ Set.center N.toStarSubalgebra := by
      refine Semigroup.mem_center_iff.2 fun y => Subtype.ext (leftMul_injective ?_)
      have h := VonNeumannAlgebra.mem_commutant_iff.1 hc _ (leftMul_mem_onL2_iff.2 y.2)
      exact (map_mul leftMul _ _).trans (h.trans (map_mul leftMul _ _).symm)
    rw [N.center_eq'] at hx'
    obtain ⟨c, hc⟩ := hx'
    refine ⟨c, ?_⟩
    rw [← show algebraMap ℂ M c = x from congrArg Subtype.val hc, AlgHomClass.commutes,
      Algebra.algebraMap_eq_smul_one]
  · let f := (leftMul.comp N.toStarSubalgebra.subtype).codRestrict (onL2 N).toStarSubalgebra
      fun x => leftMul_mem_onL2_iff.2 x.2
    exact Module.Finite.of_injective f.toAlgHom.toLinearMap
      fun x y h => Subtype.ext (leftMul_injective (congrArg Subtype.val h))

end Published2.Links.Subfactor
