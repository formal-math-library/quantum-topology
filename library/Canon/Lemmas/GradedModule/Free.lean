/-
Free graded modules on finitely many generators of given degrees.
-/
import Canon.GradedModule.Basic
import Canon.Lemmas.GradedModule.Basic
import Canon.Lemmas.GradedModule.Internal
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Free graded modules on finitely many generators

For a graded ring `A`, a finite type `T` and a degree `d t` for each `t : T`, the module of all
functions `T → A` is graded: a function is homogeneous of degree `n` when its value at each `t`
is homogeneous of degree `n - d t`.  This is the free graded module on generators `t` of the
degrees `d t`; the generator of `t` is the function with the value `1` at `t` and `0` elsewhere.
A matrix with homogeneous entries of the right degrees gives a morphism between two such
modules.

## Main definitions

* `GradedModuleCatB.free 𝒜 d`: the free graded module on generators of the degrees `d t`.

## Main results

* `GradedModuleCatB.isInternal_freeDeg`: the homogeneous components form an internal direct sum.
* `GradedModuleCatB.vecMul_mem_freeDeg`: a matrix whose entry at `t`, `t'` is homogeneous of
  degree `d t - d' t'` preserves the degree.
-/

universe u w

open DirectSum

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℤ → σ) [GradedRing 𝒜] {T : Type} (d : T → ℤ)

/-- The functions `T → A` that are homogeneous of degree `n` for the degrees `d` of the
generators: those whose value at each `t` is homogeneous of degree `n - d t`. -/
def freeDeg (n : ℤ) : AddSubgroup (T → A) where
  carrier := {f | ∀ t, f t ∈ 𝒜 (n - d t)}
  add_mem' hf hg t := add_mem (hf t) (hg t)
  zero_mem' _ := zero_mem _
  neg_mem' hf t := neg_mem (hf t)

omit [GradedRing 𝒜] in
variable {𝒜 d} in
/-- A function is homogeneous of degree `n` exactly when its value at each generator `t` is
homogeneous of degree `n - d t`. -/
theorem mem_freeDeg {n : ℤ} {f : T → A} : f ∈ freeDeg 𝒜 d n ↔ ∀ t, f t ∈ 𝒜 (n - d t) :=
  Iff.rfl

omit [GradedRing 𝒜] in
/-- The function with the value `a` at `t` and zero elsewhere is homogeneous of degree
`i + d t` when `a` is homogeneous of degree `i`. -/
theorem single_mem_freeDeg [DecidableEq T] (t : T) {i : ℤ} {a : A} (ha : a ∈ 𝒜 i) :
    Pi.single t a ∈ freeDeg 𝒜 d (i + d t) := by
  intro t'
  by_cases h : t' = t
  · subst h
    rw [Pi.single_eq_same, add_sub_cancel_right]
    exact ha
  · rw [Pi.single_eq_of_ne h]
    exact zero_mem _

/-- The homogeneous components of the functions `T → A` on a finite type form an internal
direct sum. -/
theorem isInternal_freeDeg [Finite T] : IsInternal (freeDeg 𝒜 d) := by
  classical
  cases nonempty_fintype T
  rw [GradedModule.isInternal_addSubgroup_iff]
  constructor
  · intro n
    rw [disjoint_iff_inf_le]
    rintro f ⟨hf, hsup⟩
    let π : (T → A) →+ (T → A) :=
      AddMonoidHom.mk' (fun g t => GradedRing.proj 𝒜 (n - d t) (g t)) fun g g' => by
        funext t
        simp
    have hsame : π f = f := by
      funext t
      exact decompose_of_mem_same 𝒜 (hf t)
    have hker : (⨆ k, ⨆ (_ : k ≠ n), freeDeg 𝒜 d k) ≤ π.ker :=
      iSup₂_le fun k hk g hg => by
        rw [AddMonoidHom.mem_ker]
        funext t
        exact decompose_of_mem_ne 𝒜 (hg t) fun h => hk (by omega)
    have h0 : π f = 0 := hker hsup
    rw [hsame] at h0
    simp [h0]
  · rw [eq_top_iff]
    intro f _
    rw [← Finset.univ_sum_single f]
    refine sum_mem fun t _ => ?_
    rw [← sum_support_decompose 𝒜 (f t)]
    show AddMonoidHom.single (fun _ : T => A) t _ ∈ _
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    exact AddSubgroup.mem_iSup_of_mem (i + d t)
      (single_mem_freeDeg 𝒜 d t (SetLike.coe_mem _))

/-- The free graded module on the generators `t : T` of the degrees `d t`, for a finite type
`T`: the module of all functions `T → A`, a function being homogeneous of degree `n` when its
value at each `t` is homogeneous of degree `n - d t`.  The function with the value `1` at `t`
and `0` elsewhere is the generator of `t`; it is homogeneous of degree `d t`. -/
def free [Finite T] : GradedModuleCatB 𝒜 where
  carrier := T → A
  deg := freeDeg 𝒜 d
  isInternal := isInternal_freeDeg 𝒜 d
  smul_mem ha hm t := by
    have h := SetLike.mul_mem_graded ha (hm t)
    rwa [← add_sub_assoc] at h

variable {𝒜 d} in
/-- An element of the free graded module is homogeneous of degree `n` exactly when its value at
each generator `t` is homogeneous of degree `n - d t`. -/
theorem mem_free_deg [Finite T] {n : ℤ} {f : T → A} :
    f ∈ (free 𝒜 d).deg n ↔ ∀ t, f t ∈ 𝒜 (n - d t) :=
  Iff.rfl

end GradedModuleCatB

namespace GradedModuleCatB

variable {A : Type u} [CommRing A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℤ → σ) [GradedRing 𝒜] {T T' : Type} [Fintype T] (d : T → ℤ) (d' : T' → ℤ)

/-- A matrix whose entry at `t`, `t'` is homogeneous of degree `d t - d' t'` sends the functions
on `T` that are homogeneous of degree `n` to functions on `T'` that are homogeneous of degree
`n`. -/
theorem vecMul_mem_freeDeg {M : Matrix T T' A} (hM : ∀ t t', M t t' ∈ 𝒜 (d t - d' t')) {n : ℤ}
    {f : T → A} (hf : f ∈ freeDeg 𝒜 d n) : Matrix.vecMul f M ∈ freeDeg 𝒜 d' n := by
  intro t'
  refine sum_mem fun t _ => ?_
  have h := SetLike.mul_mem_graded (hf t) (hM t t')
  rwa [sub_add_sub_cancel] at h

end GradedModuleCatB
