/-
The homology of a graded differential module is the direct sum of the homologies of its pieces.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.StdBasis

/-!
# The total homology of a graded differential module

Let `d` be an endomorphism of a module `M` that is the direct sum of submodules `P i`, `i : ℤ`,
with `d (P i) ≤ P (i + 1)`.  The homology in degree `i` is the module of the elements of `P i`
killed by `d`, modulo the images under `d` of the elements of `P (i - 1)`; the total homology is
`ker d / im d`, written `LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)`.

## Main results

* `ModuleComplex.piecesTotalEquiv`: the direct sum of the homologies in all degrees is linearly
  equivalent to the total homology.
-/

open DirectSum

namespace FurtherProofs.RationalSurgery.ModuleComplex

section Total

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (d : M →ₗ[R] M) (P : ℤ → Submodule R M)

/-- The map from the homology in one degree to the total homology induced by the inclusion of
the cycles of that degree into all cycles. -/
def pieceToTotal (i : ℤ) :
    (↥(LinearMap.ker d ⊓ P i) ⧸
        ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype) →ₗ[R]
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
  Submodule.mapQ _ _ (Submodule.inclusion inf_le_left) (by
    rintro z ⟨w, -, hw⟩
    exact ⟨w, hw⟩)

/-- The map from the homology in degree `i` to the total homology sends the class of a cycle to
its class. -/
theorem pieceToTotal_mk (i : ℤ) (z : ↥(LinearMap.ker d ⊓ P i)) :
    pieceToTotal d P i (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(z : M), (Submodule.mem_inf.1 z.2).1⟩ :=
  rfl

/-- The map from the direct sum of the homologies in all degrees to the total homology. -/
def piecesToTotal :
    (⨁ i : ℤ, (↥(LinearMap.ker d ⊓ P i) ⧸
        ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype)) →ₗ[R]
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
  DirectSum.toModule R ℤ _ (pieceToTotal d P)

/-- The map from the direct sum sends the class of a cycle of degree `i`, placed in the summand
`i`, to its class in the total homology. -/
theorem piecesToTotal_lof (i : ℤ) (z : ↥(LinearMap.ker d ⊓ P i)) :
    piecesToTotal d P (DirectSum.lof R ℤ _ i (Submodule.Quotient.mk z)) =
      Submodule.Quotient.mk ⟨(z : M), (Submodule.mem_inf.1 z.2).1⟩ := by
  unfold piecesToTotal
  rw [DirectSum.toModule_lof, pieceToTotal_mk]

section Decomposition

variable [Decomposition P]

/-- The component of an element in one degree, as a linear endomorphism. -/
def component (i : ℤ) : M →ₗ[R] M :=
  (P i).subtype ∘ₗ DirectSum.component R ℤ (fun i => ↥(P i)) i ∘ₗ
    (decomposeLinearEquiv P).toLinearMap

/-- The component in degree `i` is the `i`-th coordinate of the decomposition. -/
theorem component_apply (i : ℤ) (x : M) : component P i x = (decompose P x i : M) := rfl

/-- The component in degree `i` lies in `P i`. -/
theorem component_mem (i : ℤ) (x : M) : component P i x ∈ P i := (decompose P x i).2

/-- The component in degree `i` of an element of `P i` is the element. -/
theorem component_of_mem {i : ℤ} {x : M} (hx : x ∈ P i) : component P i x = x :=
  decompose_of_mem_same P hx

/-- The component in another degree of an element of `P i` is zero. -/
theorem component_of_mem_ne {i j : ℤ} {x : M} (hx : x ∈ P i) (hij : i ≠ j) : component P j x = 0 :=
  decompose_of_mem_ne P hx hij

/-- Every element is the sum of its components over a finite set of degrees, outside of which
the components vanish. -/
theorem exists_sum_component (x : M) :
    ∃ s : Finset ℤ, ∑ i ∈ s, component P i x = x ∧ ∀ i, i ∉ s → component P i x = 0 := by
  classical
  refine ⟨(decompose P x).support, sum_support_decompose P x, fun i hi => ?_⟩
  rw [component_apply, DFinsupp.notMem_support_iff.1 hi]
  rfl

variable {d P}

variable (hd : ∀ i, ∀ x ∈ P i, d x ∈ P (i + 1))

include hd in
/-- An endomorphism that raises the degree by one sends the component in degree `i` to the
component in degree `i + 1` of the image. -/
theorem component_succ_apply (w : M) (i : ℤ) : component P (i + 1) (d w) = d (component P i w) := by
  induction w using Decomposition.inductionOn P with
  | zero => simp
  | @homogeneous j m =>
    by_cases hij : j = i
    · subst hij
      rw [component_of_mem P m.2, component_of_mem P (hd j m m.2)]
    · rw [component_of_mem_ne P m.2 hij, map_zero,
        component_of_mem_ne P (hd j m m.2) (fun h => hij (by omega))]
  | add m m' ih ih' => rw [map_add, map_add, map_add, map_add, ih, ih']

include hd in
/-- The components of a cycle are cycles. -/
theorem component_mem_ker {z : M} (hz : d z = 0) (i : ℤ) : d (component P i z) = 0 := by
  rw [← component_succ_apply hd, hz, map_zero]

/-- The class in degree `i` of the component of a cycle. -/
def componentClass (z : LinearMap.ker d) (i : ℤ) :
    ↥(LinearMap.ker d ⊓ P i) ⧸ ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype :=
  Submodule.Quotient.mk ⟨component P i z, Submodule.mem_inf.2
    ⟨LinearMap.mem_ker.2 (component_mem_ker hd (LinearMap.mem_ker.1 z.2) i), component_mem P i z⟩⟩

include hd in
/-- The class of a cycle is the image of the family of the classes of its components. -/
theorem piecesToTotal_sum_lof_componentClass (z : LinearMap.ker d) (s : Finset ℤ)
    (hs : ∑ i ∈ s, component P i (z : M) = z) :
    piecesToTotal d P (∑ i ∈ s, DirectSum.lof R ℤ _ i (componentClass hd z i)) =
      Submodule.Quotient.mk z := by
  rw [map_sum]
  have h1 : ∀ i ∈ s, piecesToTotal d P (DirectSum.lof R ℤ _ i (componentClass hd z i)) =
      Submodule.mkQ _ (⟨component P i z, LinearMap.mem_ker.2
        (component_mem_ker hd (LinearMap.mem_ker.1 z.2) i)⟩ : LinearMap.ker d) :=
    fun i _ => piecesToTotal_lof d P i _
  have h2 : (∑ i ∈ s, (⟨component P i z, LinearMap.mem_ker.2
      (component_mem_ker hd (LinearMap.mem_ker.1 z.2) i)⟩ : LinearMap.ker d)) = z := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hs
  rw [Finset.sum_congr rfl h1, ← map_sum, h2]
  rfl

include hd in
/-- Every class of the total homology comes from the direct sum of the homologies in all
degrees. -/
theorem piecesToTotal_surjective : Function.Surjective (piecesToTotal d P) := by
  intro x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨s, hs, -⟩ := exists_sum_component P (z : M)
  exact ⟨_, piecesToTotal_sum_lof_componentClass hd z s hs⟩

include hd in
/-- A family of classes whose sum vanishes in the total homology is zero: the components of a
bounding element bound the components. -/
theorem piecesToTotal_injective : Function.Injective (piecesToTotal d P) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  -- representatives of the components
  have hrep : ∀ i, ∃ z : ↥(LinearMap.ker d ⊓ P i), Submodule.Quotient.mk z = x i := fun i =>
    Submodule.Quotient.mk_surjective _ (x i)
  choose rep hrep using hrep
  have hxsum : x = ∑ i ∈ x.support, DirectSum.lof R ℤ _ i (Submodule.Quotient.mk (rep i)) := by
    conv_lhs => rw [← DirectSum.sum_support_of x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrep, DirectSum.lof_eq_of]
  rw [hxsum, map_sum] at hx
  have h1 : ∀ i ∈ x.support,
      piecesToTotal d P (DirectSum.lof R ℤ _ i (Submodule.Quotient.mk (rep i))) =
      Submodule.mkQ _ (⟨(rep i : M), (Submodule.mem_inf.1 (rep i).2).1⟩ : LinearMap.ker d) :=
    fun i _ => piecesToTotal_lof d P i _
  rw [Finset.sum_congr rfl h1, ← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨w, hw⟩ := hx
  replace hw : d w = ∑ i ∈ x.support, (rep i : M) := by
    rw [hw, Submodule.subtype_apply, Submodule.coe_sum]
  -- compare the components
  ext j
  rw [DirectSum.zero_apply]
  by_cases hj : j ∈ x.support
  · rw [← hrep j, Submodule.Quotient.mk_eq_zero]
    refine ⟨component P (j - 1) w, component_mem P _ w, ?_⟩
    have h2 := congrArg (component P j) hw
    rw [map_sum, Finset.sum_eq_single j] at h2
    · rw [component_of_mem P (Submodule.mem_inf.1 (rep j).2).2] at h2
      have h3 := component_succ_apply hd w (j - 1)
      rw [sub_add_cancel] at h3
      rw [← h3]
      exact h2
    · intro i _ hij
      exact component_of_mem_ne P (Submodule.mem_inf.1 (rep i).2).2 hij
    · intro h
      exact absurd hj h
  · exact DFinsupp.notMem_support_iff.1 hj

/-- **The total homology is the direct sum of the homologies in each degree.**  Let `d` be an
endomorphism of a module that is the direct sum of submodules `P i`, `i : ℤ`, with
`d (P i) ≤ P (i + 1)`.  Then the direct sum over `i` of the cycles in `P i` modulo the images of
elements of `P (i - 1)` is linearly equivalent to the cycles of `d` modulo its boundaries. -/
noncomputable def piecesTotalEquiv :
    (⨁ i : ℤ, (↥(LinearMap.ker d ⊓ P i) ⧸
        ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype)) ≃ₗ[R]
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
  LinearEquiv.ofBijective (piecesToTotal d P)
    ⟨piecesToTotal_injective hd, piecesToTotal_surjective hd⟩

end Decomposition

end Total

end FurtherProofs.RationalSurgery.ModuleComplex
