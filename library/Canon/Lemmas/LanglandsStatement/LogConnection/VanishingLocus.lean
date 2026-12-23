import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Spectrum.Prime.Module
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Where the top cohomology of a complex vanishes

For a map `f : M →ₗ[R] N` with finite cokernel, the primes at which `f ⊗ κ(p)` is surjective form an
open set, and `f` is surjective exactly when this set is everything. If moreover `M` and `N` are
finite projective, the kernel of a surjective `f` is finite projective. Applied to the last
differential of a complex with finite cohomology, such as a Čech–de Rham complex, this cuts out
the open locus where a deformation problem is unobstructed.

## Main results

* `LinearMap.setOf_surjective_lTensor_residueField`: the locus is the complement of the support
  of the cokernel.
* `LinearMap.isOpen_setOf_surjective_lTensor_residueField`: it is open.
* `LinearMap.surjective_iff_forall_surjective_lTensor_residueField`: surjectivity is fibrewise.
* `LinearMap.finite_projective_ker_of_surjective`: the kernel is then finite projective.
-/

open TensorProduct

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (f : M →ₗ[R] N)

/-- The fibrewise surjectivity locus is the complement of the support of the cokernel. -/
theorem setOf_surjective_lTensor_residueField [Module.Finite R (N ⧸ LinearMap.range f)] :
    {p : PrimeSpectrum R | Function.Surjective (f.lTensor p.asIdeal.ResidueField)} =
      (Module.support R (N ⧸ LinearMap.range f))ᶜ := by
  ext p
  have hex := lTensor_exact p.asIdeal.ResidueField f.exact_map_mkQ_range (Submodule.mkQ_surjective _)
  have hsurj := lTensor_surjective p.asIdeal.ResidueField
    (g := Submodule.mkQ (LinearMap.range f)) (Submodule.mkQ_surjective _)
  rw [Set.mem_ofPred_eq, Set.mem_compl_iff,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
  constructor
  · intro h
    refine subsingleton_of_forall_eq 0 fun y => ?_
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨z, rfl⟩ := h x
    exact hex.apply_apply_eq_zero z
  · intro _ x
    exact (hex x).1 (Subsingleton.elim _ _)

/-- The primes at which a map with finite cokernel is surjective after tensoring with the residue
field form an open set. -/
theorem isOpen_setOf_surjective_lTensor_residueField [Module.Finite R (N ⧸ LinearMap.range f)] :
    IsOpen {p : PrimeSpectrum R | Function.Surjective (f.lTensor p.asIdeal.ResidueField)} := by
  rw [setOf_surjective_lTensor_residueField]
  exact Module.isClosed_support.isOpen_compl

/-- A map with finite cokernel is surjective if and only if it is so on every fibre. -/
theorem surjective_iff_forall_surjective_lTensor_residueField [Module.Finite R (N ⧸ LinearMap.range f)] :
    Function.Surjective f ↔
      ∀ p : PrimeSpectrum R, Function.Surjective (f.lTensor p.asIdeal.ResidueField) := by
  rw [← range_eq_top, ← Submodule.Quotient.subsingleton_iff,
    ← Module.support_eq_empty_iff (R := R), ← Set.compl_univ_iff,
    ← setOf_surjective_lTensor_residueField, Set.eq_univ_iff_forall]
  rfl

/-- The kernel of a surjection of a finite projective module onto a projective one is finite
projective. -/
theorem finite_projective_ker_of_surjective [Module.Finite R M] [Module.Projective R M]
    [Module.Projective R N] (hf : Function.Surjective f) :
    Module.Finite R (ker f) ∧ Module.Projective R (ker f) := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (range_eq_top.2 hf)
  let π : M →ₗ[R] ker f := (LinearMap.id - s ∘ₗ f).codRestrict (ker f) fun m => by
    have hfs : f (s (f m)) = f m := LinearMap.congr_fun hs (f m)
    simp [mem_ker, hfs]
  have hπ : π ∘ₗ (ker f).subtype = LinearMap.id := by
    ext ⟨m, hm⟩
    simp [π, mem_ker.1 hm]
  exact ⟨Module.Finite.of_surjective π fun x => ⟨x, LinearMap.congr_fun hπ x⟩,
    .of_split (ker f).subtype π hπ⟩

end LinearMap
