import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Classes of cycles in the homology of a complex of modules

For a complex of modules every element of a homology module is the class of a cycle, and the class
of a cycle is zero exactly if the cycle is a boundary.

## Main definitions

* `Published2.Algebra.cycleClass K h`: the class of a cycle.
* `Published2.Algebra.factor hg f h`: the map through which a linear map `f` factors that is zero on
  the kernel of a surjection `g`.
-/

universe v w

open CategoryTheory

noncomputable section

namespace Published2.Algebra

variable {R : Type v} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{w} R) c) {i j k : ι}

/-- A cycle as an element of the object of cycles. -/
private def toCycles (h : c.next i = j) : LinearMap.ker (K.d i j).hom →ₗ[R] K.cycles i :=
  (K.liftCycles (ModuleCat.ofHom (LinearMap.ker (K.d i j).hom).subtype) j h
    (ModuleCat.hom_ext (LinearMap.ext fun x => x.2))).hom

private theorem iCycles_toCycles (h : c.next i = j) (x : LinearMap.ker (K.d i j).hom) :
    K.iCycles i (toCycles K h x) = x :=
  ConcreteCategory.congr_hom (K.liftCycles_i (ModuleCat.ofHom (LinearMap.ker (K.d i j).hom).subtype)
    j h (ModuleCat.hom_ext (LinearMap.ext fun x => x.2))) x

private theorem iCycles_injective (i : ι) : Function.Injective (K.iCycles i) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The class of a cycle in the homology of a complex of modules. -/
def cycleClass (h : c.next i = j) : LinearMap.ker (K.d i j).hom →ₗ[R] K.homology i :=
  (K.homologyπ i).hom ∘ₗ toCycles K h

/-- Every element of the homology is the class of a cycle. -/
theorem surjective_cycleClass (h : c.next i = j) : Function.Surjective (cycleClass K h) := fun y => by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance y
  refine ⟨⟨K.iCycles i z, ConcreteCategory.congr_hom (K.iCycles_d i j) z⟩, ?_⟩
  exact congrArg (K.homologyπ i) (iCycles_injective K i (iCycles_toCycles K h _))

/-- The class of a cycle is zero exactly if the cycle is a boundary. -/
theorem cycleClass_eq_zero_iff (hk : c.prev i = k) (h : c.next i = j)
    (x : LinearMap.ker (K.d i j).hom) : cycleClass K h x = 0 ↔ ∃ y, K.d k i y = x := by
  have hex := (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ k i)) (K.homologyIsCokernel k i hk))
  have hi (y : K.X k) : K.iCycles i (K.toCycles k i y) = K.d k i y :=
    ConcreteCategory.congr_hom (K.toCycles_i k i) y
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hex _ hx
    exact ⟨y, (hi y).symm.trans ((congrArg (K.iCycles i) hy).trans (iCycles_toCycles K h x))⟩
  · rintro ⟨y, hy⟩
    rw [cycleClass, LinearMap.comp_apply, ← iCycles_injective K i ((hi y).trans
      (hy.trans (iCycles_toCycles K h x).symm))]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ k i) y

section Factor

variable {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P]
  [Module R P] {g : M →ₗ[R] P} (hg : Function.Surjective g) (f : M →ₗ[R] N)
  (h : ∀ x, g x = 0 → f x = 0)

/-- The map through which a linear map that is zero on the kernel of a surjection factors. -/
def factor : P →ₗ[R] N :=
  (LinearMap.ker g).liftQ f h ∘ₗ (g.quotKerEquivOfSurjective hg).symm.toLinearMap

/-- The value of the factor on an image. -/
theorem factor_apply (x : M) : factor hg f h (g x) = f x := by
  have e : (g.quotKerEquivOfSurjective hg).symm (g x) = Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  rw [factor, LinearMap.comp_apply, LinearEquiv.coe_coe, e]
  rfl

end Factor

end Published2.Algebra
