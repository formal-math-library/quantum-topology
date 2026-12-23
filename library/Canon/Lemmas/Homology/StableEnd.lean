/-
Endomorphisms of a differential module that act on its homology.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The algebra of endomorphisms that act on homology

For an endomorphism `d` of a module, the endomorphisms that keep `ker d` and `range d` form an
algebra, which acts on `ker d / range d` by a homomorphism of algebras
(`DifferentialModule.onHomology`).  An endomorphism that commutes with `d` up to a scalar belongs
to it, and one of the form `d s + s d` acts as zero when `d * d = 0`.
-/

namespace DifferentialModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (d : Module.End R M)

/-- The endomorphisms that send cycles to cycles and boundaries to boundaries. -/
def stableEnd : Subalgebra R (Module.End R M) where
  carrier := {T | LinearMap.ker d ≤ (LinearMap.ker d).comap T ∧
    LinearMap.range d ≤ (LinearMap.range d).comap T}
  mul_mem' hS hT := ⟨fun _ hx => hS.1 (hT.1 hx), fun _ hx => hS.2 (hT.2 hx)⟩
  one_mem' := ⟨fun _ hx => hx, fun _ hx => hx⟩
  add_mem' hS hT := ⟨fun _ hx => Submodule.add_mem (LinearMap.ker d) (hS.1 hx) (hT.1 hx),
    fun _ hx => Submodule.add_mem (LinearMap.range d) (hS.2 hx) (hT.2 hx)⟩
  zero_mem' := ⟨fun _ _ => Submodule.zero_mem (LinearMap.ker d),
    fun _ _ => Submodule.zero_mem (LinearMap.range d)⟩
  algebraMap_mem' r := ⟨fun _ hx => Submodule.smul_mem _ r hx,
    fun _ hx => Submodule.smul_mem _ r hx⟩

/-- An endomorphism that commutes with `d` up to a scalar factor sends boundaries to boundaries,
and, when the factor is a unit, cycles to cycles. -/
theorem mem_stableEnd {T : Module.End R M} {c : R} (hc : IsUnit c) (h : T * d = c • (d * T)) :
    T ∈ stableEnd d := by
  have h' : ∀ x, T (d x) = c • d (T x) := fun x => LinearMap.congr_fun h x
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [Submodule.mem_comap, LinearMap.mem_ker]
    refine hc.smul_eq_zero.1 ?_
    rw [← h', LinearMap.mem_ker.1 hx, map_zero]
  · rintro _ ⟨x, rfl⟩
    exact ⟨c • T x, by rw [map_smul, h']⟩

/-- The action on homology of the endomorphisms that keep cycles and boundaries. -/
def onHomology : stableEnd d →ₐ[R]
    Module.End R (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) where
  toFun T := Submodule.mapQ _ _ ((T : Module.End R M).restrict fun _ hx => T.2.1 hx)
    fun _ hz => T.2.2 hz
  map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  map_mul' _ _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  map_zero' := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  map_add' _ _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  commutes' _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

/-- An endomorphism of the form `d * s + s * d` acts as zero on homology. -/
theorem onHomology_eq_zero_of_homotopic (T : stableEnd d) (s : Module.End R M)
    (h : (T : Module.End R M) = d * s + s * d) : onHomology d T = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  show (T : Module.End R M) z.1 ∈ LinearMap.range d
  rw [h]
  exact ⟨s z.1, by simp [LinearMap.mem_ker.1 z.2]⟩

end DifferentialModule
