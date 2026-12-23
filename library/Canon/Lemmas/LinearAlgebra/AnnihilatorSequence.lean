/-
The exact sequence of an annihilator.
-/
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The exact sequence of an annihilator

Let the elements of `H` have values in a space `T`, and those of `F` residues in the dual of `T`, so
that the residues are the annihilator of the values.  Let `Q` be the quotient of `T` by a subspace
`V`, and `W` the space of the elements of `F` whose residues vanish on `V`.  We write `G` for the
elements without residues.  Then the sequence `H → Q → Dual W → Dual G` is exact.

## Main definition

* `LinearMap.residueFunctional`: the map `Q → Dual W`.

## Main results

* `LinearMap.exact_residueFunctional`, `LinearMap.exact_residueFunctional_dualMap`
-/

open Function Module

namespace LinearMap

variable {K H T Q F : Type*} [Field K] [AddCommGroup H] [Module K H] [AddCommGroup T] [Module K T]
  [AddCommGroup Q] [Module K Q] [AddCommGroup F] [Module K F] {v : H →ₗ[K] T}
  (r : F →ₗ[K] Dual K T) {q : T →ₗ[K] Q} (hq : Surjective q) {V : Submodule K T}
  (hV : LinearMap.ker q = V)

/-- An element of the quotient of `T` by `V` gives a functional on the elements whose residues
vanish on `V`. -/
noncomputable def residueFunctional : Q →ₗ[K] Dual K (V.dualAnnihilator.comap r) :=
  V.liftQ (r.domRestrict _).flip (fun x hx => LinearMap.ext fun θ =>
    (Submodule.mem_dualAnnihilator _).1 (Submodule.mem_comap.1 θ.2) x hx) ∘ₗ
      ((Submodule.quotEquivOfEq _ _ hV).symm ≪≫ₗ q.quotKerEquivOfSurjective hq).symm.toLinearMap

theorem residueFunctional_apply (x : T) (θ : V.dualAnnihilator.comap r) :
    residueFunctional r hq hV (q x) θ = r θ x := by
  subst hV
  have h : ((Submodule.quotEquivOfEq _ _ rfl).symm ≪≫ₗ q.quotKerEquivOfSurjective hq).symm (q x) =
      Submodule.Quotient.mk x := (LinearEquiv.symm_apply_eq _).2 rfl
  rw [residueFunctional, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  rfl

/-- **The values** are the elements of the quotient on which all residues vanish. -/
theorem exact_residueFunctional (h : LinearMap.range r = (LinearMap.range v).dualAnnihilator) :
    Exact (q ∘ₗ v) (residueFunctional r hq hV) := fun y => by
  obtain ⟨x, rfl⟩ := hq y
  have h1 : residueFunctional r hq hV (q x) = 0 ↔ x ∈ LinearMap.range v ⊔ V := by
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff, Submodule.dualAnnihilator_sup_eq,
      ← h]
    refine ⟨?_, fun hx => LinearMap.ext fun θ =>
      (residueFunctional_apply r hq hV x θ).trans (hx _ ⟨⟨θ.1, rfl⟩, θ.2⟩)⟩
    rintro hx _ ⟨⟨θ, rfl⟩, hθ⟩
    exact (residueFunctional_apply r hq hV x ⟨θ, hθ⟩).symm.trans (LinearMap.congr_fun hx _)
  rw [h1, ← hV, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩
    exact ⟨y, by rw [map_add, LinearMap.mem_ker.1 hz, add_zero, LinearMap.comp_apply]⟩
  · rintro ⟨y, hy⟩
    exact ⟨v y, ⟨y, rfl⟩, x - v y, LinearMap.sub_mem_ker_iff.2 hy.symm, add_sub_cancel _ _⟩

/-- The functionals that vanish on the elements without residues are those given by the quotient. -/
theorem exact_residueFunctional_dualMap [FiniteDimensional K T] {G : Type*} [AddCommGroup G]
    [Module K G] {i : G →ₗ[K] V.dualAnnihilator.comap r} (hi : ∀ θ, θ ∈ range i ↔ r θ = 0) :
    Exact (residueFunctional r hq hV) i.dualMap := fun ψ => by
  have h1 : i.dualMap ψ = 0 ↔
      ψ ∈ (LinearMap.ker (r.domRestrict (V.dualAnnihilator.comap r))).dualAnnihilator := by
    rw [show LinearMap.ker (r.domRestrict (V.dualAnnihilator.comap r)) = LinearMap.range i from
      Submodule.ext fun θ => (hi θ).symm, ← LinearMap.ker_dualMap_eq_dualAnnihilator_range,
      LinearMap.mem_ker]
  rw [h1, ← LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  constructor
  · rintro ⟨Φ, rfl⟩
    obtain ⟨x, rfl⟩ := (Module.evalEquiv K T).surjective Φ
    exact ⟨q x, LinearMap.ext fun θ => residueFunctional_apply r hq hV x θ⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨Module.evalEquiv K T x,
      LinearMap.ext fun θ => (residueFunctional_apply r hq hV x θ).symm⟩

/-- The functionals on the elements without residues extend. -/
theorem surjective_annihilator_dualMap {G : Type*} [AddCommGroup G] [Module K G]
    {i : G →ₗ[K] V.dualAnnihilator.comap r} (hi : Injective i) : Surjective i.dualMap :=
  LinearMap.dualMap_surjective_of_injective hi

end LinearMap
