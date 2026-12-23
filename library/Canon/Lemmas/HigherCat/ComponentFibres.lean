import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.Data.Set.Image

/-!
# Several components over one component

In a commutative square of simplicial sets, a component of the base over which the map has two
components goes forward along a map injective on components and back along a map surjective on
components, over one that is injective on them.

## Main results

* `HigherCat.nontrivial_π₀_fibre_map`, `HigherCat.nontrivial_π₀_fibre_comap`
-/

universe u

open CategoryTheory

namespace HigherCat

variable {A B A' B' : SSet.{u}} {p : A ⟶ B} {p' : A' ⟶ B'} {f : A ⟶ A'} {g : B ⟶ B'}
  (h : p ≫ g = f ≫ p') {a : SSet.π₀ A} {a' : SSet.π₀ A'} (ha : SSet.mapπ₀ f a = a')

include h ha in
/-- Two components over one go to two when the map of the total spaces is injective on
components. -/
theorem nontrivial_π₀_fibre_map (hf : Function.Injective (SSet.mapπ₀ f))
    (hp : (SSet.mapπ₀ p ⁻¹' {SSet.mapπ₀ p a}).Nontrivial) :
    (SSet.mapπ₀ p' ⁻¹' {SSet.mapπ₀ p' a'}).Nontrivial := by
  refine (hp.image hf).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
  rw [← ha, ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, ← h, SSet.mapπ₀_comp_apply,
    SSet.mapπ₀_comp_apply, hx]

include h ha in
/-- Two components over one come from two when the map of the total spaces is surjective and that
of the bases injective on components. -/
theorem nontrivial_π₀_fibre_comap (hf : Function.Surjective (SSet.mapπ₀ f))
    (hg : Function.Injective (SSet.mapπ₀ g))
    (hp : (SSet.mapπ₀ p' ⁻¹' {SSet.mapπ₀ p' a'}).Nontrivial) :
    (SSet.mapπ₀ p ⁻¹' {SSet.mapπ₀ p a}).Nontrivial := by
  refine (hp.preimage hf).mono fun x hx => hg ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, h, SSet.mapπ₀_comp_apply,
    SSet.mapπ₀_comp_apply, hx, ha]

end HigherCat
