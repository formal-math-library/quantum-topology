import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Minimal primes of local rings and components

The functions on a scheme that vanish on a component near a point are a minimal prime of the local
ring, and different components have different ones.

## Main results

* `FurtherNotions.StableMap.ker_stalkMap_mem_minimalPrimes`
* `FurtherNotions.StableMap.exists_ne_ker_stalkMap`
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

noncomputable section

namespace FurtherNotions.StableMap

variable {C E : Scheme.{u}}

/-- The generic point of a component through a point is a minimal prime of the local ring. -/
theorem mem_minimalPrimes_of_mem_irreducibleComponents {x : C} (q : Spec (C.presheaf.stalk x))
    (h : closure {C.fromSpecStalk x q} ∈ irreducibleComponents C) :
    q.asIdeal ∈ minimalPrimes (C.presheaf.stalk x) := by
  refine ⟨⟨q.2, bot_le⟩, fun p hp hpq => ?_⟩
  let q' : Spec (C.presheaf.stalk x) := ⟨p, hp.1⟩
  have h1 : q' ⤳ q := (PrimeSpectrum.le_iff_specializes q' q).1 hpq
  have h2 := (h1.map (C.fromSpecStalk x).continuous).closure_subset
  have h3 := h.2 isIrreducible_singleton.closure h2
  have h4 : C.fromSpecStalk x q ⤳ C.fromSpecStalk x q' :=
    specializes_iff_mem_closure.2 (h3 (subset_closure rfl))
  exact (PrimeSpectrum.le_iff_specializes q q').2
    ((C.fromSpecStalk x).isEmbedding.isInducing.specializes_iff.1 h4)

/-- A component through a point is the closure of a minimal prime of the local ring. -/
theorem exists_closure_fromSpecStalk_eq {x : C} {Z : Set C}
    (hZ : Z ∈ irreducibleComponents C) (hx : x ∈ Z) :
    ∃ q : Spec (C.presheaf.stalk x), q.asIdeal ∈ minimalPrimes (C.presheaf.stalk x) ∧
      closure {C.fromSpecStalk x q} = Z := by
  have hw := hZ.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  obtain ⟨q, hq⟩ := (Scheme.range_fromSpecStalk (X := C) (x := x)).ge
    (specializes_iff_mem_closure.2 (hw.ge hx) : hZ.1.genericPoint ⤳ x)
  exact ⟨q, mem_minimalPrimes_of_mem_irreducibleComponents q (by rwa [hq, hw]), by rw [hq, hw]⟩

variable (i : E ⟶ C)

/-- The functions on a scheme that vanish on an integral closed subscheme near a point, as a point
of the spectrum of the local ring. -/
def stalkKernel [IsIntegral E] (y : E) : Spec (C.presheaf.stalk (i y)) :=
  ⟨RingHom.ker (i.stalkMap y).hom, RingHom.ker_isPrime _⟩

/-- It is the generic point of the subscheme. -/
theorem fromSpecStalk_stalkKernel [IsIntegral E] (y : E) :
    C.fromSpecStalk (i y) (stalkKernel i y) = i (genericPoint E) := by
  let b : Spec (E.presheaf.stalk y) := (⊥ : PrimeSpectrum (E.presheaf.stalk y))
  have hb : E.fromSpecStalk y b = genericPoint E := by
    obtain ⟨w, hw⟩ := (Scheme.range_fromSpecStalk (X := E) (x := y)).ge (genericPoint_specializes y)
    have h1 : b ⤳ w := (PrimeSpectrum.le_iff_specializes b w).1 (bot_le (a := w.asIdeal))
    have h2 := h1.map (E.fromSpecStalk y).continuous
    rw [hw] at h2
    exact (h2.antisymm (genericPoint_specializes _)).eq
  have h := congr($(Scheme.SpecMap_stalkMap_fromSpecStalk (f := i) (x := y)) b)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hb] at h
  exact h

variable [IsIntegral E] [IsClosedImmersion i]

/-- A closed integral subscheme is the closure of its generic point. -/
theorem closure_image_genericPoint : closure {i (genericPoint E)} = Set.range i := by
  have h := ((genericPoint_spec E).image i.continuous).def
  rwa [Set.image_univ, i.isClosedEmbedding.isClosed_range.closure_eq] at h

variable {i}

/-- The functions that vanish on a component near a point are a minimal prime. -/
theorem ker_stalkMap_mem_minimalPrimes (hi : Set.range i ∈ irreducibleComponents C) (y : E) :
    RingHom.ker (i.stalkMap y).hom ∈ minimalPrimes (C.presheaf.stalk (i y)) :=
  mem_minimalPrimes_of_mem_irreducibleComponents (stalkKernel i y) (by
    rwa [fromSpecStalk_stalkKernel, closure_image_genericPoint])

/-- At a point on another component there is another minimal prime. -/
theorem exists_ne_ker_stalkMap {y : E} {Z : Set C} (hZ : Z ∈ irreducibleComponents C)
    (hne : Z ≠ Set.range i) (hyZ : i y ∈ Z) :
    ∃ q ∈ minimalPrimes (C.presheaf.stalk (i y)), q ≠ RingHom.ker (i.stalkMap y).hom := by
  obtain ⟨q, hq, hqZ⟩ := exists_closure_fromSpecStalk_eq hZ hyZ
  refine ⟨q.asIdeal, hq, fun h => hne ?_⟩
  have h1 : q = stalkKernel i y := PrimeSpectrum.ext h
  rw [← hqZ, h1, fromSpecStalk_stalkKernel, closure_image_genericPoint]

end FurtherNotions.StableMap
