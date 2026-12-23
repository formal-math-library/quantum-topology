import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.BranchAlgebra
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.BranchPlaces
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.Branches
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.Centres
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.ComponentPoints
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.ComponentPrimes

/-!
# The components of a nodal curve

The local ring of a nodal curve has two branches at each closed point. If they lie on different
components, each of these is smooth there, and if they lie on the same one, there is no other.

## Main results

* `FurtherNotions.StableMap.isNodalCurve_component`: a component of a nodal curve is a nodal curve.
* `FurtherNotions.StableMap.disjoint_specialPoints`: it is smooth at the points on other components.
* `FurtherNotions.StableMap.exists_extension`: a function that vanishes at such a point is zero on the
  other component after a change that does not affect the given one.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing AlgebraicSet

noncomputable section

namespace FurtherNotions.StableMap

/-- A point whose local ring is a discrete valuation ring is smooth. -/
theorem isNodalAt_of_isDiscreteValuationRing {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Spec (.of ℂ))
    (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] : IsNodalAt f x where
  encard_le := (Set.encard_le_one_iff_subsingleton.2 (subsingleton_placesAt f x)).trans
    one_le_two
  mem_range z c hz := by
    let _ := functionFieldAlgebra f
    have h : Place.ofStalk f x ∈ placesAt f x := fun a => ⟨⟨a, rfl⟩, fun ha =>
      (ValuationSubring.mem_nonunits_iff_or _).2 <| or_iff_not_imp_left.2 fun h0 ⟨b, hb⟩ => ha <|
        .of_mul_eq_one b <| IsFractionRing.injective (X.presheaf.stalk x) X.functionField <| by
          rw [map_mul, map_one]
          exact (congrArg _ hb).trans (mul_inv_cancel₀ h0)⟩
    obtain ⟨a, ha⟩ := ValuationSubring.nonunits_subset (hz _ h)
    obtain ⟨b, hb⟩ := algebraMap_mem_range_stalk (f := f) x c
    exact ⟨a + b, by rw [map_add, ha, hb, sub_add_cancel]⟩

variable {C E : Scheme.{0}} (i : E ⟶ C) {p : C ⟶ Spec (.of ℂ)} [IsProper p]
  (hp : ∀ x, HasAxesChart p x) [IsIntegral E] [IsClosedImmersion i]
  (hi : Set.range i ∈ irreducibleComponents C)

include hp hi

/-- At a closed point of a component either the component is smooth and a function that vanishes
there can be changed without effect on the component so that it vanishes on the other ones, or there
are no other ones. -/
theorem isDiscreteValuationRing_or {y : E} (hy : IsClosed {y}) :
    IsDiscreteValuationRing (E.presheaf.stalk y) ∧
      (∀ a ∈ maximalIdeal (C.presheaf.stalk (i y)),
        ∃ b : C.presheaf.stalk (i y), i.stalkMap y b = i.stalkMap y a ∧
        ∀ q ∈ minimalPrimes (C.presheaf.stalk (i y)), q ≠ RingHom.ker (i.stalkMap y).hom → b ∈ q) ∨
      y ∉ specialPoints i ∧ IsNodalAt (i ≫ p) y := by
  have := isReduced_of_hasAxesChart hp
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have hcl : IsClosed {i y} := by
    simpa using i.isClosedEmbedding.isClosedMap _ hy
  have hsurj := i.stalkMap_surjective y
  obtain ⟨V, _, _, _, r, hr⟩ := exists_isBranches (hp (i y)) hcl
  obtain ⟨j, hj⟩ := hr.minimalPrimes_eq.le (ker_stalkMap_mem_minimalPrimes hi y)
  by_cases hne : RingHom.ker (r 0) = RingHom.ker (r 1)
  · refine Or.inr ⟨fun ⟨Z, hZ, hZi, hyZ⟩ => ?_, ?_⟩
    · obtain ⟨q, hq, hqne⟩ := exists_ne_ker_stalkMap hZ hZi hyZ
      obtain ⟨l, rfl⟩ := hr.minimalPrimes_eq.le hq
      exact hqne (((hr.ker_eq_bot hne l).trans (hr.ker_eq_bot hne j).symm).trans hj)
    · let _ := functionFieldAlgebra (i ≫ p)
      let e := RingEquiv.ofBijective (i.stalkMap y).hom
        ⟨(RingHom.injective_iff_ker_eq_bot _).2 (hj.symm.trans (hr.ker_eq_bot hne j)), hsurj⟩
      have hr' := hr.comp (f := e.symm.toRingHom) (.of_bijective e.symm.bijective)
        (map_maximalIdeal_of_surjective _ e.symm.surjective) fun s => ⟨e s, by simp⟩
      obtain ⟨h1, h2⟩ := hr'.encard_le_and_mem_range (K := E.functionField)
        (fun l => ((RingHom.injective_iff_ker_eq_bot _).2 (hr.ker_eq_bot hne l)).comp
          e.symm.injective)
        (algebraMap_mem_range_stalk (f := i ≫ p) y) (P := placesAt (i ≫ p) y) fun _ => Iff.rfl
      exact ⟨h1, h2⟩
  · refine Or.inl ⟨?_, fun a ha => ?_⟩
    · obtain ⟨_, _⟩ := hr.isDiscreteValuationRing_quotient hne j
      exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
        ((Ideal.quotEquivOfEq hj).trans (RingHom.quotientKerEquivOfSurjective hsurj))
    · obtain ⟨b, hb, hb'⟩ := hr.exists_sub_mem_ker hne j ha
      refine ⟨b, ?_, fun q hq hqj => ?_⟩
      · have h2 := hj.le hb
        rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at h2
      · obtain ⟨l, rfl⟩ := hr.minimalPrimes_eq.le hq
        exact hb' l fun h => hqj (h ▸ hj)

/-- **A component of a proper nodal curve** is a nodal curve. -/
theorem isNodalCurve_component : IsNodalCurve (i ≫ p) where
  isProper := inferInstance
  isClosed_singleton_iff := isClosed_singleton_iff_of_component i hp hi
  isNodalAt _ hy := (isDiscreteValuationRing_or i hp hi hy).elim
    (fun h => have := h.1; isNodalAt_of_isDiscreteValuationRing _ _) fun h => h.2
  finite_nodes := finite_nodes_of_component i hp

/-- **A component is smooth at the points on other components.** -/
theorem disjoint_specialPoints : Disjoint (specialPoints i) (nodes (i ≫ p)) := by
  refine Set.disjoint_left.2 fun y hy hn => ?_
  obtain ⟨_, -⟩ | ⟨h, -⟩ :=
    isDiscreteValuationRing_or i hp hi (isClosed_of_mem_specialPoints i hp hi hy)
  · have h1 := Set.encard_le_one_iff_subsingleton.2 (subsingleton_placesAt (i ≫ p) y)
    rw [show (placesAt (i ≫ p) y).encard = 2 from hn] at h1
    norm_num at h1
  · exact h hy

/-- **Components meet transversally**: a function that vanishes at a point on another component can
be changed without effect on the given component so that it vanishes on the other ones. -/
theorem exists_extension {y : E} (hy : y ∈ specialPoints i) {a : C.presheaf.stalk (i y)}
    (ha : a ∈ maximalIdeal (C.presheaf.stalk (i y))) :
    ∃ b : C.presheaf.stalk (i y), i.stalkMap y b = i.stalkMap y a ∧
      ∀ q ∈ minimalPrimes (C.presheaf.stalk (i y)), q ≠ RingHom.ker (i.stalkMap y).hom → b ∈ q :=
  (isDiscreteValuationRing_or i hp hi (isClosed_of_mem_specialPoints i hp hi hy)).elim
    (fun h => h.2 a ha) fun h => absurd hy h.1

end FurtherNotions.StableMap
