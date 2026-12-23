/-
Open parts of sets of maps of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Coordinate
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.EndMaps

/-!
# Open parts of sets of maps

Slices for the symmetries, directions and limits of a set of maps serve for its open parts.

## Main results

* `KnotContact.HasSlices.of_isOpenPart`, `KnotContact.IsDirection.mono`,
  `KnotContact.t2Space_mapModuli_of_subset`
-/

open Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact

variable {S : Subgroup ℝˣ} {A B : Set HalfMap}

/-- An open part of a set with slices has slices. -/
theorem HasSlices.of_isOpenPart (hB : HasSlices S B) (h : IsOpenPart S A B) : HasSlices S A where
  exists_arc u hu := by
    obtain ⟨γ, rfl, hγB, hγ, hcr, hε⟩ := hB.exists_arc u (h.subset hu)
    refine ⟨γ, rfl, ?_, hγ, hcr, fun ε hε0 =>
      (hε ε hε0).filter_mono (nhdsWithin_mono _ h.subset)⟩
    exact (tendsto_nhdsWithin_iff.2 ⟨hγ.continuousAt, hγB⟩).eventually (h.eventually_mem _ hu)
  move_mem g c hc hg u hu := h.move_mem g c hc u hu (hB.move_mem g c hc hg u (h.subset hu))
  apply_eq_zero g c hc u hu hgu := hB.apply_eq_zero g c hc u (h.subset hu) (h.subset hgu)
  eventually_near u hu ε hε := (hB.eventually_near u (h.subset hu) ε hε).filter_mono
    (prod_mono (nhdsWithin_mono _ h.subset) (nhdsWithin_mono _ h.subset))

/-- A rule for directions is one on a part. -/
theorem IsDirection.mono {κ : HalfMap → (ℍ → Phase) → ℤ} (hB : IsDirection S B κ) (h : A ⊆ B) :
    IsDirection S A κ where
  neg u hu := hB.neg u (h hu)
  smul_add u hu := hB.smul_add u (h hu)
  move u hu V g c hc hgu := hB.move u (h hu) V g c hc (h hgu)
  eq_one_or γ t₀ hγ hγA := hB.eq_one_or γ t₀ hγ (hγA.mono fun _ ht => h ht)

/-- The classes of a part are Hausdorff if all classes are. -/
theorem t2Space_mapModuli_of_subset (h : A ⊆ B) (hB : T2Space (MapModuli S B)) :
    T2Space (MapModuli S A) := by
  let f : MapModuli S A → MapModuli S B :=
    Quotient.lift (fun u => MapModuli.mk S (Set.inclusion h u)) fun _ _ huv => Quotient.sound huv
  have hmk (u v : B) (huv : MapModuli.mk S u = MapModuli.mk S v) : HalfMap.IsMoved S u v :=
    Quotient.exact huv
  have hf : Function.Injective f := by
    rintro ⟨u⟩ ⟨v⟩ huv
    exact Quotient.sound (hmk _ _ huv)
  have hfc : Continuous f :=
    (continuous_quotient_mk'.comp (continuous_inclusion h)).quotient_lift _
  exact T2Space.of_injective_continuous hf hfc

end KnotContact

end
