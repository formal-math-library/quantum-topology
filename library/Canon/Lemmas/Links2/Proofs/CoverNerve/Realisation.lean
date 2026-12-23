/-
The nerve of a family of functions is the nerve of their supports.
-/
import Canon.Published2.CoverNerve
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Domain.NerveRealisation

/-!
# The nerve of a family of functions

The proofs form the nerve of a family of functions `w i` on a set `D`, in the space of bounded
families of numbers, and map a point to the combination of the unit vectors with the values of the
functions as weights.  This is the official nerve of the sets `{x ∈ D | w i x ≠ 0}`, and for
functions that form a partition of unity on `D` the map is the official canonical map.

## Main results

* `Published2.Links.CoverNerve.nerveComplex_eq`: the nerves.
* `Published2.Links.CoverNerve.nerveMap_eq`: the maps, for a partition of unity.
* `Published2.Links.CoverNerve.exists_partitionOfUnity`: the functions of the proofs are one.
-/

open Function Set

namespace Published2.Links.CoverNerve

open Canon.WeightNerve

variable {ι : Type} {X : Type*}

/-- **The nerves agree**, for every family of functions on every set: the nerve of the functions
`w i` on `D` is the official realisation of the nerve of the sets where they are not zero. -/
theorem nerveComplex_eq (D : Set X) (w : ι → X → ℝ) :
    nerveComplex D w = coverNerve.realization fun i => {x ∈ D | w i x ≠ 0} := by
  classical
  ext s
  constructor
  · rintro ⟨S, hS, rfl, x, hx, hw⟩
    exact ⟨S, ⟨hS, x, mem_iInter₂.2 fun i hi => ⟨hx, hw i hi⟩⟩, rfl⟩
  · rintro ⟨S, ⟨hS, x, hx⟩, rfl⟩
    rw [mem_iInter₂] at hx
    exact ⟨S, hS, rfl, x, hS.elim fun i hi => (hx i hi).1, fun i hi => (hx i hi).2⟩

variable [TopologicalSpace X] {D : Set X} {w : ι → X → ℝ}

/-- **The maps agree.**  If the functions `w i` form a partition of unity `f` on `D`, the map of the
proofs is on `D` the official canonical map, for every covering whose sets contain the supports. -/
theorem nerveMap_eq (f : PartitionOfUnity ι D) (hw : ∀ i x, f i x = w i x) {U : ι → Set D}
    (hf : ∀ i, support (f i) ⊆ U i) (x : D) :
    nerveMap w x = (coverNerve.canonicalMap f hf x : lp (fun _ : ι => ℝ) ⊤) :=
  finsum_congr fun i => by rw [← hw]; rfl

/-- The functions to which the proofs apply the map form a partition of unity on `D`. -/
theorem exists_partitionOfUnity (hw : ∀ i, ContinuousOn (w i) D)
    (hfin : LocallyFinite fun i => support (w i)) (h0 : ∀ i, ∀ x ∈ D, 0 ≤ w i x)
    (h1 : ∀ x ∈ D, ∑ᶠ i, w i x = 1) :
    ∃ f : PartitionOfUnity ι D, ∀ i x, f i x = w i x :=
  ⟨{  toFun := fun i => ⟨fun x => w i x, continuousOn_iff_continuous_domRestrict.1 (hw i)⟩
      locallyFinite' := hfin.preimage_continuous continuous_subtype_val
      nonneg' := fun i x => h0 i x x.2
      sum_eq_one' := fun x _ => h1 x x.2
      sum_le_one' := fun x => (h1 x x.2).le }, fun _ _ => rfl⟩

end Published2.Links.CoverNerve
