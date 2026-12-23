import Canon.Lemmas.Duality.MilnorDuality
import Canon.Published2.CohomologyWithSupports

/-!
# Cohomology with supports on a space with a shift

The proof of Milnor's duality theorem uses a directed family of closed sets, the supports, on a
space with a shift. The closed subsets of the supports form an official family of supports, and the
cohomology with supports of the proof is the official one, with the action of the shift and the map
to singular cohomology.

## Main results

* `Published2.Links.ShiftData.cochains_supportFamily`: the cochains with supports in the family.
* `Published2.Links.ShiftData.cohomologyEquiv`: the two cohomology groups.
* `Published2.Links.ShiftData.cohomologyEquiv_map`: the action of the shift.
* `Published2.Links.ShiftData.toCohomology_cohomologyEquiv`: the map to singular cohomology.
-/

noncomputable section

namespace Published2.Links.ShiftData

open AlgebraicTopology AlgebraicTopology.MilnorShift Submodule TopologicalSpace

universe u v w

/-- The family of the closed subsets of the supports. -/
def supportFamily {E : Type u} [TopologicalSpace E] (D : MilnorShift.ShiftData E) :
    Order.Ideal (Closeds E) where
  carrier := {K : Closeds E | ∃ S ∈ D.supports, (K : Set E) ⊆ S}
  lower' := by
    rintro K L h ⟨S, hS, hK⟩
    exact ⟨S, hS, (SetLike.coe_subset_coe.2 h).trans hK⟩
  nonempty' := by
    obtain ⟨S, hS⟩ := D.nonempty_supports
    exact ⟨⟨S, D.isClosed_of_mem S hS⟩, S, hS, subset_rfl⟩
  directed' := by
    rintro K ⟨S, hS, hK⟩ L ⟨T, hT, hL⟩
    obtain ⟨W, hW, h⟩ := D.directed S hS T hT
    exact ⟨K ⊔ L, ⟨W, hW, (Set.union_subset_union hK hL).trans h⟩, le_sup_left, le_sup_right⟩

/-- **The cochains with supports in the family are those of the proof.** -/
theorem cochains_supportFamily {E : Type u} [TopologicalSpace E] (D : MilnorShift.ShiftData E)
    (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] (k : ℕ) :
    CohomologyWithSupports.cochains R A (supportFamily D) k = D.proper R A k := by
  ext φ
  constructor
  · rintro ⟨K, ⟨S, hS, hK⟩, h⟩
    exact ⟨S, hS, (supportedIn_iff_isVanishingOn_compl.2
      (mem_relativeCochains_iff_forall.1 h)).mono hK⟩
  · rintro ⟨S, hS, h⟩
    exact ⟨⟨S, D.isClosed_of_mem S hS⟩, ⟨S, hS, subset_rfl⟩,
      mem_relativeCochains_iff_forall.2 (supportedIn_iff_isVanishingOn_compl.1 h)⟩

variable {E : Type} [TopologicalSpace E] (D : MilnorShift.ShiftData E) (k : ℕ)

/-- The cocycles with supports in the family are those of the proof. -/
theorem cocycles_supportFamily : CohomologyWithSupports.cocycles ℚ ℚ (supportFamily D) k =
    D.proper ℚ ℚ k ⊓ LinearMap.ker (singularCoboundary ℚ E ℚ k) :=
  congrArg (· ⊓ LinearMap.ker (singularCoboundary ℚ E ℚ k)) (cochains_supportFamily D ℚ ℚ k)

/-- The coboundaries of the cochains with supports in the family are those of the proof. -/
theorem coboundaries_supportFamily :
    CohomologyWithSupports.coboundaries ℚ ℚ (supportFamily D) k =
      coboundariesOf (D.proper ℚ ℚ) k := by
  cases k with
  | zero => rfl
  | succ m => exact congrArg (Submodule.map _) (cochains_supportFamily D ℚ ℚ m)

/-- The class of a cocycle with supports in the family. -/
def compare :
    D.properCohomology k →ₗ[ℚ] CohomologyWithSupports.cohomology ℚ ℚ (supportFamily D) k :=
  Subquotient.map LinearMap.id (fun _ h => (cocycles_supportFamily D k).ge h)
    fun _ _ h => (coboundaries_supportFamily D k).ge h

/-- **The cohomology with supports of the proof is the official one.** -/
def cohomologyEquiv :
    D.properCohomology k ≃ₗ[ℚ] CohomologyWithSupports.cohomology ℚ ℚ (supportFamily D) k :=
  .ofBijective (compare D k) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
    · obtain ⟨φ, h, rfl⟩ := Subquotient.exists_mk x
      exact (Subquotient.mk_eq_zero_iff h).2 ((coboundaries_supportFamily D k).le
        ((Subquotient.mk_eq_zero_iff ((cocycles_supportFamily D k).ge h)).1 hx))
    · obtain ⟨φ, h, rfl⟩ := Subquotient.exists_mk x
      exact ⟨Subquotient.mk ((cocycles_supportFamily D k).le h), rfl⟩

/-- The preimage of a member of the family under the shift is a member. -/
theorem preimage_mem_supportFamily :
    ∀ K ∈ supportFamily D, K.preimage (D.τ : C(E, E)).continuous ∈ supportFamily D := by
  rintro K ⟨S, hS, hK⟩
  exact ⟨S, hS, fun x hx => (D.τ_mem_iff S hS x).1 (hK hx)⟩

/-- **The shift acts as the official map induced by the shift.** -/
theorem cohomologyEquiv_map (x : D.properCohomology k) :
    cohomologyEquiv D k (D.properCohomologyMap k x) =
      CohomologyWithSupports.map ℚ ℚ (D.τ : C(E, E)) (preimage_mem_supportFamily D) k
        (cohomologyEquiv D k x) := by
  obtain ⟨φ, h, rfl⟩ := Subquotient.exists_mk x
  rfl

/-- **The map to singular cohomology is the official one.** -/
theorem toCohomology_cohomologyEquiv (x : D.properCohomology k) :
    CohomologyWithSupports.toCohomology ℚ ℚ (supportFamily D) k (cohomologyEquiv D k x) =
      D.properCohomologyToCohomology k x := by
  obtain ⟨φ, h, rfl⟩ := Subquotient.exists_mk x
  rfl

end Published2.Links.ShiftData
