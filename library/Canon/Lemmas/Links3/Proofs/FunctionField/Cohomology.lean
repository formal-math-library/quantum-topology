import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Basic
import Canon.Published3.FunctionField.LatticeFamily

/-!
# The cohomology of a bundle on a curve

For a family of subspaces of a vector space, one for each place of a function field, the adeles, the
two cohomology spaces and the Euler characteristic that are used in the proofs are the official
ones, and so are the families that are vector bundles and the genus.

## Main results

* `Published3.Links.FunctionField.isLatticeFamily_iff`: vector bundles.
* `Published3.Links.FunctionField.adeles_eq`, `Published3.Links.FunctionField.map_boundedAdeles`,
  `Published3.Links.FunctionField.submoduleOf_principalPart`: the adeles, the bounded ones and those
  that are zero in the cohomology.
* `Published3.Links.FunctionField.H0_eq`, `Published3.Links.FunctionField.h1Equiv`,
  `Published3.Links.FunctionField.chi_eq`, `Published3.Links.FunctionField.genus_eq`: the
  cohomology, the Euler characteristic and the genus.
-/

open AlgebraicSet Module

namespace Published3.Links.FunctionField

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  (L : Place k K → Submodule k V)

/-- The lattices of a basis. -/
theorem basisLattice_eq [Module K V] [IsScalarTower k K V] {ι : Type*} (b : Basis ι K V)
    (x : Place k K) :
    CurveField.basisLattice b x = Published3.FunctionField.basisLattice b x := by
  ext v
  simp only [CurveField.mem_basisLattice, Published3.FunctionField.basisLattice, Submodule.mem_iInf,
    Submodule.mem_comap]
  rfl

/-- **Vector bundles** on a curve. -/
theorem isLatticeFamily_iff [Module K V] [IsScalarTower k K V] :
    CurveField.IsLatticeFamily L ↔ Published3.FunctionField.IsLatticeFamily L := by
  simp only [Published3.FunctionField.IsLatticeFamily, ← basisLattice_eq]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **The adeles.** -/
theorem adeles_eq : CurveField.adeles L = Published3.FunctionField.adeles L :=
  rfl

/-- **The bounded adeles**, as functions on the places. -/
theorem map_boundedAdeles : (Published3.FunctionField.boundedAdeles L).map
    (Published3.FunctionField.adeles L).subtype = CurveField.boundedAdeles L :=
  (Submodule.map_comap_subtype _ _).trans (inf_eq_right.2 (CurveField.boundedAdeles_le_adeles L))

/-- **The adeles that are zero in the cohomology.** -/
theorem submoduleOf_principalPart :
    (CurveField.principalPart L).submoduleOf (Published3.FunctionField.adeles L) =
      Published3.FunctionField.trivialAdeles L := by
  refine Submodule.map_injective_of_injective (Submodule.subtype_injective _) ?_
  rw [Published3.FunctionField.trivialAdeles, Submodule.map_sup, map_boundedAdeles]
  simp only [Submodule.submoduleOf, Submodule.map_comap_subtype]
  rw [inf_comm, inf_comm (Published3.FunctionField.adeles L)]
  exact sup_inf_assoc_of_le _ (CurveField.boundedAdeles_le_adeles L)

/-- **The global sections.** -/
theorem H0_eq : CurveField.H0 L = Published3.FunctionField.globalSections L :=
  rfl

/-- **The first cohomology.** -/
def h1Equiv : CurveField.H1 L ≃ₗ[k] Published3.FunctionField.H1 L :=
  Submodule.quotEquivOfEq _ _ (submoduleOf_principalPart L)

/-- **The Euler characteristic.** -/
theorem chi_eq : CurveField.chi L = Published3.FunctionField.eulerCharacteristic L :=
  congrArg (fun n : ℕ => (finrank k (CurveField.H0 L) : ℤ) - n) (h1Equiv L).finrank_eq

/-- **The genus** of a function field. -/
theorem genus_eq : CurveField.genus k K = Published3.FunctionField.genus k K :=
  (h1Equiv _).finrank_eq

end Published3.Links.FunctionField
