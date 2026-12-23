/-
Khovanov homology in all bidegrees together.
-/
import Canon.Lemmas.Khovanov.DeformedFirstPage
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The total Khovanov homology

On a planar diagram the direct sum of the Khovanov homologies in all bidegrees is the homology of
Khovanov's differential on all chains.

## Main results

* `KhovanovB.nonempty_directSum_homology_equiv_totalHomology`: the isomorphism.
* `KhovanovB.finrank_directSum_homology`: the equality of dimensions.
-/

open scoped DirectSum

namespace KhovanovB

open Diagram

variable {D : PD}

/-- **The total Khovanov homology** is the homology of the differential on all chains. -/
theorem nonempty_directSum_homology_equiv_totalHomology (R : Type*) [CommRing R] (hD : D.IsPlanar)
    (o : D.Orientation) :
    Nonempty ((⨁ b : ℤ × ℤ, homology R D o b.1 b.2) ≃ₗ[R]
      (LinearMap.ker (differential R D) ⧸
        (LinearMap.range (differential R D)).submoduleOf (LinearMap.ker (differential R D)))) := by
  have hAB : ∀ (b : ℤ × ℤ) (f : EnhancedState D → R),
      f ∈ homologicalGrading R D o b.1 ⊓ quantumGrading R D o b.2 ↔
        ∀ x, f x ≠ 0 → (x.homologicalDegree o, x.quantumDegree o) = b := by
    intro b f
    rw [Submodule.mem_inf, mem_homologicalGrading_iff_forall, mem_quantumGrading_iff_forall]
    exact ⟨fun H x hx => Prod.ext (H.1 x hx) (H.2 x hx),
      fun H => ⟨fun x hx => congrArg Prod.fst (H x hx), fun x hx => congrArg Prod.snd (H x hx)⟩⟩
  refine ⟨(DFinsupp.mapRange.linearEquiv fun b => ?_).trans
    (DegreeTotal.piecesEquiv (deg := fun x => (x.homologicalDegree o, x.quantumDegree o))
      (P := fun b : ℤ × ℤ => homologicalGrading R D o b.1 ⊓ quantumGrading R D o b.2)
      (e := (Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl ℤ)) hAB fun b f hf =>
        ⟨(differential_mem_gradings hD o).1 _ f hf.1, (differential_mem_gradings hD o).2 _ f hf.2⟩)⟩
  exact ((nonempty_bidegree_equiv_homology o b.1 b.2).some).symm.trans
    (DegreeTotal.subquotientCongr (differential R D) rfl rfl)

/-- Over a field the dimensions are equal. -/
theorem finrank_directSum_homology (F : Type*) [Field F] (hD : D.IsPlanar) (o : D.Orientation) :
    Module.finrank F (⨁ b : ℤ × ℤ, homology F D o b.1 b.2) =
      Module.finrank F (LinearMap.ker (differential F D) ⧸
        (LinearMap.range (differential F D)).submoduleOf (LinearMap.ker (differential F D))) := by
  obtain ⟨e⟩ := nonempty_directSum_homology_equiv_totalHomology F hD o
  exact e.finrank_eq

end KhovanovB
