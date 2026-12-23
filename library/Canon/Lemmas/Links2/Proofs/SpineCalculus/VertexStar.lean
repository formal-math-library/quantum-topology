/-
The star of a vertex of a quasi-regular triangulation.
-/
import Canon.Lemmas.Links2.GluedTetrahedra.OpenStar
import Canon.Lemmas.SpineCalculus.Moves.Star

/-!
# The star of a vertex of a quasi-regular triangulation

The proofs take the star of a point of a quasi-regular triangulation as a finite set of tetrahedra.
These are the tetrahedra whose interiors lie in the official star of that point.

## Main results

* `Published2.Links.SpineCalculus.coe_vertexStar`
-/

open TuraevViro

namespace Published2.Links.SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **The star of a point.**  The tetrahedra that the proofs put in the star of a point `v` are
those whose interiors lie in the official star of `v`, also when `v` is no vertex. -/
theorem coe_vertexStar (hT : T.IsQuasiRegular) (v : M) :
    (SpineCalculus.vertexStar hT v : Set T.Tet) =
      {t | ∀ y : TuraevViro.truncatedTetrahedron (T.ideal t), (∀ a, 0 < (y : Fin 4 → ℝ) a) →
        T.tetrahedronMap t y ∈ GluedStar.openStar T v} := by
  ext t
  have h := GluedStar.interior_subset_openStar_iff T v (t := t) Finset.univ_nontrivial
  simp only [Finset.mem_univ, iff_true, true_and] at h
  rw [Finset.mem_coe, SpineCalculus.mem_vertexStar, Set.mem_ofPred_eq, h]
  refine exists_congr fun a => ⟨fun h => ⟨_, rfl, h⟩, ?_⟩
  rintro ⟨x, hx, h⟩
  rw [← h]
  exact congrArg (T.tetrahedronMap t) (Subtype.ext hx.symm)

end Published2.Links.SpineCalculus
