import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.DiscretePullback
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Vertices of a symmetric monoidal n-fold Segal space and its Segal maps

The Segal map of a symmetric monoidal n-fold Segal space `D`, from a level of the value at
`⟨m⟩` to the `m`-fold product of the same level of the value at `⟨1⟩`, is a weak homotopy
equivalence, hence a bijection on connected components. On vertices this says that every
tuple of vertices is reached up to connected components, and that two vertices with the same
components lie in one connected component.

## Main statements

* `HigherCat.pi_vertex_ext`, `HigherCat.piVertex`: the vertices of a product of simplicial
  sets are the tuples of vertices.
* `HigherCat.IsSymmetricMonoidal.exists_vertex_segal`: a vertex with given components, up to
  connected components.
* `HigherCat.IsSymmetricMonoidal.π₀_mk_eq_of_segal`: vertices with equal components lie in
  one connected component.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

section PiVertex

variable {J : Type} (X : J → SSet.{u}) [HasProduct X]

/-- A vertex of a product of simplicial sets is determined by its components. -/
theorem pi_vertex_ext {v w : (∏ᶜ X) _⦋0⦌}
    (h : ∀ j, (Pi.π X j).app _ v = (Pi.π X j).app _ w) : v = w := by
  apply SSet.yonedaEquiv.symm.injective
  refine Limits.Pi.hom_ext _ _ fun j => ?_
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h j]

/-- The vertex of a product of simplicial sets with given components. -/
noncomputable def piVertex (d : ∀ j, (X j) _⦋0⦌) : (∏ᶜ X) _⦋0⦌ :=
  SSet.yonedaEquiv (Pi.lift fun j => SSet.yonedaEquiv.symm (d j))

/-- The components of the vertex of a product with given components. -/
theorem π_app_piVertex (d : ∀ j, (X j) _⦋0⦌) (j : J) :
    (Pi.π X j).app _ (piVertex X d) = d j := by
  rw [piVertex, ← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]

end PiVertex

variable {n : ℕ} {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- In a symmetric monoidal n-fold Segal space every tuple of vertices of a level of the
value at `⟨1⟩` is, up to connected components, the tuple of the images under the Segal
morphisms of a vertex of the same level of the value at `⟨m⟩`. -/
theorem IsSymmetricMonoidal.exists_vertex_segal (hD : IsSymmetricMonoidal D) (m : ℕ)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (d : Fin m → ((D.obj (1 : ℕ)).obj k) _⦋0⦌) :
    ∃ t : ((D.obj m).obj k) _⦋0⦌, ∀ β : Fin m,
      SSet.π₀.mk (((D.map (SegalGamma.segalMorphism m β)).app k).app _ t) =
        SSet.π₀.mk (d β) := by
  obtain ⟨c, hc⟩ := (hD.2 m k).bijective_mapπ₀.2
    (SSet.π₀.mk (piVertex (fun _ : Fin m => (D.obj (1 : ℕ)).obj k) d))
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨t, fun β => ?_⟩
  have h := congrArg (SSet.mapπ₀ (Pi.π (fun _ : Fin m => (D.obj (1 : ℕ)).obj k) β)) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, π_app_piVertex, ← NatTrans.comp_app_apply,
    Pi.lift_π] at h
  exact h

/-- In a symmetric monoidal n-fold Segal space two vertices of a level of the value at `⟨m⟩`
with the same images under all the Segal morphisms lie in one connected component. -/
theorem IsSymmetricMonoidal.π₀_mk_eq_of_segal (hD : IsSymmetricMonoidal D) (m : ℕ)
    (k : (Fin n → SimplexCategory)ᵒᵖ) {w w' : ((D.obj m).obj k) _⦋0⦌}
    (h : ∀ β : Fin m, ((D.map (SegalGamma.segalMorphism m β)).app k).app _ w =
      ((D.map (SegalGamma.segalMorphism m β)).app k).app _ w') :
    SSet.π₀.mk w = SSet.π₀.mk w' := by
  apply (hD.2 m k).bijective_mapπ₀.1
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine congrArg SSet.π₀.mk (pi_vertex_ext _ fun β => ?_)
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, Pi.lift_π]
  exact h β

end HigherCat
