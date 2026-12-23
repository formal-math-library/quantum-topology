/-
The signs of the listed 4-simplices of an oriented combinatorial 4-manifold are the official ones.
-/
import Canon.Lemmas.Links2.Proofs.Triangulation.OrderedOriented

/-!
# The orientation of a combinatorial 4-manifold as a function of five vertices

The proofs extend the signs of the 4-simplices of an oriented combinatorial 4-manifold to all lists
of five vertices, as the alternating function `M.orientationFunction`.  An official orientation
gives a sign to every listing of the vertices of a 4-simplex of the standard realisation and zero to
all other lists.  The two functions are the same.

## Main result

* `Published2.Links.Triangulation.toFun_officialOrientation`
-/

open Canon.CupOrder

namespace Published2.Links.Triangulation

/-- For every oriented combinatorial 4-manifold `M` of the proofs and all lists of five vertices,
the number `M.orientationFunction g` is the sign of the list under the official orientation of the
standard realisation of `M`. -/
theorem toFun_officialOrientation {V : Type*} [DecidableEq V] [Fintype V]
    (M : Canon.OrientedCombinatorialFourManifold V) (g : Fin 5 → V) :
    ((officialOrientation M).toFun fun i => Finsupp.single (g i) 1 : ℝ) =
      M.orientationFunction g := by
  by_cases h : Function.Injective g ∧ Finset.univ.image g ∈ M.faces
  · obtain ⟨t, π, rfl⟩ := exists_simplex_comp M.toOrderedSimplicialComplex h.1 h.2
    refine (congrArg Int.cast (listingSign_listing M.sign t π)).trans ?_
    rw [Canon.OrientedCombinatorialFourManifold.orientationFunction, altExt_comp, altExt_simplex,
      Int.cast_mul]
  · rw [M.orientationFunction_eq_zero g h, Int.cast_eq_zero]
    refine (officialOrientation M).toFun_eq_zero _ fun hg => h ?_
    obtain ⟨t, π, hπ⟩ := (isOrderedFace_iff _).1 hg
    obtain rfl : g = t.1 ∘ π :=
      funext fun i => Geometry.SimplicialComplex.single_one_injective (congrFun hπ i)
    exact ⟨t.injective.comp π.injective, by
      rw [← Finset.image_image, Finset.image_univ_equiv]; exact t.2.2⟩

end Published2.Links.Triangulation
