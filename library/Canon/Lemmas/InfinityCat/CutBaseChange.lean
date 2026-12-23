import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.DeltaCut

/-!
# Base change of a symmetric monoidal infinity-category along the cut functor

The pullback of a symmetric monoidal infinity-category `q : V ⟶ N(Fin_*)` along the nerve of
the cut functor from the opposite of `Δⁿ` to the pointed finite sets is an infinity-category
with `n` compatible tensor products, with the same underlying infinity-category.

## Main results

* `InfinityCat.isDeltaMonoidal_of_isPullback_cut`: the pullback of a symmetric monoidal
  infinity-category along the cut functor is `Δⁿ`-monoidal.
* `InfinityCat.exists_fibre_iso_of_isPullback_cut`: its fibre over `I` is the fibre over the
  pointed set of the cells of `I`.
* `InfinityCat.exists_deltaUnderlying_iso_of_isPullback_cut`: its underlying
  infinity-category is that of the symmetric monoidal infinity-category.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

variable {n : ℕ} {C V : SSet.{u}} {q : V ⟶ NFin.{u}} {t : C ⟶ V} {p : C ⟶ NDelta.{u} n}

/-- The pullback of a symmetric monoidal infinity-category along the nerve of the cut functor
is an infinity-category with `n` compatible tensor products: it is a coCartesian fibration,
and the cut functor sends the edges of the cells of `I` to the edges `ρ` of the pointed set of
the cells of `I`, so that the Segal condition over `N(Fin_*)` gives the one over the nerve of
the opposite of `Δⁿ`. -/
theorem isDeltaMonoidal_of_isPullback_cut (sq : IsPullback t p q (NDelta.cut.{u} n))
    (hq : IsSymmetricMonoidal q) : IsDeltaMonoidal n p := by
  refine ⟨IsCoCartesianFibration.of_isPullback sq hq.isCoCartesianFibration, fun I => ?_⟩
  obtain ⟨F, hF, hE⟩ := hq.segal (DeltaN.numCells I)
  refine exists_isAssociatedFunctor_of_isPullback_of_eq sq (NDelta.cellEdge I)
    (fun c => NFin.rho (DeltaN.numCells I) (DeltaN.cellEquiv I c))
    (NDelta.cut_cellEdge_edge I) (NDelta.cut_pt I) (fun _ => NDelta.cut_corolla n)
    (fun c => F (DeltaN.cellEquiv I c)) (fun c => hF _) ?_
  have key : (Pi.lift fun c => F (DeltaN.cellEquiv I c)) =
      Pi.lift F ≫ (Pi.reindex (DeltaN.cellEquiv I)
        fun _ => (fibre q (NFin.pt 1) : SSet.{u})).inv := by
    apply Pi.hom_ext
    intro c
    rw [Pi.lift_π, Category.assoc]
    erw [Pi.reindex_inv_π]
    rw [Pi.lift_π]
  rw [key]
  have := hE.iso_comp_iso (Iso.refl _) (Pi.reindex (DeltaN.cellEquiv I)
        fun _ => (fibre q (NFin.pt 1) : SSet.{u})).symm
  simpa using this

/-- The fibre over `I` of the pullback of `q : V ⟶ N(Fin_*)` along the nerve of the cut
functor is isomorphic, by the top map of the square, to the fibre of `q` over the pointed set
`{*, 1, …, i₁ ⋯ iₙ}` of the cells of `I`. -/
theorem exists_fibre_iso_of_isPullback_cut (sq : IsPullback t p q (NDelta.cut.{u} n))
    (I : Fin n → SimplexCategory) :
    ∃ e : (fibre p (NDelta.pt I) : SSet.{u}) ≅
        (fibre q (NFin.pt (DeltaN.numCells I)) : SSet.{u}),
      e.hom ≫ (fibre q (NFin.pt (DeltaN.numCells I))).ι = (fibre p (NDelta.pt I)).ι ≫ t :=
  exists_fibre_iso_of_isPullback sq (NDelta.cut_pt I)

/-- The underlying infinity-category of the pullback of `q : V ⟶ N(Fin_*)` along the nerve of
the cut functor is isomorphic, by the top map of the square, to the underlying
infinity-category of `q`. -/
theorem exists_deltaUnderlying_iso_of_isPullback_cut
    (sq : IsPullback t p q (NDelta.cut.{u} n)) :
    ∃ e : (deltaUnderlying n p : SSet.{u}) ≅ (underlying q : SSet.{u}),
      e.hom ≫ (underlying q).ι = (deltaUnderlying n p).ι ≫ t :=
  exists_fibre_iso_of_isPullback sq (NDelta.cut_corolla n)

end InfinityCat
