/-
Left Kan extensions along the inclusion of a simplicial subset: first properties.
-/
import Canon.FactorizationHomology.SurfaceHomology
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.OperadicNerveColimit
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Left Kan extensions along the inclusion of a simplicial subset

Let `p : P ⟶ N(Fin_*)` and `q : V ⟶ N(Fin_*)` be maps to the nerve of pointed finite sets and
`D` a simplicial subset of `P`.

* `InfinityCat.ι₀_subcomplexOverCocone`, `InfinityCat.ι₁_subcomplexOverCocone`: the
  tautological cocone on the part of `D` over `m` starts at the projection and ends at `m`.
* `InfinityCat.ι₀_subcomplexOverCocone_comp`: the cocone that a map which is `A` on `D` makes
  on the part of `D` over `m` starts at the diagram of `A`.
* `InfinityCat.exists_isInvertibleEdge_of_isColimitCocone_subcomplexOverCocone`: two maps that
  are `A` on `D` and whose cocones at `m` are colimit cocones have equivalent values at `m`.
* `InfinityCat.isColimitCocone_subcomplexOverCocone_underlyingMap_iff`: for a map `F` over the
  nerve of pointed finite sets, the cocone at `m` of the map between the underlying
  ∞-categories is a colimit cocone exactly when `F` is, at `m`, a left Kan extension of its
  restriction to `D`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

variable {P V : SSet.{u}} {q : V ⟶ NFin.{u}} {p : P ⟶ NFin.{u}}

variable (p) (D : P.Subcomplex) (m : (underlying p : SSet.{u}) _⦋0⦌)

/-- The tautological cocone on the part of `D` over `m` starts at the projection of the
slice. -/
theorem ι₀_subcomplexOverCocone :
    ι₀ ≫ subcomplexOverCocone p D m =
      (subcomplexOver p D m).ι ≫ altSliceOver.forget (yonedaEquiv.symm m) := by
  unfold subcomplexOverCocone
  rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]

/-- The tautological cocone on the part of `D` over `m` ends at `m`. -/
theorem ι₁_subcomplexOverCocone : ι₁ ≫ subcomplexOverCocone p D m = const m := by
  unfold subcomplexOverCocone
  rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]

/-- The projection of the part of `D` over `m` to the part of `D` in the underlying
∞-category. -/
noncomputable def subcomplexOverForget :
    (subcomplexOver p D m : SSet.{u}) ⟶ (D.preimage (underlying p).ι : SSet.{u}) :=
  (D.preimage (underlying p).ι).fromPreimage (altSliceOver.forget (yonedaEquiv.symm m))

/-- The projection of the part of `D` over `m`, followed by the inclusion of the part of `D` in the
underlying ∞-category, is the inclusion of the part of `D` over `m` followed by the forgetful map of
the slice. -/
theorem subcomplexOverForget_ι :
    subcomplexOverForget p D m ≫ (D.preimage (underlying p).ι).ι =
      (subcomplexOver p D m).ι ≫ altSliceOver.forget (yonedaEquiv.symm m) :=
  rfl

/-- The projection of the part of `D` over `m`, followed by the map to `D` from its preimage in the
underlying ∞-category, is the map to `D` from its preimage under the forgetful map of the slice
followed by the inclusion of the underlying ∞-category. -/
theorem subcomplexOverForget_fromPreimage :
    subcomplexOverForget p D m ≫ D.fromPreimage (underlying p).ι =
      D.fromPreimage (altSliceOver.forget (yonedaEquiv.symm m) ≫ (underlying p).ι) :=
  rfl

variable {p D}

/-- The cocone that a map `F` which is `A` on `D` makes on the part of `D` over `m` starts at
the diagram of `A`: it sends a morphism `d ⟶ m` with `d` in `D` to `A(d)`. -/
theorem ι₀_subcomplexOverCocone_comp {A : (D : SSet.{u}) ⟶ V}
    {F : (underlying p : SSet.{u}) ⟶ (underlying q : SSet.{u})}
    (h : (D.preimage (underlying p).ι).ι ≫ F ≫ (underlying q).ι = D.fromPreimage _ ≫ A) :
    ι₀ ≫ (subcomplexOverCocone p D m ≫ F) ≫ (underlying q).ι =
      D.fromPreimage (altSliceOver.forget (yonedaEquiv.symm m) ≫ (underlying p).ι) ≫ A := by
  have h1 : ι₀ ≫ (subcomplexOverCocone p D m ≫ F) ≫ (underlying q).ι =
      subcomplexOverForget p D m ≫ (D.preimage (underlying p).ι).ι ≫ F ≫ (underlying q).ι := by
    rw [← Category.assoc ι₀, ← Category.assoc ι₀, ι₀_subcomplexOverCocone,
      ← subcomplexOverForget_ι]
    simp only [Category.assoc]
  rw [h1, h, ← Category.assoc]
  rfl

/-- Left Kan extensions are unique up to equivalence: two maps that are `A` on `D` and whose
cocones on the part of `D` over `m` are colimit cocones have values at `m` that are joined by
an invertible edge. -/
theorem exists_isInvertibleEdge_of_isColimitCocone_subcomplexOverCocone
    {A : (D : SSet.{u}) ⟶ V} {F G : (underlying p : SSet.{u}) ⟶ (underlying q : SSet.{u})}
    (hF : (D.preimage (underlying p).ι).ι ≫ F ≫ (underlying q).ι = D.fromPreimage _ ≫ A)
    (hG : (D.preimage (underlying p).ι).ι ≫ G ≫ (underlying q).ι = D.fromPreimage _ ≫ A)
    (hFm : IsColimitCocone (subcomplexOverCocone p D m ≫ F) (F.app _ m))
    (hGm : IsColimitCocone (subcomplexOverCocone p D m ≫ G) (G.app _ m)) :
    ∃ e : Edge (F.app _ m) (G.app _ m), IsInvertibleEdge e := by
  refine hFm.exists_isInvertibleEdge hGm ?_
  rw [← cancel_mono (underlying q).ι]
  simpa only [Category.assoc] using
    (ι₀_subcomplexOverCocone_comp m hF).trans (ι₀_subcomplexOverCocone_comp m hG).symm

/-- The map that a map `F` over the nerve of pointed finite sets gives between the underlying
∞-categories is the restriction of `F` on the part of `D`. -/
theorem preimage_ι_comp_underlyingMap (F : P ⟶ V) (h : F ≫ q = p) :
    (D.preimage (underlying p).ι).ι ≫ underlyingMap F h ≫ (underlying q).ι =
      D.fromPreimage (underlying p).ι ≫ D.ι ≫ F := by
  rw [underlyingMap_ι, Subcomplex.fromPreimage_ι_assoc]

/-- For a map `F` over the nerve of pointed finite sets, the cocone that the map between the
underlying ∞-categories makes on the part of `D` over `m` is a colimit cocone exactly when
`F` is, at `m`, a left Kan extension of its restriction to `D`. -/
theorem isColimitCocone_subcomplexOverCocone_underlyingMap_iff (F : P ⟶ V) (h : F ≫ q = p) :
    IsColimitCocone (subcomplexOverCocone p D m ≫ underlyingMap F h)
        ((underlyingMap F h).app _ m) ↔ IsLeftKanExtendedAt q p D F m := by
  constructor
  · intro hF
    exact ⟨_, _, by rw [Category.assoc, underlyingMap_ι], rfl, hF⟩
  · rintro ⟨h', x, he, hx, hcol⟩
    have h1 : h' = subcomplexOverCocone p D m ≫ underlyingMap F h := by
      rw [← cancel_mono (underlying q).ι, he, Category.assoc, underlyingMap_ι]
    have h2 : x = (underlyingMap F h).app _ m := Subtype.ext hx
    rw [← h1, ← h2]
    exact hcol

end InfinityCat
