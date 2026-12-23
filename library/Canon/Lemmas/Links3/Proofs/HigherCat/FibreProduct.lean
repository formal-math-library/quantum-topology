/-
The homotopy fibre products of the proofs, with their projections, are the official ones.
-/
import Canon.Bridge.Proofs.HigherCat.HomotopyPullback
import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.PathFibreProduct.FibreHoPullback

/-!
# The projections of a homotopy fibre product in the proofs and officially

The proofs use a path-space model of the homotopy fibre product `X ×ʰ_Z Y` of simplicial sets over
a Kan complex.  It is isomorphic to the official model `HigherCat.hoPullback`, and to the space of
points of the official fibre product of prestacks over every animated algebra, compatibly with both
projections.

## Main results

* `Published3.Links.exists_iso_hoPullback`: the official homotopy fibre product.
* `Published3.Links.exists_iso_points_fibreProduct`: the official fibre product of prestacks.
-/

universe u

open CategoryTheory Simplicial SSet HigherCat

namespace Published3.Links

/-- **The homotopy fibre product of the proofs and its two projections are the official ones.** -/
theorem exists_iso_hoPullback {X Y Z : SSet.{u}} [SSet.KanComplex Z] (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ e : Canon.homotopyFiberProduct f g ≅ hoPullback f g,
      e.hom ≫ hoPullback.fst f g = Bridge.fibreProductFst f g ∧
        e.hom ≫ hoPullback.snd f g = Bridge.fibreProductSnd f g :=
  have := Bridge.isIso_fibreProductComparison f g
  ⟨asIso (Bridge.fibreProductComparison f g), Bridge.fibreProductComparison_fst f g,
    Bridge.fibreProductComparison_snd f g⟩

/-- Two isomorphisms to one object, the first followed by the inverse of the second. -/
private theorem comp_symm_comp {C : Type*} [Category C] {P Q H S : C} (c : P ≅ H) (e : Q ≅ H)
    {p : H ⟶ S} {q : Q ⟶ S} (h : e.hom ≫ p = q) : (c ≪≫ e.symm).hom ≫ q = c.hom ≫ p := by
  simp [← h]

open DerivedGeometry Prestack in
/-- **Over every animated algebra the official fibre product of prestacks and its two projections
are the homotopy fibre product of the proofs and its projections**, for the maps of the spaces of
points over that algebra. -/
theorem exists_iso_points_fibreProduct {k : Type u} [CommRing k] {X U V : Prestack k} (f : X ⟶ V)
    (g : U ⟶ V) (A : (animatedAlgebras k) _⦋0⦌) :
    letI := InfinityCat.kanComplex_fibre_of_leftFibration V.property A
    ∃ e : Limits.pullback (fibreProduct f g).proj (SSet.const (X := Δ[0]) A) ≅
        Canon.homotopyFiberProduct
          (pullbackFibreMap (Hom.points f) (Over.w f.hom) (SSet.const A))
          (pullbackFibreMap (Hom.points g) (Over.w g.hom) (SSet.const A)),
      e.hom ≫ Bridge.fibreProductFst _ _ =
          pullbackFibreMap (Hom.points (fibreProduct.fst f g)) (Over.w _) (SSet.const A) ∧
        e.hom ≫ Bridge.fibreProductSnd _ _ =
          pullbackFibreMap (Hom.points (fibreProduct.snd f g)) (Over.w _) (SSet.const A) := by
  let := InfinityCat.kanComplex_fibre_of_leftFibration V.property A
  have := InfinityCat.pathFibreProduct.isIso_toFibreHoPullback f.hom g.hom A
  obtain ⟨e, h₁, h₂⟩ := exists_iso_hoPullback
    (pullbackFibreMap (Hom.points f) (Over.w f.hom) (SSet.const (X := Δ[0]) A))
    (pullbackFibreMap (Hom.points g) (Over.w g.hom) (SSet.const (X := Δ[0]) A))
  let c := @asIso _ _ _ _ (InfinityCat.pathFibreProduct.toFibreHoPullback f.hom g.hom A) this
  refine ⟨c ≪≫ e.symm, (comp_symm_comp c e h₁).trans ?_, (comp_symm_comp c e h₂).trans ?_⟩
  · erw [asIso_hom, InfinityCat.pathFibreProduct.toFibreHoPullback, hoPullback.mk_fst]
    rfl
  · erw [asIso_hom, InfinityCat.pathFibreProduct.toFibreHoPullback, hoPullback.mk_snd]
    rfl

end Published3.Links
