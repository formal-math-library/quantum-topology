/-
The foam of an orbifold datum in the 3-sphere, drawn in one chart.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Removal

/-!
# The foam in the 3-sphere in one chart

The foam dual to the boundary of the 4-simplex has a ribbonisation that is drawn in space and put
into the 3-sphere by one chart of all of space.  So its number in a Reshetikhin–Turaev theory is
that of a ribbon graph in space.

## Main results

* `DefectTQFT.SphereDual.exists_isRibbonisation_nhd_eq_univ`
-/

open BordismB CategoryTheory MonoidalCategory DefectTQFT.SpecialOrbifoldDatum Set

universe w v u

namespace DefectTQFT.SphereDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The foam of a datum dual to the boundary of the 4-simplex has a ribbonisation in one chart**
of all of space. -/
theorem exists_isRibbonisation_nhd_eq_univ (D : SpecialOrbifoldDatum k θ)
    (A A' : Set (DGGPR.MarkedPoint C ExtendedSurface.empty.surface)) :
    ∃ G : DGGPR.CobordismGraph (S := emptySurface A) (S' := emptySurface A') (BordismB.sphere 2),
      G.nhd = univ ∧ D.IsRibbonisation (R := emptySurface A) (R' := emptySurface A')
        SphereModel.bordism (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel SphereModel.bordism)
        (D.pointLabel SphereModel.bordism) G := by
  choose f hf using exists_mk_eq_pointLabel D
  obtain ⟨K, line, point, hs, hm, ha⟩ :=
    exists_isAlongDual_inSphere_of_colours A A' (fun _ => D.T) f
  obtain ⟨G, hG, h, -⟩ := exists_isRibbonisation_nhd_eq D (m := fun _ => ⟨D.T, D.bimodule⟩)
    (N := fun e => RibbonDiagramB.coupon _ _ (D.discLabel SphereModel.bordism e))
    (fun _ _ _ _ _ h _ _ => h) hs hm fun c => (ha c).trans (hf _)
  exact ⟨G, hG, h⟩

end DefectTQFT.SphereDual
