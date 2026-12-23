import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Localization
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.ColimitTwoCocycles
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.SSet.ContractibleKan

/-!
# The localization of a two-sphere over `⟨0⟩`

The boundary of the tetrahedron has simply connected geometric realization but is not
contractible: some map from it into the Kan complex of two-cocycles does not extend to the
tetrahedron. Lying over `⟨0⟩`, all of its edges are in `W^⊗`, and none of its localizations is
a point, although a point has the universal property against nerves of categories.

## Main results

* `FoundationalLemmas.LocalizationFibre.isEmpty_total_iso_point`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.LocalizationFibre

/-- The boundary of the tetrahedron over `⟨0⟩`. -/
abbrev sphereProj : (∂Δ[3] : SSet.{0}) ⟶ finPointedNerve.{0} :=
  SSet.const (finStarVertex.{0} 0)

/-- No localization of the boundary of the tetrahedron over `⟨0⟩` is a point: the universal
property detects maps into quasicategories that are not nerves. -/
theorem isEmpty_total_iso_point {W : (underlyingCategory sphereProj) _⦋1⦌ → Prop}
    (L : SymmetricMonoidalLocalization sphereProj W) : IsEmpty (L.total ≅ Δ[0]) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨σ, hσ⟩ := HigherCat.twoCocycles_boundary.2
  have : KanComplex (HigherCat.twoCocycles : SSet.{0}) := HigherCat.kanComplex_twoCocycles
  obtain ⟨g, hg⟩ := CobordismGeneral.Localisation.exists_extension L.isLocalization
    inferInstance σ fun a _ =>
      (InfinityCat.isInvertibleEdge_of_kanComplex (Edge.mk' (σ.app _ a))).nonempty_invStruct
  obtain ⟨H, hH₀, hH₁, -⟩ := InfinityCat.areNaturallyEquivalent_iff_nonempty_iso.2 hg
  let g₀ : Δ[3] ⟶ (HigherCat.twoCocycles : SSet.{0}) :=
    stdSimplex.isTerminalObj₀.from _ ≫ e.inv ≫ g
  have hg₀ : ∂Δ[3].ι ≫ g₀ = SSet.ι₀ ≫ H := by
    rw [hH₀, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (∂Δ[3].ι ≫ stdSimplex.isTerminalObj₀.from _)
        (L.loc ≫ e.hom), Category.assoc, e.hom_inv_id_assoc]
  let h : SSet.Homotopy (∂Δ[3].ι ≫ g₀) σ :=
    SSet.RelativeMorphism.Homotopy.mk H hg₀.symm hH₁ (by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim)
  obtain ⟨τ, hτ⟩ := SSet.exists_extension_of_homotopy ∂Δ[3].ι h ⟨g₀, rfl⟩
  exact hσ τ hτ

end FoundationalLemmas.LocalizationFibre
