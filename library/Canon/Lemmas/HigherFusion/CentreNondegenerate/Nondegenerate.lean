/-
The Drinfeld centre of a fusion 2-category is nondegenerate.
-/
import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Existence
import Canon.Lemmas.HigherFusion.CentreNondegenerate.BosonicBoundary
import Canon.Lemmas.HigherFusion.CentreNondegenerate.FermionicBoundary
import Canon.Lemmas.HigherFusion.CentreNondegenerate.Lines
import Canon.Lemmas.HigherFusion.CentreNondegenerate.MinimalBoundary
import Canon.Lemmas.HigherFusion.CentreNondegenerate.Recognition
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.PresentedCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.IsingMonodromy
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.Presentation

/-!
# Centres are nondegenerate

Let `Z` be the Drinfeld centre of a fusion 2-category over `ℂ`. Its sylleptic centre has an object
over the unit, whose compatible endomorphisms are sums of copies of the identity. The fusion
2-category can be replaced by one whose unit has no nontrivial simple endomorphism but at most a
fermion. Read over this one, every object of the sylleptic centre is covered by compatible
1-morphisms from the object over the unit. So the sylleptic centre is that of 2-vector spaces.

* `HigherFusion.CentreNondegenerate.isNondegenerate_of_isLinearDrinfeldCentre`: the theorem.
-/

universe w v u

open CategoryTheory Bicategory TensorCat FurtherProofs.EmergentFermions

namespace HigherFusion.CentreNondegenerate

variable {Z : Type u} [Bicategory.{w, v} Z] [∀ a b : Z, Preadditive (a ⟶ b)]
  [∀ a b : Z, Linear ℂ (a ⟶ b)] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {C : Type 1} [Bicategory.{0, 1} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear ℂ (a ⟶ b)] {MC : MonoidalBicategory C}

/-- **The Drinfeld centre of a fusion 2-category is nondegenerate.** -/
theorem isNondegenerate_of_isLinearDrinfeldCentre (hC : IsFusionTwoCategory ℂ MC)
    (h : IsLinearDrinfeldCentre Br ℂ MC) : IsNondegenerate ℂ Br := by
  obtain ⟨a₀, ha⟩ := Supplements.SyllepticCentre.exists_isUnitObject Br
  have ha₀ : a₀.obj = MZ.tensorUnit.unit := ha.1
  have hl {f : a₀.obj ⟶ a₀.obj} := exists_ne_zero_of_isCompatible hC h ha₀ (f := f)
  refine isNondegenerate_of_reach (isFusionTwoCategory_of_isLinearDrinfeldCentre hC h) a₀ ha
    (fun f => hl) (fun a e he r => ?_) (exists_finrank_syllepticCentre hC h)
  obtain ⟨D, _, _, _, MD, hD, hZ, hΩ | ⟨⟨T, hT, hT'⟩, S, hS, h2, hP⟩⟩ :=
    exists_minimal_boundary hC h
  · exact exists_isCompatible_of_simple_iso hD hZ hΩ ha₀ a e he r
  · obtain ⟨M, _, _, _, _, _, F, ⟨P⟩, _, σ, hσ', hσ, hm, hall⟩ := exists_lineCrossing_monodromy
    have : MonoidalPreadditive M := IsMultitensor.monoidalPreadditiveB (k := ℂ)
    have : MonoidalLinear ℂ M := IsMultitensor.monoidalLinear (k := ℂ)
    have hF : F.IsIsing := ⟨σ, hσ', hσ, hall⟩
    obtain ⟨Ψ, hΨ, hs⟩ := exists_isFermion_of_hasPointParticles hP hS h2
    obtain ⟨d, ⟨p⟩⟩ := exists_presentation P hF hD hΨ hs
    obtain ⟨-, -, K, hK, hKl⟩ := id hZ
    obtain ⟨U, s, μ, m, h'⟩ := p.exists_isMarkedCentre hF hD hK hKl
    exact exists_isCompatible_of_isMarkedCentre h' hZ hT hT' ha₀ (fun _ => hl) a e he r

end HigherFusion.CentreNondegenerate
