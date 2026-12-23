import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.GammaMapping
import Canon.Published2.RepresentableGamma

/-!
# The representable Γ-spaces and the maps out of their spectra

The proofs on invertible field theories use the discrete Γ-space of the pointed maps out of `⟨r⟩`,
its spectrum, and the Γ-space of the maps from these spectra to a spectrum.  They are isomorphic to
the official ones, which differ from them only in a lift of the sets of pointed maps to a universe.

## Main results

* `Published2.Links.RepresentableGamma.gammaSpaceIso`: the Γ-spaces.
* `Published2.Links.RepresentableGamma.spectrumIso`,
  `Published2.Links.RepresentableGamma.spectrumIso_naturality`: their spectra and the maps between
  them.
* `Published2.Links.RepresentableGamma.mappingIso`: the Γ-spaces of maps to an Ω-spectrum.
-/

noncomputable section

open CategoryTheory CobordismProgram HigherCat Opposite

namespace Published2.Links.RepresentableGamma

/-- The Γ-space of the pointed maps out of `⟨r⟩` in the proofs is isomorphic to the official
representable Γ-space. -/
def gammaSpaceIso (r : SegalGamma) :
    representableGamma r ≅ RepresentableGamma.gammaSpace.obj (op r) :=
  Functor.isoWhiskerLeft (coyoneda.obj (op r))
    (Functor.isoWhiskerRight uliftFunctorTrivial.symm discrete)

/-- The isomorphism of the Γ-spaces is natural in the finite pointed set. -/
theorem gammaSpaceIso_naturality {r s : SegalGamma} (f : r ⟶ s) :
    representableGammaMap f ≫ (gammaSpaceIso r).hom =
      (gammaSpaceIso s).hom ≫ RepresentableGamma.gammaSpace.map f.op :=
  rfl

/-- The spectrum of the pointed maps out of `⟨r⟩` in the proofs is isomorphic to the official
spectrum of the representable Γ-space. -/
def spectrumIso (r : SegalGamma) :
    representableSpectrum r ≅ RepresentableGamma.spectrum.obj (op r) :=
  deloopingSpectrumSSetFunctor.mapIso (gammaSpaceIso r)

/-- The map of spectra of a pointed map in the proofs is the official one. -/
theorem spectrumIso_naturality {r s : SegalGamma} (f : r ⟶ s) :
    representableSpectrumMap f ≫ (spectrumIso r).hom =
      (spectrumIso s).hom ≫ RepresentableGamma.spectrum.map f.op :=
  (deloopingSpectrumSSetFunctor.map_comp _ _).symm.trans <|
    (congrArg deloopingSpectrumSSetFunctor.map (gammaSpaceIso_naturality f)).trans
      (deloopingSpectrumSSetFunctor.map_comp _ _)

/-- The space of maps from an isomorphic spectrum. -/
def restrictionIso {E E' : SSet.Spectrum.{0}} (e : E ≅ E') (K : SSet.Spectrum.{0}) :
    coherentMapsSpace E K ≅ coherentMapsSpace E' K where
  hom := coherentMapsSpace.restriction e.inv K
  inv := coherentMapsSpace.restriction e.hom K
  hom_inv_id := by
    rw [← coherentMapsSpace.restriction_comp, e.hom_inv_id, coherentMapsSpace.restriction_id]
  inv_hom_id := by
    rw [← coherentMapsSpace.restriction_comp, e.inv_hom_id, coherentMapsSpace.restriction_id]

/-- The Γ-space of the maps to an Ω-spectrum `K` in the proofs is isomorphic to the official one, by
composition with the isomorphisms of the spectra of the representable Γ-spaces, and naturally in
`K`. -/
def mappingIso : SSet.Spectrum.IsOmegaSpectrum.ι ⋙ mappingGamma ≅ RepresentableGamma.mapping :=
  NatIso.ofComponents (fun K => NatIso.ofComponents (fun r => restrictionIso (spectrumIso r) K.obj)
    fun {r s} f => by
      have h : (spectrumIso s).inv ≫ representableSpectrumMap f =
          RepresentableGamma.spectrum.map f.op ≫ (spectrumIso r).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, spectrumIso_naturality]
      exact (coherentMapsSpace.restriction_comp _ _ _).symm.trans
        ((congrArg (coherentMapsSpace.restriction · K.obj) h).trans
          (coherentMapsSpace.restriction_comp _ _ _)))
    fun {K L} h => NatTrans.ext <| funext fun r =>
      (coherentMapsSpace.restriction_map (spectrumIso r).inv h.hom).symm

end Published2.Links.RepresentableGamma
