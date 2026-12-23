/-
Cones on spectra and products of spectra in the proofs are the official ones.
-/
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Invariance
import Canon.Published2.Spectrum.Cone
import Canon.Published2.Spectrum.Product

/-!
# Cones and products of spectra

The proofs factor a map of spectra of simplicial sets through the product of its target with the
cone on its source.  The product, its projection and its section are the official ones, and so is
the cone, up to the isomorphism that keeps the inclusion of the spectrum.

## Main results

* `Published2.Links.Spectrum.prod_eq`, `prodFst_eq`, `prodInl_eq`: the product.
* `Published2.Links.Spectrum.coneIso`, `incl_comp_coneIso`: the cone.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

noncomputable section

namespace Published2.Links.Spectrum

variable (E W : SSet.Spectrum.{u})

/-- The product of two spectra in the proofs is the official one. -/
theorem prod_eq : CobordismProgram.SpectrumCone.prod E W = SpectrumProduct.product E W :=
  rfl

/-- The projection of a product is the official one. -/
theorem prodFst_eq : CobordismProgram.SpectrumCone.prodFst E W = SpectrumProduct.fst E W :=
  rfl

/-- The inclusion of the first factor in a product is the official one. -/
theorem prodInl_eq : CobordismProgram.SpectrumCone.prodInl E W = SpectrumProduct.inl E W :=
  rfl

/-- The cone on a spectrum in the proofs is isomorphic to the official one: the classes of the pairs
of a simplex and a time correspond. -/
def coneIso : CobordismProgram.SpectrumCone.obj E ≅ SpectrumCone.cone E where
  hom := SSet.Spectrum.Hom.mk
    (fun n =>
      { app k := TypeCat.ofHom (Quot.map id fun _ _ h => Or.inr h)
        naturality k l θ := by
          ext ⟨p⟩
          rfl })
    (fun n => by
      ext k
      rfl)
    (fun n => by
      ext k ⟨⟨p⟩, t⟩
      rfl)
  inv := SSet.Spectrum.Hom.mk
    (fun n =>
      { app k := TypeCat.ofHom (Quot.lift (Quot.mk _) fun _ _ h =>
          h.elim (congrArg _) fun h => Quot.sound h)
        naturality k l θ := by
          ext ⟨p⟩
          rfl })
    (fun n => by
      ext k
      rfl)
    (fun n => by
      ext k ⟨⟨p⟩, t⟩
      rfl)
  hom_inv_id := SSet.Spectrum.Hom.ext <| funext fun n => by
    ext k ⟨p⟩
    rfl
  inv_hom_id := SSet.Spectrum.Hom.ext <| funext fun n => by
    ext k ⟨p⟩
    rfl

/-- The isomorphism of the two cones keeps the inclusion of the spectrum. -/
theorem incl_comp_coneIso :
    CobordismProgram.SpectrumCone.incl E ≫ (coneIso E).hom = SpectrumCone.incl E :=
  rfl

end Published2.Links.Spectrum
