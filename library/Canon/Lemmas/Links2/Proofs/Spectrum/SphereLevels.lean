/-
The infinite loop spaces of the smash products of a spectrum with spheres.
-/
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Interchange.SphereLevels
import Canon.Lemmas.Links2.SphereSmash

/-!
# The infinite loop spaces of the suspensions of a spectrum

The program on cobordisms takes the smash product of a spectrum with the cube modulo its boundary,
and appends coordinates to the cube to make the infinite loop spaces of these smash products into a
spectrum. The official smash product with a sphere is an iterated suspension. The two smash products
are naturally isomorphic, and so are the two spectra of infinite loop spaces.

## Main definitions

* `Published2.Links.SphereLevels.smashIso`: the isomorphism of the two smash products.
* `Published2.Links.SphereLevels.spectrumIso`: the isomorphism of the two spectra.
* `Published2.Links.SphereLevels.functorIso`: the isomorphism of the two functors.

## Main results

* `Published2.Links.SphereLevels.smashIso_naturality`: the maps of smash products agree.
-/

open CategoryTheory Limits MonoidalCategory Simplicial CobordismProgram
open Published2.SphereSmash (cubeIso join)

noncomputable section

namespace Published2.Links.SphereLevels

/-- The iterated suspension of a spectrum is its smash product with the cube modulo the boundary. -/
def smashIso (m : ℕ) (E : SequentialSpectrum.{0}) :
    (Published2.Spectrum.sphereSmash m).obj E ≅ CobordismProgram.sphereSmash E m :=
  (cubeIso m).app E

/-- The isomorphism carries the maps of iterated suspensions to the maps of smash products. -/
theorem smashIso_naturality (m : ℕ) {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') :
    (Published2.Spectrum.sphereSmash m).map f ≫ (smashIso m E').hom =
      (smashIso m E).hom ≫ CobordismProgram.sphereSmashMap f m :=
  (cubeIso m).hom.naturality f

variable (E : SequentialSpectrum.{0})

/-- The infinite loop spaces of the smash products with the cubes, with the structure maps that the
maps joining a coordinate to a cube induce. -/
abbrev joined : SSet.Spectrum.{0} :=
  LoopLevels.spectrum (CobordismProgram.sphereSmash E) (join E)

/-- These structure maps append a coordinate to the cube. -/
theorem joined_σ (m : ℕ) : (joined E).σ m = CobordismProgram.sphereLevels.structureMap E m := by
  ext k ⟨y, e⟩
  obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop y
  refine Eq.trans ?_ (CobordismProgram.sphereLevels.structureMap_ι E m q x e).symm
  exact (congrArg (fun g => g.app k (x, e)) ((LoopLevels.ι _ (join E) q).σ m)).symm

/-- The map of spectra that the isomorphisms of the smash products induce. -/
def toJoined : Published2.Spectrum.sphereLevels.obj E ⟶ joined E :=
  LoopLevels.map (fun m => (smashIso m E).hom) fun _ => Category.id_comp _

/-- The map of spectra that the inverses of these isomorphisms induce. -/
def ofJoined : joined E ⟶ Published2.Spectrum.sphereLevels.obj E :=
  LoopLevels.map (fun m => (smashIso m E).inv) fun m => by
    refine (Iso.comp_inv_eq _).2 (Eq.symm ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ join E m)
      (SequentialSpectrum.suspensionFunctor.mapIso (smashIso m E)).inv_hom_id).trans
        (Category.id_comp _))

/-- The isomorphism of the two spectra of infinite loop spaces. -/
def spectrumIso :
    Published2.Spectrum.sphereLevels.obj E ≅ CobordismProgram.sphereLevels.spectrum E where
  hom := SSet.Spectrum.Hom.mk (fun m => infiniteLoop.map (smashIso m E).hom) (toJoined E).base
    fun m => ((toJoined E).σ m).trans (congrArg (_ ≫ ·) (joined_σ E m))
  inv := SSet.Spectrum.Hom.mk (fun m => infiniteLoop.map (smashIso m E).inv) (ofJoined E).base
    fun m => (congrArg (· ≫ _) (joined_σ E m)).symm.trans ((ofJoined E).σ m)
  hom_inv_id := SSet.Spectrum.Hom.ext (funext fun m =>
    (infiniteLoop.mapIso (smashIso m E)).hom_inv_id)
  inv_hom_id := SSet.Spectrum.Hom.ext (funext fun m =>
    (infiniteLoop.mapIso (smashIso m E)).inv_hom_id)

/-- The isomorphism of the two functors that send a spectrum to the spectrum of infinite loop
spaces. -/
def functorIso : Published2.Spectrum.sphereLevels ≅ CobordismProgram.sphereLevels :=
  NatIso.ofComponents spectrumIso fun f => SSet.Spectrum.Hom.ext (funext fun m =>
    (infiniteLoop.map_comp _ _).symm.trans
      ((congrArg infiniteLoop.map (smashIso_naturality m f)).trans (infiniteLoop.map_comp _ _)))

end Published2.Links.SphereLevels
