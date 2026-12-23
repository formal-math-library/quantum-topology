import Canon.CobordismProgram.BaseChange.Proofs.ThomInvariance
import Canon.Published2.MadsenTillmann
import Canon.Published2.Spectrum.Shift

/-!
# The maps of shifted Madsen–Tillmann spectra

A map `f` of base spaces induces a map of Madsen–Tillmann spectra. The proofs use it after a shift
of both spectra. It is the official shift of the official map.
-/

open CobordismProgram

namespace Published2.Links.MadsenTillmann

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (θ : C(X, TopCat.infiniteGrassmannian d))

/-- **The map of shifted spectra is the shift of the official map**, for every map `f` of base
spaces and every shift by a natural number `j`. -/
theorem shift_map_map (j : ℕ) (f : C(Y, X)) :
    (Published2.Spectrum.shift j).map (Published2.MadsenTillmann.map θ f) =
      CobordismProgram.MadsenTillmann.pullbackMap θ j f :=
  SequentialSpectrum.hom_ext fun _ => Quot.ind fun a => by cases a <;> rfl

end Published2.Links.MadsenTillmann
