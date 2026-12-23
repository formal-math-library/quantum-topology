/-
Spectra on levelwise subsets, as subspectra.
-/
import Canon.Lemmas.CobordismProgram.StableGluing.Restrict
import Canon.Published2.Subspectrum

/-!
# Subspectra

The proofs on the gluing of weak equivalences of spectra form a spectrum from subsets of the levels
of a spectrum, and restrict maps of spectra to such subsets.  These are the official subspectra and
the restrictions of maps to them.

## Main results

* `Published2.Links.SequentialSpectrum.restrict_eq`: the spectrum on levelwise subsets.
* `Published2.Links.SequentialSpectrum.restrictHom_eq`: the restriction of a map.
-/

universe u

open CategoryTheory

namespace Published2.Links.SequentialSpectrum

variable {X Y : _root_.SequentialSpectrum.{u}}

/-- The spectrum of the proofs on the subsets of a subspectrum is that subspectrum. -/
theorem restrict_eq (A : Subspectrum X) :
    CobordismProgram.StableGluing.restrict X A.carrier A.base_mem A.structMap_mem = A.spectrum :=
  rfl

/-- The map of the proofs between the subsets of subspectra is the restriction to them. -/
theorem restrictHom_eq (f : X ⟶ Y) (A : Subspectrum X) (B : Subspectrum Y)
    (h : ∀ n, Set.MapsTo (f.app n) (A.carrier n) (B.carrier n)) :
    CobordismProgram.StableGluing.restrictHom f (hSb := A.base_mem) (hS := A.structMap_mem)
      (hRb := B.base_mem) (hR := B.structMap_mem) h = Subspectrum.restrict f A B h :=
  rfl

end Published2.Links.SequentialSpectrum
