/-
The maps of shifts, smash products and infinite loop spaces that a map of spectra induces.
-/
import Canon.CobordismProgram.InfiniteLoop.Proofs.Functoriality
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.LoopSpaces

/-!
# Maps of spectra on shifts, smash products and infinite loop spaces

The proofs give the official constructions on sequential spectra names for their action on a map of
spectra.  Each of these maps is determined by its values on the points of the official spectra.

## Main statements

* `Published2.Links.SequentialSpectrum.eq_spectrumShiftMap_iff`: the shift.
* `Published2.Links.SequentialSpectrum.eq_smashFiniteSetMap_iff`: the smash products with the finite
  pointed sets.
* `Published2.Links.SequentialSpectrum.eq_infiniteLoopGammaMap_iff`: the Γ-space of the infinite
  loop space.
-/

open CategoryTheory HigherCat CobordismProgram

namespace Published2.Links.SequentialSpectrum

variable {E E' : SequentialSpectrum.{0}} (f : E ⟶ E')

/-- **Maps of shifts**: `CobordismProgram.spectrumShiftMap f n` is the only map of the official
shifts `CobordismProgram.spectrumShift` that is `f` itself on every space, for every map `f` of
spectra and every natural number `n`. -/
theorem eq_spectrumShiftMap_iff (n : ℕ) (g : spectrumShift E n ⟶ spectrumShift E' n) :
    g = spectrumShiftMap f n ↔
      ∀ q, SequentialSpectrum.Hom.app g q = SequentialSpectrum.Hom.app f (n + q) :=
  ⟨fun h q => h ▸ rfl, fun h => SequentialSpectrum.hom_ext fun q x => by
    exact DFunLike.congr_fun (h q) x⟩

/-- **Maps of smash products with finite pointed sets**: `CobordismProgram.smashFiniteSetMap f` is
the only map of the official smash products `SequentialSpectrum.smash` with the finite pointed sets
that sends the class of `(x, j)` to the class of `(f x, j)`, for every map `f` of spectra. -/
theorem eq_smashFiniteSetMap_iff (g : smashFiniteSet E ⟶ smashFiniteSet E') :
    g = smashFiniteSetMap f ↔
      ∀ (m : SegalGamma) (q : ℕ) (x : E.space q) (j : Fin ((show ℕ from m) + 1)),
        SequentialSpectrum.Hom.app (g.app m) q (E.smashMk _ 0 q (x, j)) =
          E'.smashMk _ 0 q (SequentialSpectrum.Hom.app f q x, j) := by
  refine ⟨fun h m q x j => h ▸ rfl, fun h => NatTrans.ext (funext fun m =>
    SequentialSpectrum.hom_ext fun q => Quot.ind fun p => ?_)⟩
  exact h m q p.1 p.2

/-- **Maps of Γ-spaces of infinite loop spaces**: `CobordismProgram.infiniteLoopGammaMap f` is the
map of the official Γ-spaces `CobordismProgram.infiniteLoopGamma` whose value at `⟨m⟩` is the
official functor `CobordismProgram.infiniteLoop` on the map `E ∧ ⟨m⟩ ⟶ E' ∧ ⟨m⟩` that sends the
class of `(x, j)` to the class of `(f x, j)`, for every map `f` of spectra. -/
theorem eq_infiniteLoopGammaMap_iff (g : infiniteLoopGamma E ⟶ infiniteLoopGamma E') :
    g = infiniteLoopGammaMap f ↔
      ∀ (m : SegalGamma) (h : (smashFiniteSet E).obj m ⟶ (smashFiniteSet E').obj m),
        (∀ (q : ℕ) (x : E.space q) (j : Fin ((show ℕ from m) + 1)),
          SequentialSpectrum.Hom.app h q (E.smashMk _ 0 q (x, j)) =
            E'.smashMk _ 0 q (SequentialSpectrum.Hom.app f q x, j)) →
          g.app m = infiniteLoop.map h := by
  refine ⟨?_, fun h => NatTrans.ext (funext fun m => h m _ fun q x j => rfl)⟩
  rintro rfl m h hh
  refine congrArg infiniteLoop.map (SequentialSpectrum.hom_ext fun q => Quot.ind fun p => ?_)
  exact (hh q p.1 p.2).symm

end Published2.Links.SequentialSpectrum
