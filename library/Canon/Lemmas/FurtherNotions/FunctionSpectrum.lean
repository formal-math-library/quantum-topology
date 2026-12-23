/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.StableHomotopy.Spectrum

/-!
# Function spectra

For a spectrum `X` and a space `K` the spaces of maps `K → X_n` form a spectrum `X^K`. It is the
spectrum of pointed maps from `K` with a disjoint base point to `X`.

## Main definitions

* `FurtherNotions.functionSpectrum`: the spectrum `X^K`.
* `FurtherNotions.functionMap`: the map `X^K → Y^K` of a map of spectra.
-/

open CategoryTheory

noncomputable section

universe u

namespace FurtherNotions

/-- The spectrum `X^K` of maps from a space `K` to a spectrum `X`: its `n`-th space is the space of
continuous maps `K → X_n`, and its structure maps are the pointwise ones. -/
def functionSpectrum (X : SequentialSpectrum.{u}) (K : Type u) [TopologicalSpace K] :
    SequentialSpectrum.{u} where
  space n := C(K, X.space n)
  base n := .const K (X.base n)
  structMap n := ⟨fun p => (X.structMap n).comp ((ContinuousMap.const K p.1).prodMk p.2),
    (ContinuousMap.continuous_postcomp _).comp ContinuousMap.continuous_prodMk_const⟩
  structMap_zero n _ := ContinuousMap.ext fun _ => X.structMap_zero n _
  structMap_one n _ := ContinuousMap.ext fun _ => X.structMap_one n _
  structMap_base n t := ContinuousMap.ext fun _ => X.structMap_base n t

/-- The map `X^K → Y^K` of a map of spectra. -/
def functionMap {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y) (K : Type u) [TopologicalSpace K] :
    functionSpectrum X K ⟶ functionSpectrum Y K where
  app n := ⟨fun g => (SequentialSpectrum.Hom.app f n).comp g, ContinuousMap.continuous_postcomp _⟩
  app_base n := ContinuousMap.ext fun _ => f.app_base n
  app_structMap n t _ := ContinuousMap.ext fun _ => f.app_structMap n t _

end FurtherNotions
