import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.AndersonSpectrum

/-!
# The Anderson dual of the sphere spectrum is unique

Every homotopy fibre of a map of spectra `Hℂ → I_{ℂˣ}` that is the exponential on `π_0` is
isomorphic to `andersonDual` in the stable homotopy category.

## Main statements

* `FurtherNotions.TheorySpaces.nonempty_iso_andersonDual`
* `FurtherNotions.TheorySpaces.IsExponentialFiber.isAndersonDual`: it is `Iℤ(1)`.
-/

open CategoryTheory SequentialSpectrum

namespace FurtherNotions.TheorySpaces

/-- Two homotopy fibres of exponential maps are isomorphic. -/
theorem IsExponentialFiber.nonempty_iso {J K : SequentialSpectrum.{0}} (hJ : IsExponentialFiber J)
    (hK : IsExponentialFiber K) :
    Nonempty (toHomotopyCategory.obj J ≅ toHomotopyCategory.obj K) := by
  obtain ⟨H, I, θ, ε, f, hH, hI, hf, rfl⟩ := hJ
  obtain ⟨H', I', θ', ε', f', hH', hI', hf', rfl⟩ := hK
  exact CharacterDual.nonempty_iso_fiber hH.1 hI hf hH'.1 hI' hf'

/-- The homotopy fibre of an exponential map is `Iℤ(1)`. -/
theorem IsExponentialFiber.isAndersonDual {J : SequentialSpectrum.{0}} (hJ : IsExponentialFiber J) :
    J.IsAndersonDual 0 := by
  obtain ⟨H, I, θ, ε, f, hH, hI, hf, rfl⟩ := hJ
  exact ⟨H, I, θ, ε, f, hH.1, hH.2, hI, hf, ⟨Iso.refl _⟩⟩

/-- The spectrum `andersonDual` is the homotopy fibre of an exponential map. -/
theorem isExponentialFiber_andersonDual : IsExponentialFiber andersonDual :=
  exists_isExponentialFiber.choose_spec

/-- **Uniqueness of `Iℤ(1)`.** A spectrum that is `Iℤ(1)` is isomorphic to `andersonDual`. -/
theorem nonempty_iso_andersonDual {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual 0) :
    Nonempty (toHomotopyCategory.obj J ≅ toHomotopyCategory.obj andersonDual) := by
  obtain ⟨H, I, θ, ε, f, hH, hθ, hI, hf, ⟨i⟩⟩ := hJ
  obtain ⟨j⟩ := IsExponentialFiber.nonempty_iso ⟨H, I, θ, ε, f, ⟨hH, hθ⟩, hI, hf, rfl⟩
    isExponentialFiber_andersonDual
  exact ⟨i ≪≫ j⟩

end FurtherNotions.TheorySpaces
