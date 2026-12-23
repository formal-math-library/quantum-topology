import Canon.FurtherNotions.OrthogonalRing

/-!
# Ring spectra with jointly continuous products

The orthogonal ring spectra whose products are continuous for the product topology are orthogonal
ring spectra.

## Main definitions

* `FurtherNotions.ofJointlyContinuous`: the inclusion, as a functor.
-/

open CategoryTheory

namespace FurtherNotions

/-- The inclusion of the ring spectra whose products are continuous for the product topology. -/
def ofJointlyContinuous : OrthogonalRingSpectrum.{0} ⥤ OrthogonalRing where
  obj R :=
    { toMatrixGroupSpectrum := R.toMatrixGroupSpectrum
      μ := R.μ
      ι := R.ι
      kcont_μ n m k h := (R.continuous_μ n m k h).continuousGeneratedBy
      μ_base := R.μ_base
      μ_equivariant := R.μ_equivariant
      μ_assoc := R.μ_assoc
      μ_unit := R.μ_unit
      σ_eq_μ := R.σ_eq_μ
      central := R.central }
  map φ :=
    { toHom := φ.toHom
      f_μ := φ.f_μ
      f_ι := φ.f_ι }

/-- The inclusion is fully faithful. -/
def fullyFaithfulOfJointlyContinuous : ofJointlyContinuous.FullyFaithful where
  preimage φ :=
    { toHom := φ.toHom
      f_μ := φ.f_μ
      f_ι := φ.f_ι }

/-- Its image consists of the ring spectra with jointly continuous products. -/
theorem exists_ofJointlyContinuous_eq_iff (A : OrthogonalRing) :
    (∃ R, ofJointlyContinuous.obj R = A) ↔
      ∀ n m k h, Continuous fun p : A.X n × A.X m => A.μ n m k h p.1 p.2 := by
  refine ⟨fun ⟨R, hR⟩ => hR ▸ R.continuous_μ, fun h => ⟨{ A with continuous_μ := h }, rfl⟩⟩

end FurtherNotions
