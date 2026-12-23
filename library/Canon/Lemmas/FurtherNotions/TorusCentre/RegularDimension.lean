/-
The projective dimension of modules over regular rings.
-/
import Canon.Lemmas.DerivedGeometry.SingularSupport.Devissage.SmoothLocus
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension

/-!
# Projective dimension over regular rings

## Main results

* `FurtherNotions.TorusCentre.hasProjectiveDimensionLT_of_isRegularRing`: over a regular ring of finite
  dimension this bounds the projective dimension.
-/

universe u

open CategoryTheory

namespace FurtherNotions.TorusCentre

/-- Over a regular ring of finite dimension all finite modules have finite projective dimension. -/
theorem hasProjectiveDimensionLT_of_isRegularRing {R : Type u} [CommRing R] [IsRegularRing R]
    {d : ℕ} (hd : ringKrullDim R ≤ d) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    HasProjectiveDimensionLT (ModuleCat.of R M) (d + 1) := by
  refine ((ModuleCat.of R M).hasProjectiveDimensionLE_iff_forall_primeSpectrum d).2 fun p => ?_
  let N := (ModuleCat.of R M).localizedModule p.asIdeal.primeCompl
  have := (ModuleCat.of R M).localizedModule_isLocalizedModule p.asIdeal.primeCompl
  have : Module.Finite (Localization.AtPrime p.asIdeal) N :=
    .of_isLocalizedModule p.asIdeal.primeCompl
      ((ModuleCat.of R M).localizedModuleMkLinearMap p.asIdeal.primeCompl)
  have h := (IsRegularLocalRing.syzygiesFree (Localization.AtPrime p.asIdeal)
    N).hasProjectiveDimensionLT _ N
  refine @hasProjectiveDimensionLT_of_ge _ _ _ N _ (d + 1) (Nat.succ_le_succ ?_) h
  have h1 : _ = ringKrullDim (Localization.AtPrime p.asIdeal) :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal] at h1
  exact_mod_cast h1.trans_le (Ideal.height_le_ringKrullDim_of_isPrime.trans hd)

end FurtherNotions.TorusCentre
