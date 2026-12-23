import Canon.Lemmas.Links2.Proofs.Hyperbolic.IdealSphere
import Canon.Lemmas.Links2.Proofs.Hyperbolic.StraightVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.StraightCycle
import Canon.Published2.ChainVolume

/-!
# Volumes of group chains

A group that acts on hyperbolic 3-space turns the simplices of the group into straight simplices.
The proofs add up their signed volumes with `Canon.UpperHalfSpace3.cycleVolume`, in which the base
point is a Hermitian form, and officially `Published2.ChainVolume.chainVolume` does so, in which it
is a vector of Minkowski space.  The forms are oriented in the other way, so the first volume is
minus the second, for every action, every integral chain and every base point.

## Main result

* `Published2.Links.ChainVolume.cycleVolume_eq_neg`
-/

open Canon Canon.UpperHalfSpace3 Published2.ChainVolume Published2.LorentzModel
open Published2.Links.IdealSphere (toMinkowski toMinkowski_formAction)
open Published2.Links.StraightVolume (formVector formVector_apply straightVolume_eq_neg)

namespace Published2.Links.ChainVolume

/-- The coordinates of the form with a given vector. -/
theorem formVector_toMinkowski (x : Fin 4 → ℝ) : formVector (toMinkowski x) = x :=
  (formVector_apply _).trans (toMinkowski.symm_apply_apply x)

/-- **The two volumes of a chain of a group differ by the sign.**  This holds for every action `ρ`
by isometries, which the first volume takes on the other model of the upper half-space, for every
chain `z` with integral coefficients and for every base point, given as a form `P`. -/
theorem cycleVolume_eq_neg {Γ : Type*} [Group Γ]
    (ρ : Γ →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)) (z : (Fin 4 → Γ) →₀ ℤ)
    (P : Fin 4 → ℝ) :
    cycleVolume (Hyperbolic.isometryGroupEquiv.toMonoidHom.comp ρ) z P =
      -chainVolume ρ (toMinkowski P) z := by
  rw [chainVolume, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h (i : Fin 4) : formAction (Hyperbolic.isometryGroupEquiv (ρ (s i))) P =
      formVector ((lorentzRepresentation (ρ (s i))).1 (toMinkowski P)) := by
    rw [← toMinkowski_formAction, formVector_toMinkowski]
  refine (congrArg (fun w => (z s : ℝ) * straightVolume w) (funext h)).trans ?_
  rw [straightVolume_eq_neg, mul_neg, zsmul_eq_mul]

end Published2.Links.ChainVolume
