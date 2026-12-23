/-
Isotopies that fix a basepoint.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LocalIsotopy
import Canon.Lemmas.FloerAnalysis.Naturality.BasedDiffeomorphism
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Based isotopies

The members of an isotopy of a based manifold that fixes the basepoint are based diffeomorphisms,
and isotopic to the identity as such.

## Main definitions and results

* `FurtherTheory.FloerNaturality.IsIsotopyOn.based`: the members as based diffeomorphisms.
* `FurtherTheory.FloerNaturality.IsIsotopyOn.isIsotopicToId`: they are isotopic to the identity.
-/

noncomputable section

open Set FloerAnalysis
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

variable {X : BasedThreeManifold}

/-- A member of an isotopy which fixes the basepoint. -/
def IsIsotopyOn.based {K : Set X.carrier} {Ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    (hΨ : IsIsotopyOn K {X.basepoint} Ψ) (t : ℝ) : BasedDiffeomorphism X X where
  toDiffeomorph := Ψ t
  preserves := X.orientation.preserves_of_diffeomorph_family Ψ hΨ.contMDiff
    (Diffeomorph.ext hΨ.apply_zero) t
  map_basepoint := hΨ.eq_of_mem t _ rfl

/-- The members of an isotopy from the identity are isotopic to it. -/
theorem IsIsotopyOn.isIsotopicToId {K : Set X.carrier}
    {Ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} (hΨ : IsIsotopyOn K {X.basepoint} Ψ) (t : ℝ) :
    (hΨ.based t).IsIsotopicToId :=
  ⟨hΨ.based 0, hΨ.apply_zero, fun s => hΨ.based (s * t),
    hΨ.contMDiff.comp ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd),
    fun x => congrArg (fun s => Ψ s x) (zero_mul t), fun x => congrArg (fun s => Ψ s x) (one_mul t)⟩

end FurtherTheory.FloerNaturality

end
