/-
The branches of a perturbation in another order.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Perturbation

/-!
# Renumbered branches

The branches of a perturbation are continuous up to order, so that they may be listed in another
order for each bare map.

## Main definitions

* `SkeinCount.Perturbation.renumber`: the perturbation with its branches in another order.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {L : Set X}

/-- The perturbation whose branch `k` at the bare map `u` is the branch `π u k` of `Λ`. -/
def renumber (Λ : Perturbation σ J L) (π : BareMap L → Equiv.Perm (Fin Λ.number)) :
    Perturbation σ J L where
  isTamed := Λ.isTamed
  number := Λ.number
  number_pos := Λ.number_pos
  branch u k := Λ.branch u (π u k)
  contMDiff u k := Λ.contMDiff u (π u k)
  isTamed_branch u k := Λ.isTamed_branch u (π u k)
  exists_support := Λ.exists_support.imp fun _ h => ⟨h.1, h.2.1, fun u k => h.2.2 u (π u k)⟩
  branch_isomorphic u v e he h := (Λ.branch_isomorphic u v e he h).elim fun ρ hρ =>
    ⟨(π u).trans (ρ.trans (π v).symm), fun k p x => by simpa using hρ (π u k) p x⟩
  continuity u P O hO hP ε hε := (Λ.continuity u P O hO hP ε hε).mono fun q h hq =>
    (h hq).elim fun ρ hρ => ⟨(π u).trans (ρ.trans (π q.1).symm), fun k p hp x => by
      simpa using hρ (π u k) p hp x⟩

end SkeinCount.Perturbation
