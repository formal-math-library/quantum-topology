/-
The cusps of the proofs are the parabolic fixed points, with the action of the group on them.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.Published2.KleinianCusps

/-!
# The cusps of a complete structure as points at infinity

The proofs about the Bloch invariant use the type `Hyperbolic.CompleteStructure.Cusp S` of the cusps
of a complete hyperbolic structure `S`. Its points are the points of the sphere at infinity with the
official property `Hyperbolic.IsParabolicFixedPoint`. The group of `S` acts on them by the official
action `Published2.KleinianCusps.cuspAction`, that is, by the Möbius transformations
`Hyperbolic.moebiusAtInfinity` of the sphere at infinity.

## Main results

* `Published2.Links.ParabolicPoints.exists_cusp_iff`: a point of the sphere at infinity is a cusp of
  the proofs exactly when it is a parabolic fixed point of the group.
* `Published2.Links.ParabolicPoints.cuspAction_eq`: the action on the cusps is the official one.
* `Published2.Links.ParabolicPoints.coe_cuspAction_smul`: it is the official Möbius transformation
  of any matrix of the isometry.
-/

open Hyperbolic
open scoped MatrixGroups

namespace Published2.Links.ParabolicPoints

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- **The cusps of the proofs are the parabolic fixed points**, for every complete structure. -/
theorem exists_cusp_iff (p : OnePoint ℂ) :
    (∃ c : S.Cusp, (c : OnePoint ℂ) = p) ↔ IsParabolicFixedPoint S.Γ p :=
  ⟨fun ⟨c, hc⟩ => hc ▸ c.2, fun h => ⟨⟨p, h⟩, rfl⟩⟩

/-- A cusp of the proofs is determined by its point of the sphere at infinity. -/
theorem cusp_ext {c d : S.Cusp} (h : (c : OnePoint ℂ) = d) : c = d :=
  Subtype.ext h

variable {S}

/-- **The group acts on its cusps by Möbius transformations.** In the action
`Hyperbolic.CompleteStructure.cuspAction` of the proofs an element `γ` of the group of an oriented
complete structure carries the cusp `c` to its image under the official
`Hyperbolic.moebiusAtInfinity A`, for every matrix `A` of `SL(2, ℂ)` whose isometry is `γ`. -/
theorem coe_cuspAction_smul (hΓ : S.IsOriented) (γ : S.Γ) (c : S.Cusp) {A : SL(2, ℂ)}
    (hA : moebius A = γ) :
    (((CompleteStructure.cuspAction hΓ).smul γ c : S.Cusp) : OnePoint ℂ) = moebiusAtInfinity A c :=
  SiteCells.moebiusAtInfinity_eq_of_moebius_eq
    ((CompleteStructure.moebius_lift hΓ γ).trans hA.symm) _

/-- **The action on the cusps is the official one.** For an oriented complete structure the proofs
let its group act on the cusps as the official `Published2.KleinianCusps.cuspAction` does. -/
theorem cuspAction_eq (hΓ : S.IsOriented) :
    CompleteStructure.cuspAction hΓ = KleinianCusps.cuspAction hΓ :=
  MulAction.ext (funext₂ fun γ c => Subtype.ext
    (coe_cuspAction_smul hΓ γ c (hΓ γ.2).choose_spec))

end Published2.Links.ParabolicPoints
