/-
The horoballs at the parabolic fixed points and the horoball neighbourhoods of the cusps.
-/
import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.Published2.Horoball
import Canon.Published2.KleinianCusps

/-!
# The horoballs at the parabolic fixed points

For the coordinates of the cusps of an oriented hyperbolic manifold the proofs about the Bloch
invariant form the system `Hyperbolic.CompleteStructure.IsCuspCoordinates.ballSystem` of the
horoballs above height two at all parabolic fixed points. They are an official family of disjoint
horoballs `Published2.KleinianCusps.IsHoroballFamily` at the cusps of the group, and the lifts to
hyperbolic space of the official horoball neighbourhoods
`Hyperbolic.CompleteStructure.horoballNeighbourhood` of the cusps. The topology that the system
gives to hyperbolic space with the parabolic fixed points is that of the official
`Hyperbolic.CuspidalHalfSpace`, by `Hyperbolic.CompleteStructure.IsCuspCoordinates.hatHomeomorph`.

## Main results

* `Published2.Links.ParabolicPoints.isHoroball_ball`: the sets of the system are official horoballs
  about the parabolic fixed points.
* `Published2.Links.ParabolicPoints.isHoroballFamily_ball`: the sets are an official family of
  disjoint horoballs at the cusps of the group.
* `Published2.Links.ParabolicPoints.preimage_horoballNeighbourhood`: they are the lifts of the
  official horoball neighbourhoods.
-/

open Hyperbolic CompleteStructure Set
open scoped MatrixGroups OnePoint

namespace Published2.Links.ParabolicPoints

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- The set of the system at a parabolic fixed point is an official open horoball about this
point. -/
theorem isHoroball_ball (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (c : S.Cusp) :
    letI := cuspAction hΓ
    Published2.Horoball.IsHoroball c ((h.ballSystem hΓ).ball c) :=
  ⟨h.coord hΓ c * dilationMatrix 2 two_pos,
    (moebiusAtInfinity_mul_dilationMatrix _ _ _).trans (h.coord_infty hΓ c),
    (horoball_mul_dilationMatrix _ _ _).symm⟩

/-- **The horoballs at the parabolic fixed points are an official family of disjoint horoballs** at
the cusps of the group. -/
theorem isHoroballFamily_ball (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    KleinianCusps.IsHoroballFamily S.Γ (h.ballSystem hΓ).ball := by
  let _ := cuspAction hΓ
  refine ⟨isHoroball_ball hΓ h, ?_, fun p q hpq =>
    disjoint_left.2 fun x hp hq => hpq ((h.ballSystem hΓ).eq_of_mem hp hq)⟩
  intro A p q hA hpq
  have hq : (⟨moebius A, hA⟩ : S.Γ) • p = q :=
    Subtype.ext ((SiteCells.moebiusAtInfinity_eq_of_moebius_eq (moebius_lift hΓ _) _).trans hpq)
  ext x
  obtain ⟨y, rfl⟩ := (moebius A).surjective x
  rw [(moebius A).injective.mem_set_image, ← hq]
  exact ((h.ballSystem hΓ).smul_mem_ball ⟨moebius A, hA⟩ p y).symm

/-- **The horoballs at the parabolic fixed points are the lifts of the neighbourhoods of the
cusps.** In coordinates `g` of the cusps of an oriented complete structure let the horoballs of
height two be an official horoball system, as they always are for a basis of the cusps. Then the
points of hyperbolic space over the official horoball neighbourhood of the `i`-th cusp are those of
the sets of the system of the proofs at the translates of the centre `c` of the `i`-th horoball. -/
theorem preimage_horoballNeighbourhood (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {B : S.CuspBasis k} (hB : B.IsHoroballSystem fun i => g i * dilationMatrix 2 two_pos)
    {i : Fin k} {c : S.Cusp} (hc : moebiusAtInfinity (g i) ∞ = c) :
    letI := cuspAction hΓ
    S.proj ⁻¹' S.horoballNeighbourhood hB i = ⋃ γ : S.Γ, (h.ballSystem hΓ).ball (γ • c) := by
  let _ := cuspAction hΓ
  ext x
  have hball (γ : S.Γ) : (h.ballSystem hΓ).ball (γ • c) =
      (fun q : UpperHalfSpace => ((lift hΓ).toFun γ * g i) • q) '' {q | 2 < q.t} :=
    h.above_eq hΓ 2 (moebius_lift_mem hΓ γ) (by rw [moebiusAtInfinity_mul, hc]; rfl)
  simp only [mem_iUnion, hball]
  rw [mem_preimage, horoballNeighbourhood, horoball_mul_dilationMatrix]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, he⟩
    obtain ⟨γ, hγ, he⟩ := S.proj_eq_iff_exists_mem.1 he
    exact ⟨⟨γ, hγ⟩, q, hq, (mul_smul _ _ _).trans ((moebius_lift_apply hΓ _ _).trans he)⟩
  · rintro ⟨γ, q, hq, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, S.proj_eq_iff_exists_mem.2
      ⟨γ, γ.2, ((mul_smul _ _ _).trans (moebius_lift_apply hΓ _ _)).symm⟩⟩

end Published2.Links.ParabolicPoints
