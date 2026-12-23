import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.FilledSpace
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Raise

/-!
# Hyperbolic manifolds with the horoballs of some cusps removed

The proofs remove from the orbit space of hyperbolic 3-space the open horoball neighbourhoods of the
cusps in a chosen set, `Canon.filledDomain`.  When all cusps are chosen, this is the official
truncation `Hyperbolic.CompleteStructure.truncation`.

## Main results

* `Published3.Links.FilledDomain.filledDomain_eq`: any set of cusps.
* `Published3.Links.FilledDomain.filledDomain_univ_eq`: all cusps.
* `Published3.Links.FilledDomain.exists_filledDomain_univ_eq`: every hyperbolic manifold with a
  basis of its cusps has such a truncation.
-/

open Set Hyperbolic
open scoped MatrixGroups

noncomputable section

namespace Published3.Links.FilledDomain

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {S : CompleteStructure X} {k : ℕ}
  {B : S.CuspBasis k} {g : Fin k → SL(2, ℂ)} {h : Fin k → ℝ} {a b : Fin k → ℂ}
  {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
  {e : Fin k → Canon.Torus → M} {η : Fin k → ℝ}
  {E : Fin k → Canon.Torus × ℝ →
    MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}

/-- **Removing the horoballs of some cusps.**  Let a truncation of the orbit space at the heights
`h i` in the coordinates `g i` be given, with the product structures `E i` of its cusps, and let the
same horoballs be an official system of horoball neighbourhoods of the cusps of `S`.  The domain
left when the horoballs of the cusps in `F` are removed is, under the homeomorphism of the manifold
with the orbit space, the complement of the official horoball neighbourhoods of these cusps. -/
theorem filledDomain_eq
    (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    (hE : Canon.IsCuspEnds g h a b j e η E)
    (hg : B.IsHoroballSystem fun i => g i * dilationMatrix (h i) (H.height_pos i))
    (F : Set (Fin k)) :
    Canon.filledDomain F h E =
      S.otherHomeomorph '' (⋃ i ∈ F, S.horoballNeighbourhood hg i)ᶜ := by
  rw [image_compl_eq S.otherHomeomorph.bijective, image_iUnion₂, Canon.filledDomain]
  congr 1
  refine iUnion₂_congr fun i _ => ?_
  rw [hE.image_lt_eq (H.linearIndependent i) (hE.eta_lt i).le, image_toOther_setOf_lt_t,
    CompleteStructure.horoballNeighbourhood, horoball_mul_dilationMatrix]
  simp only [image_image, CompleteStructure.otherHomeomorph_proj]

/-- **Removing the horoballs of all cusps.**  When all cusps are chosen, the domain is the official
truncation. -/
theorem filledDomain_univ_eq
    (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    (hE : Canon.IsCuspEnds g h a b j e η E)
    (hg : B.IsHoroballSystem fun i => g i * dilationMatrix (h i) (H.height_pos i)) :
    Canon.filledDomain univ h E = S.otherHomeomorph '' S.truncation hg := by
  rw [filledDomain_eq H hE hg, CompleteStructure.truncation]
  simp

/-- Every complete hyperbolic structure with a basis `B` of its cusps has a truncation of the
proofs, with product structures of its cusps, whose horoballs are an official system of horoball
neighbourhoods; so the equality of the domain with the official truncation is not void. -/
theorem exists_filledDomain_univ_eq (B : S.CuspBasis k) :
    ∃ (g : Fin k → SL(2, ℂ)) (h : Fin k → ℝ) (a b : Fin k → ℂ)
      (M₀ : Set (MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3))
      (e : Fin k → Canon.Torus → M₀) (η : Fin k → ℝ)
      (E : Fin k → Canon.Torus × ℝ →
        MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3)
      (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h a b Subtype.val e)
      (hg : B.IsHoroballSystem fun i => g i * dilationMatrix (h i) (H.height_pos i)),
      Canon.IsCuspEnds g h a b Subtype.val e η E ∧
        Canon.filledDomain univ h E = S.otherHomeomorph '' S.truncation hg := by
  obtain ⟨g, a, b, M₀, e, H, hc, -⟩ := B.exists_isHoroballTruncationBy
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  obtain ⟨K, hK, hcov⟩ := hc.exists_cover
  have hg : B.IsHoroballSystem fun i => g i * dilationMatrix 2 (H.height_pos i) :=
    S.closed_cusps_mul_dilationMatrix hc.linearIndependent hc.shift_meridian hc.shift_longitude
      hc.eq_of_nonempty hK hcov (fun _ => 2) fun _ => one_lt_two
  exact ⟨g, fun _ => 2, a, b, M₀, e, η, E, H, hg, hE, filledDomain_univ_eq H hE hg⟩

end Published3.Links.FilledDomain
