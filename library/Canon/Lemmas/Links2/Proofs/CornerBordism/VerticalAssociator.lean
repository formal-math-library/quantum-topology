/-
The associator of the vertical composites of bordisms with corners and the official one.
-/
import Canon.Lemmas.Links2.Proofs.CornerBordism.VerticalGluing
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.VerticalAssoc
import Canon.Published2.TwoBordism.VerticalAssociator

/-!
# The associator of bordisms with corners

In the proofs `Canon.CornerBordism.vcompAssocDiffeomorph` is the diffeomorphism between the two
iterated composites of three bordisms with corners.  The composites are official vertical gluings,
and this diffeomorphism is their official associator.

## Main results

* `Published2.Links.CornerBordism.isVerticalAssociator_iff`: a diffeomorphism between the two
  composites is officially their associator if and only if it is the one of the proofs.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CornerBordism

open Canon.CornerBordism Published2.TwoBordism

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m} {W W' W'' W''' : Canon.Bordism X Y}
  (M : Canon.CornerBordism W W') (N : Canon.CornerBordism W' W'') (P : Canon.CornerBordism W'' W''')

/-- The diffeomorphism of the proofs between the two iterated composites, between the official
bordisms. -/
def officialAssociator : (official ((M.vcomp N).vcomp P)).carrier ≃ₘ^∞⟮officialModel m,
    officialModel m⟯ (official (M.vcomp (N.vcomp P))).carrier :=
  ((officialDiffeomorph ((M.vcomp N).vcomp P)).symm.trans (vcompAssocDiffeomorph M N P)).trans
    (officialDiffeomorph (M.vcomp (N.vcomp P)))

/-- **The associator.**  Glue three bordisms with corners in the two ways of the proofs.  A
diffeomorphism between the results is officially the associator of the two gluings if and only if it
is the diffeomorphism of the proofs. -/
theorem isVerticalAssociator_iff (a : (official ((M.vcomp N).vcomp P)).carrier ≃ₘ^∞⟮officialModel m,
      officialModel m⟯ (official (M.vcomp (N.vcomp P))).carrier) :
    IsVerticalAssociator (officialInl M N) (officialInr M N) (officialInl (M.vcomp N) P)
      (officialInr (M.vcomp N) P) (officialInl N P) (officialInr N P) (officialInl M (N.vcomp P))
      (officialInr M (N.vcomp P)) a ↔ a = officialAssociator M N P := by
  have h₁ : ∀ w, officialAssociator M N P (officialInl (M.vcomp N) P (officialInl M N w)) =
      officialInl M (N.vcomp P) w := fun w => by
    simp only [officialAssociator, officialInl, Function.comp_apply, Diffeomorph.coe_trans,
      Diffeomorph.symm_apply_apply]
    rfl
  have h₂ : ∀ w, officialAssociator M N P (officialInl (M.vcomp N) P (officialInr M N w)) =
      officialInr M (N.vcomp P) (officialInl N P w) := fun w => by
    simp only [officialAssociator, officialInl, officialInr, Function.comp_apply,
      Diffeomorph.coe_trans, Diffeomorph.symm_apply_apply]
    rfl
  have h₃ : ∀ w, officialAssociator M N P (officialInr (M.vcomp N) P w) =
      officialInr M (N.vcomp P) (officialInr N P w) := fun w => by
    simp only [officialAssociator, officialInr, Function.comp_apply, Diffeomorph.coe_trans,
      Diffeomorph.symm_apply_apply]
    rfl
  constructor
  · rintro ⟨-, -, g₁, g₂, g₃⟩
    refine Diffeomorph.ext fun z => ?_
    obtain ⟨z, rfl⟩ := (officialDiffeomorph ((M.vcomp N).vcomp P)).surjective z
    obtain ⟨x, rfl⟩ | ⟨w, rfl⟩ := ((M.vcomp N).vgluing P).exists_inl_or_inr z
    · obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := (M.vgluing N).exists_inl_or_inr x
      · exact (g₁ (officialDiffeomorph M w)).trans (h₁ (officialDiffeomorph M w)).symm
      · exact (g₂ (officialDiffeomorph N w)).trans (h₂ (officialDiffeomorph N w)).symm
    · exact (g₃ (officialDiffeomorph P w)).trans (h₃ (officialDiffeomorph P w)).symm
  · rintro rfl
    exact ⟨⟨isVerticalGluing_official_vcomp M N, isVerticalGluing_official_vcomp (M.vcomp N) P⟩,
      ⟨isVerticalGluing_official_vcomp N P, isVerticalGluing_official_vcomp M (N.vcomp P)⟩,
      h₁, h₂, h₃⟩

end Published2.Links.CornerBordism

end
