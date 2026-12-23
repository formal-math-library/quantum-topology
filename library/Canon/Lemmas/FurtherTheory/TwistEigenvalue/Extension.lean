/-
The operator of a diffeomorphism which extends over a filling.
-/
import Canon.WRT.MappingClassOperator
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.WRT.PointStateSpace.MappedFilling
import Canon.Lemmas.WRT.PointStateSpace.SlidStrands

/-!
# Diffeomorphisms which extend over a filling

If a diffeomorphism of a surface extends over a 3-manifold with boundary this surface, gluing its
mapping cylinder to the 3-manifold gives the 3-manifold back, with the image of its tangle.  So its
operator carries the vector of the 3-manifold to that vector, whatever `p` and `A` are.

## Main results

* `FurtherTheory.TwistEigenvalue.apply_mk_of_extension`.
-/

open scoped Manifold ContDiff
open BordismB Set WRT WRT.PointStateSpace

noncomputable section

namespace FurtherTheory.TwistEigenvalue

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}

/-- If a diffeomorphism of the surface extends over a 3-manifold `F`, its operator sends the vector
of `F` to the vector of `F` with the image of the tangle: no uniqueness of values is needed. -/
theorem apply_mk_of_extension {T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P}
    {hf : S.surface.orientation.Preserves S.surface.orientation f} (hfP : P.IsCarried P f) {n : ℤ}
    (hT : IsMappingClassOperator p A P f hf n T) (F : PointFilling P)
    (Φ : F.2.1.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ F.2.1.toBordismB.carrier)
    (hΦ : F.2.1.toBordismB.orientation.Preserves F.2.1.toBordismB.orientation Φ)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, q.1.1 0 < ε →
      Φ (F.2.1.toBordismB.outCollar q) = F.2.1.toBordismB.outCollar (q.1, f q.2))
    {LX : Set F.2.1.toBordismB.carrier} (hLX : P.IsTangle F.2.1.toBordismB.outCollar LX)
    (hL : LX = Φ '' F.2.2.1) :
    T (mk p A F) = mk p A (⟨F.1, ⟨F.2.1.toBordismB,
      F.2.1.weight + n - F.mappedCorrection hf⟩, LX, hLX⟩ : PointFilling P) := by
  obtain ⟨j₁, j₂, ⟨hg, β, hβ, hw⟩, hset⟩ := F.exists_isGluing_mapped hf hfP n
  obtain ⟨ε, hε, hc⟩ := hout
  have : IsEmpty F.1.1.surface.carrier := F.1.2
  refine hT.2 F (⟨F.2.1.toBordismB, F.2.1.weight + n - F.mappedCorrection hf⟩ :
    ExtendedBordismB F.1.1 S) LX hLX (Φ ∘ j₁) (Φ ∘ j₂)
    ⟨hg.of_equiv_target (X' := F.2.1.toBordismB) Φ hΦ ⟨1, one_pos, fun q _ => isEmptyElim q.2⟩
      ⟨ε, hε, fun q hq => ?_⟩, β, hβ, hw⟩ ?_
  · refine (hc (q.1, f.symm q.2) hq).trans ?_
    rw [f.apply_symm_apply]
  · rw [hL, hfP.slidStrands_eq]
    refine (congrArg (fun s => Φ '' s) hset).trans ?_
    exact (image_union ..).trans (congrArg₂ (· ∪ ·) (image_comp ..).symm (image_comp ..).symm)

end FurtherTheory.TwistEigenvalue
