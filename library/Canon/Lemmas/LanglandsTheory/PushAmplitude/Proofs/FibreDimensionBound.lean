import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.AssemblySteps
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PushCounit
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PushReduction
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PushSupport
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.QuasiFiniteBound

/-!
# The bound on proper pushes by the dimension of the fibres

A proper push of crystals raises the bound at field points by at most twice the dimension of the
fibres of the support: by Noetherian induction the support may be taken quasi-finite over affine
space over the target, and there the induction on the dimension applies.

## Main results

* `LanglandsTheory.pushBound_of_fibreDim_of_steps`: the bound, given the step for a projective line.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicGeometry InfinityCat
  InfinityFoundations DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

/-- **Pushing along a proper map with fibres of dimension at most `r`.**  Given the bound for one
projection from a product with a projective line, crystals bounded by `m` and zero at the field
points off a locally closed subset whose fibres have dimension at most `r` push to crystals bounded
by `m + 2 r`. -/
theorem pushBound_of_fibreDim_of_steps
    (hline : ∀ Y : Over (Spec (CommRingCat.of k)), IsSeparatedFiniteType Y → ∀ m : ℤ,
      pushBound (productProjection Y (projectiveLine k).hom)
        ((pullback.snd Y.hom (projectiveLine k).hom) ⁻¹' Set.range (projectiveLine.chart k 0))
        m (m + 2))
    {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) [IsProper f.left]
    (hY : IsSeparatedFiniteType Y) {Z : Set X.left} (hZ : IsLocallyClosed Z) {r : ℕ}
    (hdim : ∀ y, topologicalKrullDim ↥(Z ∩ f.left ⁻¹' {y}) ≤ r) (m : ℤ) :
    pushBound f Z m (m + 2 * (r : ℤ)) := by
  obtain ⟨hsep, hft, hqc⟩ := IsSeparatedFiniteType.of_isProper f hY
  intro C hC hCm N η hη
  refine fieldBound_push_scheme_of_quasiFinite_strata ((schemeDeRham k).map f)
    (exists_universalArrow_schemeDeRham_of_isProper f hY) f.left hZ hdim
    (fun V i ψ hV hint hi _ hψ hw M hm hM N η hη => ?_) hCm hC η hη
  have : QuasiCompact i := by
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    infer_instance
  exact fieldBound_push_of_quasiFinite_of_steps
    (fun g _ hY' _ i _ _ _ m => pushBound_of_locallyQuasiFinite g hY' i m)
    (@fun _ _ g _ hY' _ j i _ _ hpb C hC => isUniversalArrowTo_id_of_isPullback g hY' j i hpb C hC)
    (fun g _ hY' U hU C hC N η hη => vanishesOff_image_of_isProper g hY' hU hC hη) hline r f hY i
    ψ hw m M hM hm N η hη

end LanglandsTheory

end
