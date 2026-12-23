import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.InducedTorsors
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.InducedTorsors

/-!
# Induction of torsors for groups with a normalised integral

For a smooth group with a normalised integral the induced torsors obtained from the integral are
the induced torsors of any affine algebraic group.

## Main results

* `LanglandsSpectral.inducedTorsorsIso`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra DerivedGeometry RightComodule

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [Infinite k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.Smooth k H] [Algebra.FinitePresentation k H]
  [Algebra.FinitePresentation k H'] (π : H →ₐc[k] H') {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)

/-- **The two maps of prestacks of induced torsors agree.** -/
def inducedTorsorsIso : inducedTorsors π hμ ≅ torsorInduction π :=
  let α : inducedTorsors π hμ ⟶ torsorInduction π :=
    { toNatTrans := toInducedTorsors (F := 𝟭 _) (G := inducedFunctor π hμ) (fun x ↦ 𝟙 x.base)
        (inducedAlong π hμ) (fun _ ↦ rfl) (inducedAlong_inducedHom π hμ)
      isHomLift' := fun x ↦ IsHomLift.map (LocallyTrivialTorsor.forget k H)
        (show inducedTorsor π hμ x ⟶ (⟨x.base, _, _⟩ : LocallyTrivialTorsor k H) from
          ⟨𝟙 x.base, fromInducedTorsor (inducedAlong π hμ x)⟩) }
  have := ClassicalPrestack.isIso_toNatTrans_app α
  BasedNatIso.mkNatIso (@asIso _ _ _ _ α.toNatTrans (NatIso.isIso_of_isIso_app _)) α.isHomLift'

end LanglandsSpectral
