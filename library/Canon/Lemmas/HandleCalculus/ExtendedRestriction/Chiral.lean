/-
Two closed bordisms which differ only in orientation.
-/
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.Manifold.CircleProdPair

/-!
# A chiral closed bordism

The projective plane with its two orientations gives two closed bordisms which are diffeomorphic
and not equivalent.

## Main results

* `HandleCalculus.exists_diffeomorph_not_equiv`.
-/

open BordismB
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Two bordisms from the empty 3-manifold to itself can be diffeomorphic, by a map which does
not preserve the orientations, without being equivalent. -/
theorem exists_diffeomorph_not_equiv :
    ∃ W W' : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3),
      Nonempty (W.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), 𝓡∂ (3 + 1)⟯ W'.carrier) ∧ ¬ W.Equiv W' := by
  let c : ChartedSpace (EuclideanSpace ℝ (Fin (3 + 1))) Kirby.ProjectivePlane :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 4)) Kirby.ProjectivePlane)
  have : IsManifold (𝓡 (3 + 1)) ∞ Kirby.ProjectivePlane :=
    inferInstanceAs (IsManifold (𝓡 4) ∞ Kirby.ProjectivePlane)
  let X := Manifold.OverHalfSpace (3 + 1) Kirby.ProjectivePlane
  let o : Manifold.Orientation (𝓡∂ (3 + 1)) X :=
    Manifold.OverHalfSpace.orientation (3 + 1) Kirby.ProjectivePlane.orientation
  refine ⟨ofClosed X o, ofClosed X (-o), ⟨Diffeomorph.refl _ _ _⟩, ?_⟩
  rintro ⟨ψ, hψ, -⟩
  have hs : Manifold.IsSignature 1 o 1 :=
    Kirby.ProjectivePlane.isSignature_orientation.map_diffeomorph
      (Manifold.OverHalfSpace.diffeomorph (3 + 1) Kirby.ProjectivePlane ∞)
      (Manifold.ModelChange.preserves_equiv (Manifold.contMDiffOn_expChart (3 + 1) 1)
        (Manifold.contMDiffOn_expChart_symm (3 + 1) 1) Kirby.ProjectivePlane.orientation) rfl
  let φ : X ≃ₘ^∞⟮𝓡∂ (3 + 1), 𝓡∂ (3 + 1)⟯ X := ψ
  have hφ : o.Preserves (-o) φ := hψ
  have := Manifold.IsSignature.eq_zero_of_diffeomorphic_neg (M := X) (o := o) (by simp) ⟨φ, hφ⟩ hs
  exact one_ne_zero this

end HandleCalculus
