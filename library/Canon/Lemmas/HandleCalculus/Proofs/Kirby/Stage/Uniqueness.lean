/-
Two readings of one node are related by moves.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Invisible
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Normal

/-!
# Uniqueness of readings

Both readings are put to tubes in one column level by their normal forms.  The two systems of
tubes correspond under a diffeomorphism of the level which preserves the orientation, so the
diagrams are related by moves as soon as such diffeomorphisms are invisible.

## Main results

* `HandleCalculus.Calculus.moveEquivalent_of_isReading`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold SphereThree)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M} {N : Cerf.Node M} {D D' : KirbyDiagram}

/-- **Two readings of one node are related by moves**, if the diffeomorphisms of the column level
which preserve the orientation are invisible. -/
theorem moveEquivalent_of_isReading
    (hinv : ∀ {k : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
      {ψ : SphereThree → Y.carrier} {σ : Fin k → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}
      (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m)
      (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier),
      Canon.IsOrientationPreserving Y.orientation Y.orientation φ → IsInvisibleMap h.gluing φ)
    (hN : N.IsRegular) (hD : IsReading N o D) (hD' : IsReading N o D') :
    KirbyDiagram.MoveEquivalent D D' := by
  obtain ⟨k, hk⟩ := exists_normal_reading hN hD
  obtain ⟨k', hk'⟩ := exists_normal_reading hN hD'
  obtain ⟨A, hA, hpole⟩ := exists_poleTurn
  obtain ⟨α, β, m, hα⟩ := exists_columnRadial k
  obtain ⟨Y, j, ψ, σ, h⟩ := exists_isColumnLevel (isCutData_rowCentre k) hA hpole hα
  obtain rfl : k = k' := by
    obtain ⟨α', β', m', hα'⟩ := exists_columnRadial k'
    obtain ⟨Y', j', ψ', σ', h'⟩ := exists_isColumnLevel (isCutData_rowCentre k') hA hpole hα'
    obtain ⟨J, -, -, -, hJ, -⟩ := hk Y j A ψ σ α β m h
    obtain ⟨J', -, -, -, hJ', -⟩ := hk' Y' j' A ψ' σ' α' β' m' h'
    obtain ⟨θ, -⟩ := hJ.exists_diffeomorph hN hJ'
    exact rowCount_unique h h' θ
  obtain ⟨J, T, hT, hd, hJ, hTt, hJT, hDT⟩ := hk Y j A ψ σ α β m h
  obtain ⟨J', T', hT', hd', hJ', -, hJT', hDT'⟩ := hk' Y j A ψ σ α β m h
  obtain ⟨θ, hθ, hθo⟩ := hJ.exists_diffeomorph hN hJ'
  obtain rfl : T' = fun i => θ ∘ T i := funext fun i => funext fun p =>
    hJ'.2.1.injective ((hJT' i p).trans ((hθ _).trans (hJT i p)).symm)
  exact hDT.trans _ _ _ (((hinv h θ
    ((Manifold.Orientation.preserves_ofOther_iff _ _ _).1 hθo) T hTt hT hT').2 hd hd').trans _ _ _
      (hDT'.symm _ _))

end HandleCalculus.Calculus

end
