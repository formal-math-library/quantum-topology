/-
All diffeomorphisms of the column level are invisible.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Carried
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Picture
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Uniqueness
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Chain
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Exchange

/-!
# The group of invisible diffeomorphisms is everything

The diffeomorphisms permuting the left walls and one exchange of a wall are invisible, and
chains of these carry the walls to every image of them.

## Main results

* `HandleCalculus.Calculus.isInvisibleMap_of_preserving`
* `HandleCalculus.IsReading.moveEquivalent`: the readings of a node are related by moves.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold SphereThree)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ} {A : E4 ≃ₗᵢ[ℝ] E4} {α β m : ℝ → ℝ} {Y : ClosedOrientedManifold 3}
  {j : Y.carrier → E4} {ψ : SphereThree → Y.carrier} {σ : Fin k → ℝ × ℂ → Y.carrier}

/-- **All diffeomorphisms preserving the orientation of a column level are invisible.** -/
theorem isInvisibleMap_of_preserving (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m)
    (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hφ : Canon.IsOrientationPreserving Y.orientation Y.orientation φ) :
    IsInvisibleMap h.gluing φ := by
  obtain ⟨Y₂, j₂, ψ₂, σ₂, h₂⟩ :=
    exists_isColumnLevel (isCutData_pairCentre k) h.det_pos h.pole h.radial
  obtain ⟨W, ι, e, hW, hcore, hs, hι⟩ := exists_column_family h fun l : Fin k => decide (l.1 = 0)
  have hG := isMoveGroup_invisible h.gluing (hasTubeFramings_roundTube h.circles)
  have hkeep : ∀ g : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier,
      Canon.IsOrientationPreserving Y.orientation Y.orientation g → PermutesSpheres W g →
        g ∈ {φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier |
          Canon.IsOrientationPreserving Y.orientation Y.orientation φ ∧
            IsInvisibleMap h.gluing φ} :=
    fun g hg hperm => ⟨hg, isInvisibleMap_of_permutesWalls h h₂ hW hcore g hg hperm⟩
  obtain ⟨hswap, hexch⟩ := exists_mem_exchange_of_single hG hW hι hkeep fun hk => by
    obtain ⟨cA, hA, hAc, hAd, hApre, hside⟩ := exists_linkWall_chart h hW hcore hs
      (i := ⟨0, by omega⟩) (i' := ⟨1, by omega⟩) rfl
    refine ⟨cA, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp, hA, hAd, by simpa using hside, ?_⟩
    exact exists_invisible_exchange h h₂ hW hcore hι rfl hA hAc hAd hApre
  obtain ⟨g, hg, hgW⟩ := exists_mem_forall_image_core_eq hG hW hswap hexch φ
  have hp : PermutesSpheres W (φ.trans g.symm) := fun l => ⟨l, by
    rw [Diffeomorph.coe_trans, image_comp, ← hgW l, ← image_comp,
      show ⇑g.symm ∘ ⇑g = id from funext g.symm_apply_apply, image_id]⟩
  have hmem := hG.trans (φ.trans g.symm) (hkeep (φ.trans g.symm) ((hG.symm g hg).1.comp hφ
    (g.symm.contMDiff.mdifferentiable (by simp)) (φ.contMDiff.mdifferentiable (by simp))) hp) g hg
  rw [show (φ.trans g.symm).trans g = φ from Diffeomorph.ext fun y => g.apply_symm_apply _]
    at hmem
  exact hmem.2

end HandleCalculus.Calculus

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M}
  {D D' : KirbyDiagram}

/-- **Two readings of one node are related by moves.** -/
theorem IsReading.moveEquivalent (hN : N.IsRegular) (hD : IsReading N o D)
    (hD' : IsReading N o D') : KirbyDiagram.MoveEquivalent D D' :=
  Calculus.moveEquivalent_of_isReading
    (fun h φ hφ => Calculus.isInvisibleMap_of_preserving h φ hφ) hN hD hD'

end HandleCalculus

end
