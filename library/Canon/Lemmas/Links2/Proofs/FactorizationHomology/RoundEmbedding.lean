/-
Round embeddings of planes in planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.RoundEmbeddings
import Canon.Lemmas.Links2.DiscEmbeddings.Round

/-!
# Round embeddings of planes in planes

In the proofs an embedding of planes in planes is round when its maps are `z ↦ c + a z` in the
complex coordinates of the open unit discs.  These are the official round embeddings, for the
identification `x ↦ x / √(1 + ‖x‖²)` of the plane with the open unit disc.

## Main result

* `Published2.Links.FactorizationHomology.isRoundEmbedding_iff`
-/

open Complex FactorizationHomology.Bridge FactorizationHomology.Disk2Op

namespace Published2.Links.FactorizationHomology

/-- **Round embeddings.**  An embedding of planes in planes is round in the proofs exactly when it
is officially round, the plane being identified with the open unit disc by
`x ↦ x / √(1 + ‖x‖²)`. -/
theorem isRoundEmbedding_iff {m n : ℕ} {g : PlanesEmbedding m n} :
    IsRoundEmbedding g ↔ Published2.DiscEmbeddings.IsRound Homeomorph.unitBall g := by
  have hs (p : EuclideanSpace ℝ (Fin 2)) :
      planeCoords.symm (Homeomorph.unitBall p) = squeeze 1 (planeCoords.symm p) := by
    rw [squeeze, one_smul, LinearIsometryEquiv.norm_map, ← map_smul]
    rfl
  refine forall_congr' fun i => ?_
  rw [Published2.DiscEmbeddings.isOrientedProjectiveIsometry_iff_complex]
  constructor
  · rintro ⟨c, a, h⟩
    refine ⟨c, a, ?_, fun w => ?_⟩
    · rintro rfl
      exact zero_ne_one ((isPlaneEmbedding_discRead g i).injective
        (a₁ := 0) (a₂ := 1) (by simp [h]))
    · obtain ⟨p, rfl⟩ := Homeomorph.unitBall.surjective w
      have h1 := congrFun h (planeCoords.symm p)
      simp only [discRead, complexMap, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply,
        ← hs] at h1
      rwa [Function.comp_apply, Function.comp_apply, Homeomorph.symm_apply_apply]
  · rintro ⟨c, a, -, h⟩
    refine ⟨c, a, funext fun v => ?_⟩
    have h1 := h (Homeomorph.unitBall (planeCoords v))
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply] at h1
    exact (hs _).symm.trans (h1.trans (congrArg (c + a * ·)
      ((hs _).trans (congrArg (squeeze 1) (planeCoords.symm_apply_apply v)))))

end Published2.Links.FactorizationHomology
