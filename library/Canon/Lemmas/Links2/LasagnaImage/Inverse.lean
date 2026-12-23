import Canon.Published2.LasagnaImage.Filling

/-!
# Images of lasagna fillings under the inverse diffeomorphism
-/

open scoped Manifold ContDiff

namespace Published2.LasagnaImage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*}
  [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W']
  {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' W'}
  {bd : Lasagna.OrientedFramedLink I W} {bd' : Lasagna.OrientedFramedLink I' W'}
  {Φ : W ≃ₘ^∞⟮I, I'⟯ W'}

/-- The inverse of an orientation-preserving diffeomorphism preserves orientation. -/
theorem preserves_symm (h : o.Preserves o' Φ) : o'.Preserves o Φ.symm := fun y => by
  have h1 := (h (Φ.symm y)).of_comp_right (ψ := Φ.symm) (o'' := o)
    (by rw [(funext Φ.symm_apply_apply : ⇑Φ.symm ∘ ⇑Φ = id)]; exact o.preservesAt_id _)
    (Φ.symm.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) _)
  rwa [Φ.apply_symm_apply] at h1

/-- If a diffeomorphism carries a link to another one, its inverse carries that one back. -/
theorem isMappedTo_symm (h : bd.IsMappedTo Φ bd') : bd'.IsMappedTo Φ.symm bd := by
  refine ⟨?_, ?_⟩
  · rw [← h.1, Set.image_image]
    simp [tangentMap_symm_tangentMap]
  · rw [← h.2, Set.image_image]
    simp [tangentMap_symm_tangentMap]

variable [T2Space W] [T2Space W'] {ι : Type} [Finite ι] {L : ι → Lasagna.SphereLink}

/-- The image of the image of a filling under the inverse diffeomorphism is the filling. -/
theorem filling_symm_filling (hΦ : o.Preserves o' Φ) (hbd : bd.IsMappedTo Φ bd')
    (F) :
    filling Φ.symm (preserves_symm hΦ) (isMappedTo_symm hbd) (filling (L := L) Φ hΦ hbd F) = F := by
  have h1 : ∀ b : Lasagna.Ball o, ball Φ.symm (preserves_symm hΦ) (ball Φ hΦ b) = b := fun ⟨f, hf⟩ => by
    simp only [ball, ← Function.comp_assoc, (funext Φ.symm_apply_apply : ⇑Φ.symm ∘ ⇑Φ = id),
      Function.id_comp]
  have ht := tangentMap_symm_tangentMap Φ
  have h2 : ∀ S : Lasagna.Surface I W, surface Φ.symm (surface Φ S) = S := fun S =>
    Lasagna.Surface.ext (Function.LeftInverse.image_image Φ.symm_apply_apply _)
      (Function.LeftInverse.image_image Φ.symm_apply_apply _)
      (Function.LeftInverse.image_image (fun p => Prod.ext (ht p.1) (ht p.2)) _)
      (Function.LeftInverse.image_image ht _)
  obtain ⟨b, S, -⟩ := F
  simp only [filling, h1, h2]

end Published2.LasagnaImage
