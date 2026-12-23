/-
The laws of the image of a link with arcs under a diffeomorphism.
-/
import Canon.Clasper.Link

/-!
# Arcs followed by a diffeomorphism

The laws of the arcs of a link in a manifold with boundary, namely the nowhere vanishing
differential, the position with respect to the boundary and the transversality at the end points,
persist when the arcs are followed by a diffeomorphism.

## Main results

* `Published2.ClasperLink.mfderiv_comp_ne_zero`, `.mem_boundary_comp_iff`,
  `.exists_transverse_comp`.
-/

open scoped Manifold ContDiff

namespace Published2.ClasperLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {a c : ℕ} {P : Fin a × Bool → M}

/-- The differentials of a diffeomorphism are injective. -/
theorem injective_mfderiv (φ : M ≃ₘ⟮I, I'⟯ M') (x : M) : Function.Injective (mfderiv I I' φ x) :=
  (φ.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The differential of an arc followed by a diffeomorphism vanishes nowhere. -/
theorem mfderiv_comp_ne_zero (γ : Clasper.Link I M P c) (φ : M ≃ₘ⟮I, I'⟯ M') (i : Fin a)
    (t : Set.Icc (0 : ℝ) 1) : mfderiv (𝓡∂ 1) I' (fun s => φ (γ.arc i s)) t ≠ 0 := fun h => by
  have h1 : mfderiv (𝓡∂ 1) I' (fun s => φ (γ.arc i s)) t =
      (mfderiv I I' φ (γ.arc i t)).comp (mfderiv (𝓡∂ 1) I (γ.arc i) t) :=
    mfderiv_comp t (φ.contMDiff.mdifferentiable (by simp) _)
      ((γ.arc_contMDiff i).mdifferentiable (by simp) _)
  refine γ.arc_mfderiv_ne_zero i t (ContinuousLinearMap.ext fun v => injective_mfderiv φ _ ?_)
  have h2 := congrArg (fun A => A v) (h1.symm.trans h)
  exact h2.trans (map_zero (mfderiv I I' φ (γ.arc i t))).symm

/-- A point of an arc followed by a diffeomorphism lies on the boundary exactly when it is an end
point. -/
theorem mem_boundary_comp_iff [IsManifold I ∞ M] [IsManifold I' ∞ M'] (γ : Clasper.Link I M P c)
    (φ : M ≃ₘ⟮I, I'⟯ M') (i : Fin a) (t : Set.Icc (0 : ℝ) 1) :
    φ (γ.arc i t) ∈ I'.boundary M' ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  rw [← γ.arc_mem_boundary_iff i t, ← φ.preimage_boundary (by simp)]
  rfl

/-- An arc followed by a diffeomorphism is not tangent to the boundary at its end points. -/
theorem exists_transverse_comp [IsManifold I ∞ M] [IsManifold I' ∞ M'] (γ : Clasper.Link I M P c)
    (φ : M ≃ₘ⟮I, I'⟯ M') (i : Fin a) (t : Set.Icc (0 : ℝ) 1) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    ∃ f : M' → ℝ, ContMDiff I' 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ I'.boundary M', f x = 0) ∧
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s => f (φ (γ.arc i s))) t ≠ 0 := by
  obtain ⟨f, hf, h0, h1⟩ := γ.arc_transverse' i t ht
  refine ⟨fun y => f (φ.symm y), hf.comp φ.symm.contMDiff, fun y hy => h0 _ ?_, ?_⟩
  · rw [← φ.symm.preimage_boundary (by simp)] at hy
    exact hy
  · have h2 : (fun s => f (φ.symm (φ (γ.arc i s)))) = fun s => f (γ.arc i s) :=
      funext fun s => congrArg f (φ.symm_apply_apply _)
    rwa [h2]

end Published2.ClasperLink
