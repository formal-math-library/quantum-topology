/-
A surface whose frames contain images of frames has no others at these points.
-/
import Canon.Lemmas.Lasagna.Transport.Pushforward

/-!
# Frames at the points of an image

Where a surface contains the image of another with its positive bases and its field, all its
positive bases and its field vectors come from those of the other.

## Main results

* `Lasagna.Surface.mem_frames_image`, `Lasagna.Surface.mem_normal_image`.
-/

open scoped Manifold ContDiff
open Module Set Function

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*}
  [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W']

/-- If the positive bases of `S₁` go to positive bases of `S` under `f`, then every positive basis
of `S` at the image of a point of `S₁` is such an image. -/
theorem Surface.mem_frames_image (S₁ : Surface I' W') (S : Surface I W) {f : W' → W}
    (hsub : Prod.map (tangentMap I' I f) (tangentMap I' I f) '' S₁.frames ⊆ S.frames)
    {q : TangentBundle I W × TangentBundle I W} (hq : q ∈ S.frames)
    (hqx : q.1.proj ∈ f '' S₁.carrier) :
    q ∈ Prod.map (tangentMap I' I f) (tangentMap I' I f) '' S₁.frames := by
  obtain ⟨X₁, _, _, _, _, _, o₁, i₁, ν₁, -, -, -, -, -, -, hc₁, -, hf₁, -⟩ :=
    S₁.exists_parametrization'
  obtain ⟨X, _, _, _, _, _, oX, i, ν, -, hinj, -, -, -, -, -, -, hf, -⟩ :=
    S.exists_parametrization'
  obtain ⟨x, hx, hxq⟩ := hqx
  rw [hc₁] at hx
  obtain ⟨s₁, rfl⟩ := hx
  let b₁ : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s₁) :=
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis :
      Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s₁)).adjustToOrientation
      (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s₁)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o₁.toFun s₁))
  have hb₁ : b₁.orientation = _ := Basis.orientation_adjustToOrientation _ _
  have hmem := hsub (mem_image_of_mem _ (hf₁.ge ⟨s₁, b₁, hb₁, rfl⟩))
  rw [hf] at hmem hq
  obtain ⟨s, b, hb, hsb⟩ := hmem
  obtain ⟨s', c, hc, rfl⟩ := hq
  change f (i₁ s₁) = i s' at hxq
  obtain rfl : s = s' := hinj ((congrArg (fun p : TangentBundle I W × TangentBundle I W =>
    p.1.proj) hsb).symm.trans hxq)
  let A := b.equiv b₁ (Equiv.refl _)
  have hA : ∀ k, A (b k) = b₁ k := fun k => b.equiv_apply k b₁ (Equiv.refl _)
  have e1 : (mfderiv I' I f (i₁ s₁) (mfderiv (𝓡∂ 2) I' i₁ s₁ (b₁ 0)) : E) =
      mfderiv (𝓡∂ 2) I i s (b 0) :=
    congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.1.2 : E)) hsb
  have e2 : (mfderiv I' I f (i₁ s₁) (mfderiv (𝓡∂ 2) I' i₁ s₁ (b₁ 1)) : E) =
      mfderiv (𝓡∂ 2) I i s (b 1) :=
    congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.2.2 : E)) hsb
  let F : TangentSpace (𝓡∂ 2) s →ₗ[ℝ] E :=
    ((mfderiv I' I f (i₁ s₁)).toLinearMap.comp (mfderiv (𝓡∂ 2) I' i₁ s₁).toLinearMap).comp
      A.toLinearMap
  have hF : F = (mfderiv (𝓡∂ 2) I i s).toLinearMap := b.ext fun k => by
    fin_cases k
    · exact (congrArg (fun v => mfderiv I' I f (i₁ s₁) (mfderiv (𝓡∂ 2) I' i₁ s₁ v)) (hA 0)).trans e1
    · exact (congrArg (fun v => mfderiv I' I f (i₁ s₁) (mfderiv (𝓡∂ 2) I' i₁ s₁ v)) (hA 1)).trans e2
  have hcA : (c.map A).orientation = b₁.orientation := by
    rw [Basis.orientation_map, hc, ← hb, ← Basis.orientation_map]
    exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun k => by rw [Basis.map_apply, hA])
  refine ⟨_, hf₁.ge ⟨s₁, c.map A, hcA.trans hb₁, rfl⟩, ?_⟩
  have hx' : f (i₁ s₁) = i s := hxq
  exact Prod.ext (Bundle.TotalSpace.ext hx' (heq_of_eq (LinearMap.congr_fun hF (c 0))))
    (Bundle.TotalSpace.ext hx' (heq_of_eq (LinearMap.congr_fun hF (c 1))))

/-- If the field of `S₁` goes to field vectors of `S` under `f`, then every field vector of `S` at
the image of a point of `S₁` is such an image. -/
theorem Surface.mem_normal_image (S₁ : Surface I' W') (S : Surface I W) {f : W' → W}
    (hsub : tangentMap I' I f '' S₁.normal ⊆ S.normal) {v : TangentBundle I W}
    (hv : v ∈ S.normal) (hvx : v.proj ∈ f '' S₁.carrier) :
    v ∈ tangentMap I' I f '' S₁.normal := by
  obtain ⟨X₁, _, _, _, _, _, o₁, i₁, ν₁, -, -, -, -, hνp₁, -, hc₁, -, -, hn₁⟩ :=
    S₁.exists_parametrization'
  obtain ⟨X, _, _, _, _, _, oX, i, ν, -, hinj, -, -, hνp, -, -, -, -, hn⟩ :=
    S.exists_parametrization'
  obtain ⟨x, hx, hxv⟩ := hvx
  rw [hc₁] at hx
  obtain ⟨s₁, rfl⟩ := hx
  have hmem := hsub (mem_image_of_mem _ (hn₁.ge (mem_range_self s₁)))
  rw [hn] at hmem hv
  obtain ⟨s, hs⟩ := hmem
  obtain ⟨s', rfl⟩ := hv
  have h1 : i s = f (i₁ s₁) := by
    rw [← hνp s, hs, ← hνp₁ s₁]
    rfl
  obtain rfl : s = s' := hinj (h1.trans (hxv.trans (hνp s')))
  exact ⟨_, hn₁.ge (mem_range_self s₁), hs.symm⟩

end Lasagna

end
