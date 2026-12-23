/-
The frames and framing of a surface at the points of a part of it.
-/
import Canon.Lemmas.Lasagna.Decomposition.SurfaceComparison
import Canon.Lemmas.Lasagna.Transport.Pushforward

/-!
# Parts of surfaces

A surface determines the positive bases and the framing vector at each of its points.  So if all
positive bases and framing vectors of a surface `T` are some of a surface `S`, then at the points
of `T` there are no others in `S`.

## Main results

* `Lasagna.Surface.mem_frames_of_subset`: the positive bases.
* `Lasagna.Surface.mem_normal_of_subset`: the framing.
-/

open scoped Manifold ContDiff
open Module Set

namespace Lasagna

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W]

/-- At the points of a part of a surface there are no positive bases but those of the part. -/
theorem Surface.mem_frames_of_subset {S T : Surface I W} (h : T.frames ⊆ S.frames)
    {q : TangentBundle I W × TangentBundle I W} (hq : q ∈ S.frames)
    (hx : q.1.proj ∈ T.carrier) : q ∈ T.frames := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, -, hi, hid, -, -, -, -, -, hSf, -⟩ :=
    S.exists_parametrization'
  obtain ⟨Y, _, _, _, _, _, oY, j, μ, -, -, -, -, -, -, hTc, -, hTf, -⟩ :=
    T.exists_parametrization'
  rw [hSf] at hq
  obtain ⟨s, b, hb, rfl⟩ := hq
  rw [hTc] at hx
  obtain ⟨s', hs'⟩ := hx
  let b₁ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let b' : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s') :=
    (b₁ : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s')).adjustToOrientation
      (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s')
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oY.toFun s'))
  have hb'o := Basis.orientation_adjustToOrientation
    (b₁ : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s'))
    (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s')
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oY.toFun s'))
  have hp : ((⟨j s', mfderiv (𝓡∂ 2) I j s' (b' 0)⟩ : TangentBundle I W),
      (⟨j s', mfderiv (𝓡∂ 2) I j s' (b' 1)⟩ : TangentBundle I W)) ∈ T.frames :=
    hTf ▸ ⟨s', b', hb'o, rfl⟩
  have hp' := h hp
  rw [hSf] at hp'
  obtain ⟨s₀, b₀, hb₀, he⟩ := hp'
  have hs : j s' = i s₀ := congrArg (fun p : TangentBundle I W × TangentBundle I W => p.1.proj) he
  obtain rfl : s₀ = s := hi (hs.symm.trans hs')
  let A : TangentSpace (𝓡∂ 2) s₀ ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) s' := b₀.equiv b' (Equiv.refl _)
  have hA : ∀ v, (mfderiv (𝓡∂ 2) I j s' (A v) : E) = (mfderiv (𝓡∂ 2) I i s₀ v : E) := by
    let f : TangentSpace (𝓡∂ 2) s' →ₗ[ℝ] E := (mfderiv (𝓡∂ 2) I j s').toLinearMap
    let f₀ : TangentSpace (𝓡∂ 2) s₀ →ₗ[ℝ] E := (mfderiv (𝓡∂ 2) I i s₀).toLinearMap
    have hAb : f.comp A.toLinearMap = f₀ := b₀.ext fun k => by
      have e : A (b₀ k) = b' k := b₀.equiv_apply k b' (Equiv.refl _)
      show f (A (b₀ k)) = f₀ (b₀ k)
      rw [e]
      fin_cases k
      · exact congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.1.2 : E)) he
      · exact congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.2.2 : E)) he
    exact fun v => LinearMap.congr_fun hAb v
  refine hTf ▸ ⟨s', b.map A, ?_, ?_⟩
  · rw [Basis.orientation_map, hb, ← hb₀,
      Manifold.orientation_map_eq_of_basis A b₀ b' fun k => b₀.equiv_apply k b' (Equiv.refl _)]
    exact hb'o
  · simp only [Basis.map_apply]
    exact Prod.ext (Bundle.TotalSpace.ext hs'.symm (heq_of_eq (hA (b 0)).symm))
      (Bundle.TotalSpace.ext hs'.symm (heq_of_eq (hA (b 1)).symm))

/-- At the points of a part of a surface there is no framing vector but that of the part. -/
theorem Surface.mem_normal_of_subset {S T : Surface I W} (h : T.normal ⊆ S.normal)
    {v : TangentBundle I W} (hv : v ∈ S.normal) (hx : v.proj ∈ T.carrier) : v ∈ T.normal := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, -, hi, -, -, hνp, -, -, -, -, hSn⟩ :=
    S.exists_parametrization'
  obtain ⟨Y, _, _, _, _, _, oY, j, μ, -, -, -, -, hμp, -, hTc, -, -, hTn⟩ :=
    T.exists_parametrization'
  rw [hSn] at hv
  obtain ⟨s, rfl⟩ := hv
  rw [hTc] at hx
  obtain ⟨s', hs'⟩ := hx
  have hw : μ s' ∈ T.normal := hTn ▸ mem_range_self s'
  obtain ⟨s₀, hs₀⟩ := hSn.subset (h hw)
  obtain rfl : s₀ = s := hi (by rw [← hνp s₀, ← hνp s, hs₀, hμp s', hs'])
  exact hs₀ ▸ hw

end Lasagna
