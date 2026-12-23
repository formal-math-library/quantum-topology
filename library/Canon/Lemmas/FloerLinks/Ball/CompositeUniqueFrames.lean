/-
Oriented surfaces of four-space with the same points and common positive bases.
-/
import Canon.FoamCategories.Ball.OrientedSurface
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Positive bases of surfaces with the same points

Two oriented surfaces of a finite-dimensional vector space with the same points have the same
positive bases as soon as every point lies in a connected part of them over which they share one
positive basis: their parametrisations differ by a diffeomorphism, whose sign is constant on
connected sets.

## Main results

* `FloerLinks.LinkedBall.frames_eq_of_common`: equal positive bases.
-/

open scoped Manifold ContDiff
open Module Set Function

noncomputable section

namespace FloerLinks.LinkedBall

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Surfaces with the same points which share a positive basis over a connected set through each
point have the same positive bases. -/
theorem frames_eq_of_common {S S' : FoamCat.OrientedSurface 𝓘(ℝ, V) V}
    (hc : S.carrier = S'.carrier)
    (h : ∀ x ∈ S.carrier, ∃ C ⊆ S.carrier, IsPreconnected C ∧ x ∈ C ∧
      ∃ q ∈ S.frames, q ∈ S'.frames ∧ q.1.proj ∈ C) :
    S.frames = S'.frames := by
  suffices key : ∀ {S S' : FoamCat.OrientedSurface 𝓘(ℝ, V) V}, S.carrier = S'.carrier →
      (∀ x ∈ S.carrier, ∃ C ⊆ S.carrier, IsPreconnected C ∧ x ∈ C ∧
        ∃ q ∈ S.frames, q ∈ S'.frames ∧ q.1.proj ∈ C) → S.frames ⊆ S'.frames by
    refine (key hc h).antisymm (key hc.symm fun x hx => ?_)
    obtain ⟨C, hC, hp, hxC, q, hq, hq', hqC⟩ := h x (hc ▸ hx)
    exact ⟨C, hc ▸ hC, hp, hxC, q, hq', hq, hqC⟩
  intro S S' hc h
  obtain ⟨X, _, _, _, _, _, oX, i, hi, hii, hid, hSc, -, hSf⟩ := S.exists_parametrization'
  obtain ⟨Y, _, _, _, _, _, oY, j, hj, hji, hjd, hTc, -, hTf⟩ := S'.exists_parametrization'
  have : IsManifold (𝓡∂ 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ 2) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  choose Φ hΦ using fun x => (hc.trans hTc).subset (hSc.symm.subset (mem_range_self (f := i) x))
  have hΦs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ Φ :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hj hji hjd hi hΦ
  have hchain : ∀ x (v : TangentSpace (𝓡∂ 2) x), (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) j (Φ x)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) : V) = (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) i x v : V) := fun x v => by
    have e := mfderiv_comp x (hj.mdifferentiableAt (by simp)) (hΦs.mdifferentiableAt (by simp))
      (g := j) (f := Φ)
    rw [show j ∘ Φ = i from funext hΦ] at e
    exact (congrArg (fun D => (D v : V)) e).symm
  have hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x) := fun x => by
    have hinj : Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x) := fun v w e => hid x (by
      rw [← hchain x v, ← hchain x w, e])
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) from
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x).toLinearMap))).1 hinj⟩
  set σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  -- a shared basis means a preserved orientation
  have hcommon : ∀ q ∈ S.frames, q ∈ S'.frames → ∀ x, i x = q.1.proj →
      oX.PreservesAt oY Φ x := by
    intro q hq hq' x hx
    rw [hSf] at hq
    rw [hTf] at hq'
    obtain ⟨s, b, hb, rfl⟩ := hq
    obtain ⟨s', b', hb', he⟩ := hq'
    obtain rfl : x = s := hii hx
    obtain rfl : s' = Φ x :=
      hji ((congrArg (fun q : TangentBundle 𝓘(ℝ, V) V × TangentBundle 𝓘(ℝ, V) V => q.1.proj)
        he).symm.trans (hΦ x).symm)
    let A : TangentSpace (𝓡∂ 2) x ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) (Φ x) :=
      LinearEquiv.ofBijective (show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) from
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x).toLinearMap) (hbij x)
    refine ⟨A, fun v => rfl, ?_⟩
    have hA : b.map A = b' := by
      refine Basis.eq_of_apply_eq fun k => hjd (Φ x) ?_
      rw [Basis.map_apply]
      refine (hchain x (b k)).trans ?_
      fin_cases k
      · exact congrArg (fun q : TangentBundle 𝓘(ℝ, V) V × TangentBundle 𝓘(ℝ, V) V =>
          (q.1.2 : V)) he
      · exact congrArg (fun q : TangentBundle 𝓘(ℝ, V) V × TangentBundle 𝓘(ℝ, V) V =>
          (q.2.2 : V)) he
    have hmap : _root_.Orientation.map (Fin 2) A b.orientation = b'.orientation := by
      rw [← Basis.orientation_map, hA]
    rw [hb, hb', ← Manifold.Orientation.reindex_map_apply] at hmap
    exact (Manifold.Orientation.reindex_finCongr_self _ _).trans
      ((_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (Φ x)) σ).injective hmap)
  rw [hSf]
  rintro _ ⟨s, b, hb, rfl⟩
  obtain ⟨C, hCS, hCp, hsC, q, hq, hq', hqC⟩ := h (i s) (hSc ▸ mem_range_self s)
  have hpre : IsPreconnected (i ⁻¹' C) := by
    rw [← (hi.continuous.isClosedEmbedding hii).isInducing.isPreconnected_image,
      image_preimage_eq_of_subset (hSc ▸ hCS)]
    exact hCp
  obtain ⟨s₀, hs₀⟩ := hSc.subset (hCS hqC)
  obtain ⟨A, hA, hAo⟩ := (hcommon q hq hq' s₀ hs₀).of_isPreconnected hpre
    (fun x _ => (hΦs x).of_le (by simp)) (fun x _ => hbij x)
    (show s₀ ∈ i ⁻¹' C from (hs₀.symm ▸ hqC : i s₀ ∈ C)) (show s ∈ i ⁻¹' C from hsC)
  rw [hTf]
  refine ⟨Φ s, b.map A, ?_, Prod.ext (Bundle.TotalSpace.ext (hΦ s).symm (heq_of_eq ?_))
    (Bundle.TotalSpace.ext (hΦ s).symm (heq_of_eq ?_))⟩
  · rw [Basis.orientation_map, hb, ← Manifold.Orientation.reindex_map_apply]
    exact congrArg _ ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo)
  · exact (hchain s _).symm.trans (congrArg (fun w => (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) j (Φ s) w : V))
      ((hA _).symm.trans (Basis.map_apply b A _).symm))
  · exact (hchain s _).symm.trans (congrArg (fun w => (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) j (Φ s) w : V))
      ((hA _).symm.trans (Basis.map_apply b A _).symm))

end FloerLinks.LinkedBall

end
