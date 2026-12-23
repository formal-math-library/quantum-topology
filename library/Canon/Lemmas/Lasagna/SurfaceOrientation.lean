/-
Surfaces of a vector space with the same points and matching positive bases on each component.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Lasagna.Decomposition.SurfaceComparison

/-!
# The orientation of a surface

Two surfaces of a finite-dimensional vector space with the same points have the same positive
bases as soon as every point lies in a connected part of them over which they have positive bases
with one second vector and with first vectors on one side of it: their parametrisations differ by
a diffeomorphism, whose sign is constant on connected sets.

## Main results

* `Lasagna.Surface.frames_eq_of_side`: equal positive bases.
-/

open scoped Manifold ContDiff
open Module Set Function

noncomputable section

namespace Lasagna

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Equal orientations.**  Surfaces with the same points have the same positive bases if over
a connected set through each point they have positive bases `q`, `q'` with equal second vectors
and with first vectors on the positive side of a functional which kills the second. -/
theorem Surface.frames_eq_of_side {S S' : Surface 𝓘(ℝ, V) V} (hc : S.carrier = S'.carrier)
    (h : ∀ x ∈ S.carrier, ∃ C ⊆ S.carrier, IsPreconnected C ∧ x ∈ C ∧
      ∃ q ∈ S.frames, ∃ q' ∈ S'.frames, q'.2 = q.2 ∧ q.2.proj ∈ C ∧ ∃ ℓ : V →ₗ[ℝ] ℝ,
        ℓ q.2.2 = 0 ∧ 0 < ℓ q.1.2 ∧ 0 < ℓ q'.1.2) :
    S.frames = S'.frames := by
  suffices key : ∀ {S S' : Surface 𝓘(ℝ, V) V}, S.carrier = S'.carrier →
      (∀ x ∈ S.carrier, ∃ C ⊆ S.carrier, IsPreconnected C ∧ x ∈ C ∧
        ∃ q ∈ S.frames, ∃ q' ∈ S'.frames, q'.2 = q.2 ∧ q.2.proj ∈ C ∧ ∃ ℓ : V →ₗ[ℝ] ℝ,
          ℓ q.2.2 = 0 ∧ 0 < ℓ q.1.2 ∧ 0 < ℓ q'.1.2) → S.frames ⊆ S'.frames by
    refine (key hc h).antisymm (key hc.symm fun x hx => ?_)
    obtain ⟨C, hC, hp, hxC, q, hq, q', hq', he, hqC, ℓ, h0, h1, h2⟩ := h x (hc ▸ hx)
    exact ⟨C, hc ▸ hC, hp, hxC, q', hq', q, hq, he.symm, by rwa [he], ℓ, by rwa [he], h2, h1⟩
  intro S S' hc h
  obtain ⟨X, _, _, _, _, _, oX, i, -, hi, hii, hid, -, -, -, hSc, -, hSf, -⟩ :=
    S.exists_parametrization'
  obtain ⟨Y, _, _, _, _, _, oY, j, -, hj, hji, hjd, -, -, -, hTc, -, hTf, -⟩ :=
    S'.exists_parametrization'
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
  -- first vectors on one side mean a preserved orientation
  have hside : ∀ q ∈ S.frames, ∀ q' ∈ S'.frames, q'.2 = q.2 → ∀ ℓ : V →ₗ[ℝ] ℝ, ℓ q.2.2 = 0 →
      0 < ℓ q.1.2 → 0 < ℓ q'.1.2 → ∀ x, i x = q.2.proj → oX.PreservesAt oY Φ x := by
    intro q hq q' hq' he ℓ h0 h1 h2 x hx
    rw [hSf] at hq
    rw [hTf] at hq'
    obtain ⟨s, b, hb, rfl⟩ := hq
    obtain ⟨s', b', hb', rfl⟩ := hq'
    obtain rfl : x = s := hii hx
    obtain rfl : s' = Φ x := hji ((congrArg Bundle.TotalSpace.proj he).trans (hΦ x).symm)
    let A : TangentSpace (𝓡∂ 2) x ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) (Φ x) :=
      LinearEquiv.ofBijective (show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) from
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x).toLinearMap) (hbij x)
    refine ⟨A, fun v => rfl, ?_⟩
    have e : (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) j (Φ x) (b' 1) : V) =
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) i x (b 1) : V) :=
      congrArg (fun q : TangentBundle 𝓘(ℝ, V) V => (q.2 : V)) he
    have hA1 : A (b 1) = b' 1 := hjd (Φ x) ((hchain x (b 1)).trans e.symm)
    have hpos : 0 < b'.repr (A (b 0)) 0 := by
      let φ : TangentSpace (𝓡∂ 2) (Φ x) →ₗ[ℝ] ℝ := ℓ ∘ₗ (show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] V from
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) j (Φ x)).toLinearMap)
      have h1' : φ (b' 1) = 0 := (congrArg ℓ e).trans h0
      have h2' : 0 < φ (b' 0) := h2
      have h3 : 0 < φ (A (b 0)) := lt_of_lt_of_eq h1 (congrArg ℓ (hchain x (b 0)).symm)
      rw [← b'.sum_repr (A (b 0)), map_sum, Fin.sum_univ_two, map_smul, map_smul, h1', smul_zero,
        add_zero, smul_eq_mul] at h3
      exact (mul_pos_iff_of_pos_right h2').1 h3
    have hmap : _root_.Orientation.map (Fin 2) A b.orientation = b'.orientation := by
      rw [← Basis.orientation_map, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply,
        Matrix.det_fin_two]
      simp [Basis.toMatrix_apply, hA1, hpos]
    rw [hb, hb', ← Manifold.Orientation.reindex_map_apply] at hmap
    exact (Manifold.Orientation.reindex_finCongr_self _ _).trans
      ((_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (Φ x)) σ).injective hmap)
  rw [hSf]
  rintro _ ⟨s, b, hb, rfl⟩
  obtain ⟨C, hCS, hCp, hsC, q, hq, q', hq', he, hqC, ℓ, h0, h1, h2⟩ :=
    h (i s) (hSc ▸ mem_range_self s)
  have hpre : IsPreconnected (i ⁻¹' C) := by
    rw [← (hi.continuous.isClosedEmbedding hii).isInducing.isPreconnected_image,
      image_preimage_eq_of_subset (hSc ▸ hCS)]
    exact hCp
  obtain ⟨s₀, hs₀⟩ := hSc.subset (hCS hqC)
  obtain ⟨A, hA, hAo⟩ := (hside q hq q' hq' he ℓ h0 h1 h2 s₀ hs₀).of_isPreconnected hpre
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

end Lasagna

end
