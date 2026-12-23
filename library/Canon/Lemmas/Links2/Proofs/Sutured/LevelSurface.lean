import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Lemmas.Manifold.HalfSpaceBoundaryPaths
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood

/-!
# Level surfaces of a side in the official sutured manifold

A side `0 ≤ h` in a three-manifold without boundary has a copy that is an official sutured manifold.
The zeros of a function on the side that is regular there, also along the edge, form a properly
embedded surface of the copy, with points of both signs near each of its points.

## Main results

* `Published2.Links.Sutured.IsLevelOn.isSmoothTwoSidedSurface`
* `Published2.Links.Sutured.IsLevelOn.isProperSubmanifold`
* `Published2.Links.Sutured.IsLevelOn.frequently_sign`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Published2.Links.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : _root_.Sutured.SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N} {h s g : N → ℝ} {e : M → N}
  {U Z : Set N} {x : M}

/-- The differential of the identification with the side is onto. -/
theorem surjective_mfderiv (hc : γ.IsSideCopy o₀ h s e) (x : M) :
    Surjective (mfderiv (𝓡∂ 3) (𝓡 3) e x) := by
  have h : Injective (mfderiv (𝓡∂ 3) (𝓡 3) e x).toLinearMap := hc.injective_mfderiv x
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 3) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) (e x)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 h

/-- The boundary points are those that go to the edge. -/
theorem mem_boundary_iff (hc : γ.IsSideCopy o₀ h s e) (x : M) :
    x ∈ (𝓡∂ 3).boundary M ↔ h (e x) = 0 := by
  rw [← hc.isEmbedding.injective.mem_set_image, hc.image_boundary, mem_ofPred_eq]

/-- A function that is regular at a point of the side, along the edge if the point is there, is
regular on the copy, along the boundary if the point is there. -/
theorem exists_mfderiv_comp_ne_zero (hc : γ.IsSideCopy o₀ h s e)
    (hh : Canon.Chartwise.IsCompactSide h) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (e x))
    (hr : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (e x) ≠ 0)
    (ht : h (e x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, g y)) (e x))) :
    ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (g ∘ e) x v ≠ (0 : ℝ) := by
  have hed : MDifferentiableAt (𝓡∂ 3) (𝓡 3) e x := (hc.contMDiff x).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp x hg hed
  by_cases hb : x ∈ (𝓡∂ 3).boundary M
  · have hb0 := (mem_boundary_iff hc x).1 hb
    have hhd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (e x) :=
      (hh.contMDiff _).mdifferentiableAt (by simp)
    obtain ⟨w, hw⟩ := ht hb0 ((0 : ℝ), (1 : ℝ))
    obtain ⟨v, rfl⟩ := surjective_mfderiv hc x w
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, g y)) (e x) :=
      hhd.prodMk_space hg
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) h (e x) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, g y)) (e x))) :=
      HasMFDerivAt.comp (e x) (g := Prod.fst) (f := fun y => (h y, g y))
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt hd.hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) g (e x) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, g y)) (e x))) :=
      HasMFDerivAt.comp (e x) (g := Prod.snd) (f := fun y => (h y, g y))
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt hd.hasMFDerivAt
    have hw1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (e x) (mfderiv (𝓡∂ 3) (𝓡 3) e x v) = (0 : ℝ) := by
      rw [h1.mfderiv]; exact congrArg Prod.fst hw
    have hw2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (e x) (mfderiv (𝓡∂ 3) (𝓡 3) e x v) = (1 : ℝ) := by
      rw [h2.mfderiv]; exact congrArg Prod.snd hw
    refine ⟨v, fun _ => ?_, ?_⟩
    · -- the height is constant on the boundary, so its differential is a multiple of `v 0`
      let φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (h ∘ e) x
      have hφ : φ = (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (e x)).comp
          (mfderiv (𝓡∂ 3) (𝓡 3) e x) := mfderiv_comp x hhd hed
      have hker : ∀ u : EuclideanSpace ℝ (Fin 3), u 0 = 0 → φ u = 0 := fun u hu =>
        Manifold.HalfSpace.mfderiv_eq_zero_of_const_on_boundary hb (hhd.comp x hed)
          (Eventually.of_forall fun w hw => by
            show h (e w) = h (e x)
            rw [(mem_boundary_iff hc w).1 hw, hb0]) hu
      let u₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
      have hsplit : ∀ u : EuclideanSpace ℝ (Fin 3), φ u = u 0 * φ u₀ := fun u => by
        have h := hker (u - u 0 • u₀) (by simp [u₀])
        rwa [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h
      have hne : φ u₀ ≠ 0 := fun h0 => hh.regular (e x) hb0 <| by
        ext w
        obtain ⟨u, rfl⟩ := surjective_mfderiv hc x w
        have hu : φ u = 0 := (hsplit u).trans (by rw [h0, mul_zero])
        rw [hφ] at hu
        exact hu
      have hv : φ v = 0 := by rw [hφ]; exact hw1
      exact (mul_eq_zero.1 ((hsplit v).symm.trans hv)).resolve_right hne
    · rw [hchain]
      exact fun h => one_ne_zero (α := ℝ) (hw2.symm.trans h)
  · obtain ⟨w, hw⟩ : ∃ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (e x) w ≠ 0 := by
      by_contra! h
      exact hr (ContinuousLinearMap.ext h)
    obtain ⟨v, rfl⟩ := surjective_mfderiv hc x w
    exact ⟨v, fun h => absurd h hb, by rw [hchain]; exact hw⟩

/-- A set `Z` is cut out of the side `0 ≤ h` by the function `g` on the open set `U`: it consists of
the zeros of `g` there, and these are regular, also along the edge. -/
structure IsLevelOn (h g : N → ℝ) (U Z : Set N) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g
  /-- The set is closed. -/
  isClosed : IsClosed Z
  /-- The function is used on an open set. -/
  isOpen : IsOpen U
  /-- The set consists of zeros. -/
  mem_iff : ∀ y, 0 ≤ h y → (y ∈ Z ↔ y ∈ U ∧ g y = 0)
  /-- The zeros are regular. -/
  regular : ∀ y ∈ Z, 0 ≤ h y → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y ≠ 0
  /-- The zeros on the edge are regular along the edge. -/
  transverse : ∀ y ∈ Z, h y = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (h z, g z)) y)

namespace IsLevelOn

variable (hZ : IsLevelOn h g U Z) (hc : γ.IsSideCopy o₀ h s e)
  (hh : Canon.Chartwise.IsCompactSide h)
include hZ hc

/-- The set in the copy consists of the zeros of the function there. -/
theorem preimage_eq : e ⁻¹' Z = {x ∈ e ⁻¹' U | (g ∘ e) x = 0} :=
  ext fun x => hZ.mem_iff (e x) (hc.range_eq.subset (mem_range_self x))

include hh

/-- The zeros are regular in the copy. -/
theorem exists_mfderiv_ne_zero (hx : x ∈ e ⁻¹' Z) :
    ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (g ∘ e) x v ≠ (0 : ℝ) :=
  exists_mfderiv_comp_ne_zero hc hh ((hZ.contMDiff _).mdifferentiableAt (by simp))
    (hZ.regular _ hx (hc.range_eq.subset (mem_range_self x))) (hZ.transverse _ hx)

/-- The level surface is a smooth two-sided surface in the copy. -/
theorem isSmoothTwoSidedSurface : Canon.IsSmoothTwoSidedSurface (e ⁻¹' Z) :=
  ⟨hZ.isClosed.preimage hc.contMDiff.continuous, e ⁻¹' U, g ∘ e,
    hZ.isOpen.preimage hc.contMDiff.continuous, (hZ.contMDiff.comp hc.contMDiff).contMDiffOn,
    hZ.preimage_eq hc, fun _ hx => hZ.exists_mfderiv_ne_zero hc hh hx⟩

/-- The level surface is an official proper submanifold of the copy. -/
theorem isProperSubmanifold : TopManifold.IsProperSubmanifold 3 2 (e ⁻¹' Z) :=
  (hZ.isSmoothTwoSidedSurface hc hh).isProperlyEmbeddedSurface.isProperSubmanifold

/-- Near each point of the level surface the function takes both signs off the surface. -/
theorem frequently_sign (hx : x ∈ e ⁻¹' Z) :
    (∃ᶠ y in 𝓝[(e ⁻¹' Z)ᶜ] x, 0 < g (e y)) ∧ ∃ᶠ y in 𝓝[(e ⁻¹' Z)ᶜ] x, g (e y) < 0 := by
  obtain ⟨ε, r, c, hε, hce, hcU, -, -, hcr, hmid, -⟩ :=
    Canon.IsSmoothTwoSidedSurface.exists_productNeighbourhood
      (hZ.isClosed.preimage hc.contMDiff.continuous) (hZ.isOpen.preimage hc.contMDiff.continuous)
      (hZ.contMDiff.comp hc.contMDiff).contMDiffOn (hZ.preimage_eq hc)
      fun _ hx => hZ.exists_mfderiv_ne_zero hc hh hx
  let z : Ioo (-1 : ℝ) 1 := ⟨0, by simp⟩
  let τ : Ioo (-1 : ℝ) 1 → M := fun t => c (⟨x, hx⟩, t)
  have hτ : ∀ t, g (e (τ t)) = ε * t := fun t => (hcr ⟨x, hx⟩ t).2
  have hlim : Tendsto τ (𝓝[≠] z) (𝓝[(e ⁻¹' Z)ᶜ] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous τ := hce.continuous.comp (Continuous.prodMk_right _)
      have h0 : τ z = x := hmid ⟨x, hx⟩
      have hz := hcont.tendsto z
      rw [h0] at hz
      exact hz.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ z) hmem
      have h0 := ((hZ.preimage_eq hc).subset hmem).2
      exact ht (Subtype.ext ((mul_eq_zero.1 ((hτ t).symm.trans h0)).resolve_left hε.ne'))
  constructor
  · refine (hlim.mono_left (nhdsWithin_mono z (s := Ioi z) fun t ht => (ne_of_gt ht))).frequently
      (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : z < t)
    exact (mul_pos hε ht).trans_eq (hτ t).symm
  · refine (hlim.mono_left (nhdsWithin_mono z (s := Iio z) fun t ht => (ne_of_lt ht))).frequently
      (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < z)
    exact (hτ t).trans_lt (mul_neg_of_pos_of_neg hε ht)

end IsLevelOn

end Published2.Links.Sutured

end
