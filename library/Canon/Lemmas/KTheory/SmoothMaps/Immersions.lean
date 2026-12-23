/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SmoothMaps.FiniteProjections
import Canon.Lemmas.KTheory.SmoothMaps.OrbitFunctions
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Equivariant embeddings in representations

A manifold with a smooth action of a compact Lie group has an equivariant smooth map to a unitary
representation that is injective on a given compact set and an immersion at its points.

## Main results

* `KTheory.SmoothMaps.exists_immersion`: the map without the action.
* `KTheory.SmoothMaps.exists_equivariant`: an equivariant map from one without the action.
* `KTheory.SmoothMaps.exists_embedding`: the equivariant map.
-/

open Filter Function Topology Metric Manifold Set Module
open scoped ContDiff

noncomputable section

namespace KTheory.SmoothMaps

/-- **Whitney's embedding near a compact set.**  A manifold has a smooth map to a complex vector
space that is injective on a given compact set and an immersion at its points. -/
theorem exists_immersion {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] {K : Set M}
    (hK : IsCompact K) : ∃ (n : ℕ) (e : M → EuclideanSpace ℂ (Fin n)),
      ContMDiff (𝓡 m) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ e ∧ InjOn e K ∧
        ∀ y ∈ K, Injective (mvfderiv (𝓡 m) e y) := by
  let f (z : M) : SmoothBumpFunction (𝓡 m) z := Classical.arbitrary _
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun z => {y | f z =ᶠ[𝓝 y] 1})
    fun z _ => (f z).eventuallyEq_one.eventually_nhds
  let F (y : M) (z : t) : EuclideanSpace ℝ (Fin m) × ℝ :=
    (f z y • extChartAt (𝓡 m) (z : M) y, f z y)
  have hF : ContMDiff (𝓡 m) 𝓘(ℝ, t → EuclideanSpace ℝ (Fin m) × ℝ) ∞ F :=
    contMDiff_pi_space.2 fun z =>
      ((f z).contMDiff_smul contMDiffOn_extChartAt).prodMk_space (f z).contMDiff
  let A : (t → EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ (t → EuclideanSpace ℝ (Fin m) × ℝ))) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let B (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 fun i => (v i : ℂ)
        map_add' := fun v w => by ext i; simp
        map_smul' := fun c v => by ext i; simp }
  have hB (n : ℕ) : Injective (B n) := fun v w h => by
    ext i
    exact Complex.ofReal_injective (congrArg (fun u : EuclideanSpace ℂ (Fin n) => u i) h)
  have hs {z : M} {y : M} (h : f z y = 1) : y ∈ (chartAt (EuclideanSpace ℝ (Fin m)) z).source :=
    (f z).support_subset_source (by simp [h])
  let C := (B _).comp A.toContinuousLinearMap
  have hC : Injective C := (hB _).comp A.injective
  refine ⟨_, fun y => C (F y), C.contDiff.contMDiff.comp hF, fun x hx y hy h => ?_, fun y hy => ?_⟩
  · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht hx)
    have h1 := congrFun (hC h) ⟨z, hz⟩
    have h2 : f z x = 1 := hxz.self_of_nhds
    have h3 : f z x = f z y := congrArg Prod.snd h1
    have h4 : f z x • extChartAt (𝓡 m) z x = f z y • extChartAt (𝓡 m) z y := congrArg Prod.fst h1
    rw [← h3, h2, one_smul, one_smul] at h4
    exact (extChartAt (𝓡 m) z).injOn (by simpa using hs h2) (by simpa using hs (h3 ▸ h2)) h4
  · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
    have h1 := (C.hasMFDerivAt (x := F y)).comp y
      (hF.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt
    let L : (t → EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.proj ⟨z, hz⟩)
    have h2 := (L.hasMFDerivAt (x := F y)).comp y
      (hF.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt
    have h3 : L ∘ F =ᶠ[𝓝 y] extChartAt (𝓡 m) z := by
      filter_upwards [hyz] with q hq
      change f z q • extChartAt (𝓡 m) z q = extChartAt (𝓡 m) z q
      rw [hq, Pi.one_apply, one_smul]
    have h4 := (h2.congr_of_eventuallyEq h3.symm).mfderiv
    have h5 := (isInvertible_mfderiv_extChartAt (I := 𝓡 m) (x := z) (y := y)
      (by simpa using hs hyz.self_of_nhds)).injective
    rw [h4] at h5
    have h6 : Injective (mfderiv (𝓡 m) 𝓘(ℝ, t → EuclideanSpace ℝ (Fin m) × ℝ) F y) :=
      Injective.of_comp (f := L) h5
    rw [mvfderiv]
    have h7 := h1.mfderiv
    rw [show (fun y => C (F y)) = C ∘ F from rfl, h7]
    exact hC.comp h6

/-- **Equivariant maps to representations.**  A smooth map to a vector space that is an immersion at
the points of a compact set gives an equivariant one to a finite-dimensional unitary representation,
which is injective on the set if the map is. -/
theorem exists_equivariant {m : ℕ} {G M V : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [MulAction G M]
    [ContinuousSMul G M] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [SecondCountableTopology V] (k : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin k)) G]
    [LieGroup (𝓡 k) ∞ G] [ContMDiffSMul (𝓡 k) (𝓡 m) ∞ G M] {e : M → V}
    (he : ContMDiff (𝓡 m) 𝓘(ℝ, V) ∞ e) {K : Set M} (hK : IsCompact K)
    (hd : ∀ y ∈ K, Injective (mvfderiv (𝓡 m) e y)) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : G →* (W →L[ℂ] W)) (j : M → W), (∀ w, Continuous fun g => ρ g w) ∧
        (∀ g w, ‖ρ g w‖ = ‖w‖) ∧ ContMDiff (𝓡 m) 𝓘(ℝ, W) ∞ j ∧ (∀ g y, j (g • y) = ρ g (j y)) ∧
          (∀ y ∈ K, Injective (mvfderiv (𝓡 m) j y)) ∧ (InjOn e K → InjOn j K) := by
  obtain ⟨𝓗, _, _, _, W, F, hW, hiso, hF, hg, hi, hi'⟩ := exists_squareIntegrable (G := G) k he
  obtain ⟨U, hU⟩ := exists_forall_injective_mvfderiv hW hiso hF hK fun y hy => hi' y (hd y hy)
  obtain ⟨U', hU'⟩ : ∃ U' : FiniteInvariant W, InjOn e K →
      ∀ V', U' ≤ V' → InjOn (fun y => V'.1.starProjection (F y)) K := by
    by_cases h : InjOn e K
    · exact (exists_forall_injOn hW hiso hF hK (fun y hy => hi' y (hd y hy)) fun x hx y hy hxy =>
        h hx hy (hi x y hxy)).imp fun _ h _ => h
    · exact ⟨U, fun h' => (h h').elim⟩
  obtain ⟨T, h1, h2⟩ := FiniteInvariant.directed U U'
  let P : 𝓗 →L[ℂ] T.1 := T.1.orthogonalProjectionOnto
  let ρ : G →* (T.1 →L[ℂ] T.1) :=
    { toFun := fun g => ((W g).comp T.1.subtypeL).codRestrict T.1 fun v => T.2.2 g v v.2
      map_one' := ContinuousLinearMap.ext fun v => Subtype.ext
        (DFunLike.congr_fun (map_one W) (v : 𝓗))
      map_mul' := fun g h => ContinuousLinearMap.ext fun v => Subtype.ext
        (DFunLike.congr_fun (map_mul W g h) (v : 𝓗)) }
  refine ⟨T.1, inferInstance, inferInstance, inferInstance, ρ, fun y => P (F y),
    fun w => (hW w).subtype_mk _, fun g w => hiso g w,
    (P.restrictScalars ℝ).contDiff.contMDiff.comp hF, fun g y => Subtype.ext ?_,
    fun y hy => ?_, fun he x hx y hy h => hU' he T h2 hx hy (congrArg Subtype.val h)⟩
  · exact (congrArg T.1.starProjection (hg g y)).trans (T.starProjection_comm hiso g (F y))
  · have h3 := ((T.1.subtypeL.restrictScalars ℝ).hasMFDerivAt (x := P (F y))).comp y
      (((P.restrictScalars ℝ).contDiff.contMDiff.comp hF).mdifferentiableAt (x := y)
        (by simp)).hasMFDerivAt
    refine (injective_iff_map_eq_zero _).2 fun ξ hξ =>
      (injective_iff_map_eq_zero _).1 (hU T h1 y hy) ξ ?_
    exact (DFunLike.congr_fun h3.mfderiv ξ).trans (congrArg Subtype.val hξ)

/-- **Equivariant embeddings.**  A manifold with a smooth action of a compact Lie group has an
equivariant smooth map to a unitary representation that is injective on a given compact set and an
immersion at its points. -/
theorem exists_embedding {m k : ℕ} {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin k)) G]
    [LieGroup (𝓡 k) ∞ G] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [MulAction G M]
    [ContinuousSMul G M] [ContMDiffSMul (𝓡 k) (𝓡 m) ∞ G M] {K : Set M} (hK : IsCompact K) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W) (_ : FiniteDimensional ℂ W)
      (_ : MulAction G W) (_ : ContinuousSMul G W) (j : M → W),
        (∀ g : G, ∃ L : W →ₗᵢ[ℂ] W, ∀ w, L w = g • w) ∧ ContMDiff (𝓡 m) 𝓘(ℝ, W) ∞ j ∧
          (∀ (g : G) (y), j (g • y) = g • j y) ∧ (∀ y ∈ K, Injective (mvfderiv (𝓡 m) j y)) ∧
            InjOn j K := by
  obtain ⟨n, e, he, hi, hd⟩ := exists_immersion (m := m) hK
  obtain ⟨W, _, _, _, ρ, j, h1, h2, h3, h4, h5, h6⟩ := exists_equivariant (G := G) k he hK hd
  let A : MulAction G W :=
    { smul := fun g w => ρ g w
      one_smul := fun w => DFunLike.congr_fun (map_one ρ) w
      mul_smul := fun g h w => DFunLike.congr_fun (map_mul ρ g h) w }
  refine ⟨W, inferInstance, inferInstance, inferInstance, A, ⟨?_⟩, j,
    fun g => ⟨⟨(ρ g).toLinearMap, h2 g⟩, fun _ => rfl⟩, h3, h4, h5, h6 hi⟩
  exact continuous_prod_of_continuous_lipschitzWith' _ 1 (fun g =>
    LipschitzWith.of_dist_le_mul fun v w => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      exact ((congrArg norm (map_sub (ρ g) v w)).symm.trans (h2 g _)).le) h1

end KTheory.SmoothMaps
