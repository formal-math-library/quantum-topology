/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.InvariantSubspaces
import Canon.Lemmas.KTheory.SmoothMaps.Derivatives

/-!
# Projections of immersions to finite-dimensional representations

An immersion of a manifold in a unitary representation of a compact group remains an immersion on a
compact set after the projection to a finite-dimensional invariant subspace.

## Main results

* `KTheory.SmoothMaps.exists_forall_injective_mvfderiv`: the derivative remains injective.
* `KTheory.SmoothMaps.exists_forall_injOn`: the map remains injective.
-/

open Filter Function Topology Metric Manifold Set
open scoped ContDiff

noncomputable section

namespace KTheory.SmoothMaps

section projections

variable {E : Type*} [Group E] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
  {W : E →* (𝓗 →L[ℂ] 𝓗)}

/-- The projection to a larger invariant subspace has a smaller kernel. -/
theorem starProjection_eq_zero_of_le {V V' : FiniteInvariant W} (h : V ≤ V') {v : 𝓗}
    (hv : V'.1.starProjection v = 0) : V.1.starProjection v = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff] at hv ⊢
  exact Submodule.orthogonal_le h hv

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  {F : M → 𝓗} {K : Set M}

/-- The projection of a smooth map. -/
private theorem contMDiff_starProjection (hF : ContMDiff (𝓡 m) 𝓘(ℝ, 𝓗) ∞ F)
    (V : FiniteInvariant W) :
    ContMDiff (𝓡 m) 𝓘(ℝ, 𝓗) ∞ fun y => V.1.starProjection (F y) :=
  (V.1.starProjection.restrictScalars ℝ).contDiff.contMDiff.comp hF

/-- The derivative of the projection of a smooth map. -/
private theorem mvfderiv_starProjection (hF : ContMDiff (𝓡 m) 𝓘(ℝ, 𝓗) ∞ F)
    (V : FiniteInvariant W) (y : M) (ξ : TangentSpace (𝓡 m) y) :
    mvfderiv (𝓡 m) (fun y => V.1.starProjection (F y)) y ξ =
      V.1.starProjection (mvfderiv (𝓡 m) F y ξ) := by
  have h := ((V.1.starProjection.restrictScalars ℝ).hasMFDerivAt (x := F y)).comp y
    (hF.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt
  exact DFunLike.congr_fun h.mfderiv ξ

variable [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [CompleteSpace 𝓗]

/-- A compact set without zero goes to a set without zero under the projection to a
finite-dimensional invariant subspace. -/
theorem exists_forall_starProjection_ne_zero (hW : ∀ v, Continuous fun e => W e v)
    (hiso : ∀ e v, ‖W e v‖ = ‖v‖) {s : Set 𝓗} (hs : IsCompact s) (h0 : (0 : 𝓗) ∉ s) :
    ∃ V : FiniteInvariant W, ∀ v ∈ s, V.1.starProjection v ≠ 0 := by
  refine hs.elim_directed_cover (fun V : FiniteInvariant W => {v | V.1.starProjection v ≠ 0})
    (fun V => isOpen_ne.preimage V.1.starProjection.continuous) (fun v hv => ?_) fun V V' => ?_
  · by_contra h
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at h
    have h1 : v ∈ (⨆ V : FiniteInvariant W, V.1).topologicalClosureᗮ := by
      rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨V, hV⟩ :=
        (Submodule.mem_iSup_of_directed _ fun a b => FiniteInvariant.directed a b).1 hu
      exact (Submodule.mem_orthogonal _ _).1
        ((Submodule.starProjection_apply_eq_zero_iff _).1 (h V)) u hV
    rw [topologicalClosure_iSup_finiteInvariant hW hiso, Submodule.top_orthogonal_eq_bot] at h1
    exact h0 ((Submodule.mem_bot ℂ).1 h1 ▸ hv)
  · obtain ⟨U, h1, h2⟩ := FiniteInvariant.directed V V'
    exact ⟨U, fun v hv => mt (starProjection_eq_zero_of_le h1) hv,
      fun v hv => mt (starProjection_eq_zero_of_le h2) hv⟩

variable [IsManifold (𝓡 m) ∞ M]

/-- An immersion at the points of a compact set remains one after the projection to a
finite-dimensional invariant subspace. -/
theorem exists_forall_injective_mvfderiv (hW : ∀ v, Continuous fun e => W e v)
    (hiso : ∀ e v, ‖W e v‖ = ‖v‖) (hF : ContMDiff (𝓡 m) 𝓘(ℝ, 𝓗) ∞ F) (hK : IsCompact K)
    (hd : ∀ y ∈ K, Injective (mvfderiv (𝓡 m) F y)) :
    ∃ V : FiniteInvariant W, ∀ V', V ≤ V' → ∀ y ∈ K,
      Injective (mvfderiv (𝓡 m) (fun y => V'.1.starProjection (F y)) y) := by
  have hmono {V V' : FiniteInvariant W} (h : V ≤ V') {y : M}
      (hy : Injective (mvfderiv (𝓡 m) (fun y => V.1.starProjection (F y)) y)) :
      Injective (mvfderiv (𝓡 m) (fun y => V'.1.starProjection (F y)) y) := by
    refine (injective_iff_map_eq_zero _).2 fun ξ hξ => (injective_iff_map_eq_zero _).1 hy ξ ?_
    rw [mvfderiv_starProjection hF] at hξ ⊢
    exact starProjection_eq_zero_of_le h hξ
  let O (V : FiniteInvariant W) : Set M :=
    {y | Injective (mvfderiv (𝓡 m) (fun y => V.1.starProjection (F y)) y)}
  have hO (z) (hz : z ∈ K) : z ∈ ⋃ V, O V := by
    let D : EuclideanSpace ℝ (Fin m) →L[ℝ] 𝓗 := mvfderiv (𝓡 m) F z
    obtain ⟨V, hV⟩ := exists_forall_starProjection_ne_zero hW hiso
      ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).image D.continuous) (by
        rintro ⟨ξ, hξ, h⟩
        have h1 : ξ = 0 := hd z hz (h.trans (map_zero D).symm)
        simp [h1] at hξ)
    refine mem_iUnion.2 ⟨V, (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_⟩
    rw [mvfderiv_starProjection hF] at hξ
    let η : EuclideanSpace ℝ (Fin m) := ξ
    by_contra h0
    have h1 : η ≠ 0 := h0
    refine hV (D (‖η‖⁻¹ • η)) ⟨_, by simp [norm_smul, h1], rfl⟩ ?_
    rw [map_smul, ← Complex.coe_smul, map_smul]
    exact (congrArg _ hξ).trans (smul_zero _)
  obtain ⟨V, hV⟩ := hK.elim_directed_cover O
    (fun V => isOpen_injective_mvfderiv ((contMDiff_starProjection hF V).of_le (by simp))) hO
    fun V V' => (FiniteInvariant.directed V V').imp fun U h =>
      ⟨fun y hy => hmono h.1 hy, fun y hy => hmono h.2 hy⟩
  exact ⟨V, fun V' h y hy => hmono h (hV hy)⟩

/-- If the map is also injective on the compact set, the projection to a finite-dimensional
invariant subspace is injective there. -/
theorem exists_forall_injOn (hW : ∀ v, Continuous fun e => W e v)
    (hiso : ∀ e v, ‖W e v‖ = ‖v‖) (hF : ContMDiff (𝓡 m) 𝓘(ℝ, 𝓗) ∞ F) (hK : IsCompact K)
    (hd : ∀ y ∈ K, Injective (mvfderiv (𝓡 m) F y)) (hi : InjOn F K) :
    ∃ V : FiniteInvariant W, ∀ V', V ≤ V' → InjOn (fun y => V'.1.starProjection (F y)) K := by
  have hmono {V V' : FiniteInvariant W} (h : V ≤ V') {x y : M}
      (hy : V'.1.starProjection (F x) = V'.1.starProjection (F y)) :
      V.1.starProjection (F x) = V.1.starProjection (F y) := by
    rw [← sub_eq_zero, ← map_sub] at hy ⊢
    exact starProjection_eq_zero_of_le h hy
  let O (V : FiniteInvariant W) : Set (M × M) :=
    interior {p | V.1.starProjection (F p.1) = V.1.starProjection (F p.2) → p.1 = p.2}
  have hO (p) (hp : p ∈ K ×ˢ K) : p ∈ ⋃ V, O V := by
    obtain ⟨x, y⟩ := p
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨V, hV⟩ := exists_forall_injective_mvfderiv hW hiso hF hK hd
      have h1 := eventually_exists_mfderiv (((contMDiff_starProjection hF V).of_le
        (m := 1) (by simp)) x) (hV V le_rfl x hp.1) one_pos
      have c : Tendsto (fun p : M × M => (x, p)) (𝓝 (x, x)) (𝓝 (x, x, x)) :=
        (Continuous.prodMk_right x).continuousAt
      exact mem_iUnion.2 ⟨V, mem_interior_iff_mem_nhds.2 ((c.eventually h1).mono fun p hp => hp.1)⟩
    · obtain ⟨V, hV⟩ := exists_forall_starProjection_ne_zero hW hiso
        (isCompact_singleton (x := F x - F y)) fun h =>
          hxy (hi hp.1 hp.2 (sub_eq_zero.1 (mem_singleton_iff.1 h).symm))
      have h1 := hV _ rfl
      have hc : Continuous fun p : M × M => V.1.starProjection (F p.1 - F p.2) :=
        V.1.starProjection.continuous.comp
          ((hF.continuous.comp continuous_fst).sub (hF.continuous.comp continuous_snd))
      refine mem_iUnion.2 ⟨V, mem_interior_iff_mem_nhds.2 ?_⟩
      filter_upwards [(isOpen_ne.preimage hc).mem_nhds h1] with p hp hp'
      exact (hp ((map_sub _ _ _).trans (sub_eq_zero.2 hp'))).elim
  obtain ⟨V, hV⟩ := (hK.prod hK).elim_directed_cover O (fun V => isOpen_interior) hO
    fun V V' => (FiniteInvariant.directed V V').imp fun U h =>
      ⟨interior_mono fun y hy hy' => hy (hmono h.1 hy'),
        interior_mono fun y hy hy' => hy (hmono h.2 hy')⟩
  exact ⟨V, fun V' h x hx y hy hxy =>
    interior_subset (hV (show (x, y) ∈ K ×ˢ K from ⟨hx, hy⟩)) (hmono h hxy)⟩

end projections

end KTheory.SmoothMaps
