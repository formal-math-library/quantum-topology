/-
Sums of trisections along adapted charts.
-/
import Canon.Lemmas.HandleCalculus.Proofs.AdaptedBall.Replace
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Adapted

/-!
# Sums along adapted charts

The two balls of a sum with a trisection of the four-sphere may be moved, keeping the pieces, to
agree up to radius two with adapted charts.  So the sum is carried to one along adapted charts.

## Main results

* `HandleCalculus.IsSumData.mapSource`: sum data move along a diffeomorphism of the second summand.
* `HandleCalculus.IsSumData.exists_adapted`: the sum along adapted charts.
-/

open Set Function Filter Metric Manifold Module Topology
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

section Source

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [IsManifold (𝓡 4) ∞ N]
  {o : Manifold.Orientation (𝓡 4) M} {oN : Manifold.Orientation (𝓡 4) N} {T T' : Fin 3 → Set M}
  {T₀ : Fin 3 → Set N} {φ : EuclideanSpace ℝ (Fin 4) → M} {ψ : EuclideanSpace ℝ (Fin 4) → N}
  {j : M → M} {j₀ : N → M}

/-- Sum data move along a diffeomorphism of the second summand. -/
theorem IsSumData.mapSource (h : IsSumData o oN T T₀ T' φ ψ j j₀) {F : N ≃ₘ⟮𝓡 4, 𝓡 4⟯ N}
    (hF : oN.Preserves oN F) (hF' : (-oN).Preserves (-oN) F) :
    IsSumData o oN T (fun c => F '' T₀ c) T' φ (F ∘ ψ) j (j₀ ∘ F.symm) := by
  have hsymm : oN.Preserves oN F.symm :=
    hF.of_inverse F.apply_symm_apply (F.contMDiff.mdifferentiable (by simp))
      (F.symm.contMDiff.mdifferentiable (by simp))
  have hne : ∀ {y : N}, y ≠ F (ψ 0) → F.symm y ≠ ψ 0 := fun {y} hy e =>
    hy (by rw [← e, F.apply_symm_apply])
  have hset : F.symm '' {F (ψ 0)}ᶜ = {ψ 0}ᶜ := by
    ext y
    refine ⟨fun ⟨z, hz, e⟩ => e ▸ hne hz, fun hy => ⟨F y, ?_, F.symm_apply_apply y⟩⟩
    exact fun e => hy (F.injective e)
  refine ⟨h.left, ⟨F.toHomeomorph.isOpenEmbedding.comp h.right.1,
      fun x => IsLocalDiffeomorphAt.comp _ _ (h.right.2.1 x) (F.isLocalDiffeomorph _),
      fun c => by ext x; exact (F.injective.mem_set_image).trans (Set.ext_iff.1 (h.right.2.2 c) x)⟩,
    ?_, h.smooth, h.injOn,
    fun x => IsLocalDiffeomorphAt.comp _ _ (F.symm.isLocalDiffeomorph x.1)
      (h.smooth₀ ⟨_, hne x.2⟩),
    fun a ha b hb e => F.symm.injective (h.injOn₀ (hne ha) (hne hb) e), h.preserves,
    fun x hx => (h.preserves₀ _ (hne hx)).comp (hsymm x)
      ((h.smooth₀ ⟨_, hne hx⟩).contMDiffAt.mdifferentiableAt (by simp))
      (F.symm.contMDiff.mdifferentiable (by simp) x), ?_, ?_, fun x hx => ?_, fun c => ?_⟩
  · obtain ⟨oE, h1, h2⟩ := h.exists_orientation
    exact ⟨oE, h1, hF'.comp h2 (F.contMDiff.mdifferentiable (by simp))
      (h.right.2.1.contMDiff.mdifferentiable (by simp))⟩
  · rw [image_comp, comp_apply, hset, h.cover]
  · rw [image_comp, comp_apply, hset, h.overlap]
  · simp [F.symm_apply_apply, h.glue x hx]
  · rw [h.pieces c, image_comp]
    congr 2
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      exact ⟨F x, ⟨mem_image_of_mem _ hx, fun e => hx0 (F.injective e)⟩, F.symm_apply_apply x⟩
    · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hy0⟩, rfl⟩
      rw [F.symm_apply_apply]
      exact ⟨hy, fun e => hy0 (congrArg F e)⟩

end Source

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M} {g g₀ : ℕ} {k k₀ : Fin 3 → ℕ}
  {T T' : Fin 3 → Set M} {T₀ : Fin 3 → Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)}
  {φ₁ : EuclideanSpace ℝ (Fin 4) → M}
  {ψ₁ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
  {j₁ : M → M} {j₂ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 → M}

/-- **A sum with a trisection of the four-sphere is carried to a sum along adapted charts.** -/
theorem IsSumData.exists_adapted
    (hd₁ : IsSumData o (Manifold.sphereOrientation 4) T T₀ T' φ₁ ψ₁ j₁ j₂)
    (hT : IsTrisection g k T) (h0 : IsTrisection g₀ k₀ T₀) :
    ∃ (φ : EuclideanSpace ℝ (Fin 4) → M)
      (ψ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (j : M → M) (j₀ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 → M) (T'' : Fin 3 → Set M)
      (F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M), IsSumChart g k T φ ∧ IsSumChart g₀ k₀ T₀ ψ ∧
      IsSumData o (Manifold.sphereOrientation 4) T T₀ T'' φ ψ j j₀ ∧ ∀ c, F '' T'' c = T' c := by
  obtain ⟨φ₀, ψ₀, hd₀, hφ₀, hψ₀⟩ := hd₁.exists_positive stdOrientation
  obtain ⟨φ, hφ, hφo⟩ := hT.exists_adapted o stdOrientation
  obtain ⟨ψ, hψ, hψo⟩ := h0.exists_adapted (-Manifold.sphereOrientation 4) stdOrientation
  have hψl := hψ.isTrisectionChart
  obtain ⟨K, hK, hKi, hKr, hKψ⟩ := exists_complementEmbedding hψl.2.1 hψl.1.injective hψo
  obtain ⟨j, j₀, hd, -, -⟩ :=
    exists_sumData_localReplace hφ.isTrisectionChart hψl hφo hψo hK hKi hKr hKψ
  obtain ⟨G, hG, hGe⟩ := exists_isPieceMove_eqOn hT.isLocallyTrisected.exists_chart
    hT.isLocallyTrisected.isConnected.isPreconnected hd₀.left hφ.isTrisectionChart hφ₀ hφo 2
  obtain ⟨G₀, hG₀, hG₀e⟩ := exists_isPieceMove_eqOn h0.isLocallyTrisected.exists_chart
    h0.isLocallyTrisected.isConnected.isPreconnected hd₀.right hψl hψ₀ hψo 2
  have hd₂ := hd₀.map (F := G) (hG.preserves o)
  rw [show (fun c => G '' T c) = T from funext hG.image_eq] at hd₂
  have hd₃ := hd₂.mapSource (F := G₀) (hG₀.preserves _) (hG₀.preserves _)
  rw [show (fun c => G₀ '' T₀ c) = T₀ from funext hG₀.image_eq] at hd₃
  obtain ⟨F, -, hFe⟩ := hd.exists_diffeomorph hd₃
    (hGe.mono ball_subset_closedBall).symm (hG₀e.mono ball_subset_closedBall).symm
  exact ⟨φ, ψ, j, j₀, _, F, hφ, hψ, hd, hFe⟩

end HandleCalculus

end
