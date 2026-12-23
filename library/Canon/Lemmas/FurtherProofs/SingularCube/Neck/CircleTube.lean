/-
Solid tori given by coordinates near a circle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Solid tori and coordinates

Let coordinates with values in the solid torus be injective on a compact set, which is mapped onto
the core, and local diffeomorphisms there.  Their inverse gives solid tori round the set.

## Main result

* `FurtherProofs.SingularCube.exists_tube_of_coordinates`
-/

open Set Function Metric Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Solid tori from coordinates.**  The coordinates `Θ` map the compact set `K` onto the core. -/
theorem exists_tube_of_coordinates {Θ : M → Circle × ℂ} {K O : Set M} (hK : IsCompact K)
    (hΘ : ∀ x ∈ K, IsLocalDiffeomorphAt I ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ Θ x) (hi : InjOn Θ K)
    (h0 : ∀ a, (a, 0) ∈ Θ '' K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ V : Set M, IsOpen V ∧ K ⊆ V ∧ V ⊆ O ∧ InjOn Θ V ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ τ : Circle × ℂ → M, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ ∧ Injective τ ∧
        range τ ⊆ V ∧ ∀ p, Θ (τ p) = (p.1, (δ / √(1 + ‖p.2‖ ^ 2)) • p.2) := by
  obtain ⟨x₀, -, -⟩ := h0 1
  have : Nonempty M := ⟨x₀⟩
  obtain ⟨t, ht, hti⟩ := hi.exists_mem_nhdsSet hK
    (fun x hx => (hΘ x hx).contMDiffAt.continuousAt) fun x hx => (hΘ x hx).exists_injOn
  let V := interior t ∩ O ∩ {x | IsLocalDiffeomorphAt I ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ Θ x}
  have hV : IsOpen V := (isOpen_interior.inter hO).inter <| isOpen_iff_mem_nhds.2
    fun x ⟨Φ, hx, h⟩ => mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, h⟩
  have hKV : K ⊆ V := fun x hx =>
    ⟨⟨subset_interior_iff_mem_nhdsSet.2 ht hx, hKO hx⟩, hΘ x hx⟩
  have hVi : InjOn Θ V := hti.mono fun x hx => interior_subset hx.1.1
  obtain ⟨e, he, he', heΘ, hes, hes'⟩ :=
    Manifold.exists_openPartialHomeomorph_of_injOn hV hVi fun x hx => hx.2
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (s := (univ : Set Circle))
    isCompact_univ (isCompact_singleton (x := (0 : ℂ))) e.open_target fun p hp => by
      obtain ⟨x, hx, h⟩ := h0 p.1
      rw [he', show p = Θ x from h ▸ Prod.ext rfl hp.2]
      exact mem_image_of_mem Θ (hKV hx)
  obtain ⟨δ₀, hδ₀, hδv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨V, hV, hKV, fun x hx => hx.1.2, hVi, δ₀, hδ₀, fun δ hδ hδδ₀ => ?_⟩
  let B := OpenPartialHomeomorph.univBall (0 : ℂ) δ
  have hB (z : ℂ) : B z ∈ ball 0 δ := by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hδ]
    exact B.map_source (by simp [B])
  have hBe (p : Circle × ℂ) : (p.1, B p.2) ∈ e.target :=
    huv ⟨hu (mem_univ _), hδv (ball_subset_ball hδδ₀ (hB p.2))⟩
  refine ⟨fun p => e.symm (p.1, B p.2), fun p => ?_, fun p q h => ?_, ?_, fun p => ?_⟩
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ B p.2 := by
      refine Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn B
        OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn ?_ (by simp [B])
      rw [OpenPartialHomeomorph.univBall_target (0 : ℂ) hδ]
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn
    have h2 := (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1 |>.prodMap h1
    exact IsLocalDiffeomorphAt.comp I M h2
      (Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn e.symm hes' hes (hBe p))
  · have h1 := Prod.ext_iff.1 (e.symm.injOn (hBe p) (hBe q) h)
    exact Prod.ext h1.1 (B.injOn (by simp [B]) (by simp [B]) h1.2)
  · rintro _ ⟨p, rfl⟩
    exact he ▸ e.map_target (hBe p)
  · have h : B p.2 = (δ / √(1 + ‖p.2‖ ^ 2)) • p.2 := by
      simp only [B, OpenPartialHomeomorph.univBall, dif_pos hδ]
      show (OpenPartialHomeomorph.unitBallBall (0 : ℂ) δ hδ)
        (OpenPartialHomeomorph.univUnitBall p.2) = _
      simp [OpenPartialHomeomorph.univUnitBall_apply, div_eq_mul_inv, mul_assoc]
    rw [← heΘ, ← h]
    exact e.right_inv (hBe p)

end FurtherProofs.SingularCube
