/-
Trajectories and positive normals in unions of two open handlebodies.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Basic
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold3.HandlebodyUnionField
import Canon.Lemmas.Manifold3.RayField

/-!
# Trajectories and positive normals in unions of two open handlebodies

In the union of two open handlebodies the trajectory through a point of the surface contains the
rays of the two gradient-like fields, and a positive normal of the complex tangencies of an open
handlebody is one of those of the union.

## Main results

* `FloerAnalysis.IsPositiveNormalAt.map`: positive normals in an open part.
* `FloerAnalysis.TriangleSpinClass.image_ray_subset_trajectory`,
  `FloerAnalysis.TriangleSpinClass.image_ray_snd_subset_trajectory`: the two rays of a trajectory.
-/

open Filter Function Module Set Topology
open Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- A trajectory accumulates at the zero from which it starts. -/
theorem IsRayChart.ray_subset_closure {S V : Type} [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V] [IsManifold (𝓡 3) ∞ V] {k : S × ℝ → V}
    {w : ∀ y : V, TangentSpace (𝓡 3) y} {K : Set S} {c : V} {n : ℕ}
    {e : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 3))} (h : IsRayChart k w K c n e) {p : S}
    (hp : p ∈ K) : ray e (e (k (p, 0))) ⊆ closure (range fun t => k (p, t)) := by
  have he (t : ℝ) (ht : t ≤ 1) : e.symm (Real.exp t • e (k (p, 0))) = k (p, t) := by
    rw [← h.apply_end p hp t ht, e.left_inv (h.end_mem_source p hp t ht)]
  rintro _ ⟨s, ⟨hs, hs1⟩, rfl⟩
  obtain rfl | hs := hs.eq_or_lt
  · have h0 : Tendsto (fun t => e.symm (Real.exp t • e (k (p, 0)))) atBot
        (𝓝 (e.symm ((0 : ℝ) • e (k (p, 0))))) := by
      refine Tendsto.comp (e.continuousAt_symm ?_) (Real.tendsto_exp_atBot.smul_const _)
      rw [zero_smul, ← h.apply_center]
      exact e.map_source h.mem_source
    exact mem_closure_of_tendsto h0 ((eventually_le_atBot 1).mono fun t ht => ⟨t, (he t ht).symm⟩)
  · exact subset_closure ⟨Real.log s, by
      simp only [← he _ ((Real.log_nonpos hs.le hs1).trans zero_le_one), Real.exp_log hs]⟩

end Manifold3

namespace FloerAnalysis

variable {V M : Type} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V]
  [IsManifold (𝓡 3) ∞ V] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oV : Manifold.Orientation (𝓡 3) V} {oM : Manifold.Orientation (𝓡 3) M}

/-- **Positive normals in an open part** of a three-manifold are those of the manifold. -/
theorem IsPositiveNormalAt.map {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {j : M → X} {u : V → M}
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x} {y : V}
    {v : TangentSpace (𝓡 3) y} (h : IsPositiveNormalAt oV (fun y => j (u y)) J y v)
    (hu : MDifferentiableAt (𝓡 3) (𝓡 3) u y) (ho : oV.PreservesAt oM u y)
    (hj : MDifferentiableAt (𝓡 3) (𝓡∂ 4) j (u y)) :
    IsPositiveNormalAt oM j J (u y) (mfderiv (𝓡 3) (𝓡 3) u y v) := by
  obtain ⟨A, hA, -⟩ := id ho
  have hd (w) : mfderiv (𝓡 3) (𝓡∂ 4) (fun y => j (u y)) y w =
      mfderiv (𝓡 3) (𝓡∂ 4) j (u y) (A w) := by
    rw [hA]
    exact DFunLike.congr_fun (mfderiv_comp y hj hu) w
  refine ⟨fun w hw => h.1 (A.symm w) ?_, fun b hb hJ => ?_⟩
  · rw [hd, hd, A.apply_symm_apply, hA]
    exact hw
  · have hb' := h.2 (b.map A.symm) (by rw [Basis.map_apply, hb, ← hA, A.symm_apply_apply])
      (by simpa only [hd, Basis.map_apply, A.apply_symm_apply] using hJ)
    obtain ⟨c, hc, hcb⟩ := ho.exists_basis rfl _ hb'
    rw [← hc]
    congr 1
    ext1 i
    refine Eq.trans ?_ (hcb i)
    rw [← hA]
    simp

namespace TriangleSpinClass

variable {S V₁ V₂ : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [TopologicalSpace V₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V₁]
  [IsManifold (𝓡 3) ∞ V₁] [TopologicalSpace V₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V₂]
  [IsManifold (𝓡 3) ∞ V₂] {d : ℕ} {a : Fin d → Circle → S} {z : S} {k₁ : S × ℝ → V₁}
  {k₂ : S × ℝ → V₂} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {oV₁ : Manifold.Orientation (𝓡 3) V₁}
  {oV₂ : Manifold.Orientation (𝓡 3) V₂} {u : V₁ → M} {v : V₂ → M}
  {w₁ : ∀ y : V₁, TangentSpace (𝓡 3) y} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {c₁ : Option (Fin d) → V₁}
  {e₁ : Option (Fin d) → OpenPartialHomeomorph V₁ (EuclideanSpace ℝ (Fin 3))} {p : S}

/-- The trajectory through a point of the surface. -/
private theorem isMIntegralCurve_end (h : IsHandlebodyUnion k₁ k₂ oV₁ oV₂ oM u v)
    (h₁ : IsOpenHandlebody oS oV₁ a k₁) (hw₁ : IsHandlebodyField a z k₁ w₁ c₁ e₁)
    (hu : ∀ y, w (u y) = mfderiv (𝓡 3) (𝓡 3) u y (w₁ y)) :
    IsMIntegralCurve (fun t => u (k₁ (p, t))) w := fun t => by
  rw [hu]
  exact hw₁.hasMFDerivAt_end h₁ h.isLocalDiffeomorph_fst p t

/-- **The trajectory through a point of the surface** contains the ray of the first handlebody. -/
theorem image_ray_subset_trajectory (h : IsHandlebodyUnion k₁ k₂ oV₁ oV₂ oM u v)
    (h₁ : IsOpenHandlebody oS oV₁ a k₁) (hw₁ : IsHandlebodyField a z k₁ w₁ c₁ e₁)
    (hu : ∀ y, w (u y) = mfderiv (𝓡 3) (𝓡 3) u y (w₁ y)) {i : Option (Fin d)}
    (hp : p ∈ i.elim {z} fun i => range (a i)) :
    u '' Manifold3.ray (e₁ i) (e₁ i (k₁ (p, 0))) ⊆ trajectory w (u (k₁ (p, 0))) := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨_, isMIntegralCurve_end h h₁ hw₁ hu, rfl,
    map_mem_closure h.isLocalDiffeomorph_fst.contMDiff.continuous
      ((hw₁.isRayChart i).ray_subset_closure hp hy) (forall_mem_range.2 fun t => ⟨t, rfl⟩)⟩

/-- It contains the ray of the second handlebody too. -/
theorem image_ray_snd_subset_trajectory (h : IsHandlebodyUnion k₁ k₂ oV₁ oV₂ oM u v)
    (h₁ : IsOpenHandlebody oS oV₁ a k₁) (hw₁ : IsHandlebodyField a z k₁ w₁ c₁ e₁)
    (hu : ∀ y, w (u y) = mfderiv (𝓡 3) (𝓡 3) u y (w₁ y)) {w₂ : ∀ y : V₂, TangentSpace (𝓡 3) y}
    {K : Set S} {c₂ : V₂} {n : ℕ} {e₂ : OpenPartialHomeomorph V₂ (EuclideanSpace ℝ (Fin 3))}
    (he₂ : IsRayChart k₂ w₂ K c₂ n e₂) (hp : p ∈ K) :
    v '' Manifold3.ray e₂ (e₂ (k₂ (p, 0))) ⊆ trajectory w (u (k₁ (p, 0))) := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨_, isMIntegralCurve_end h h₁ hw₁ hu, rfl,
    map_mem_closure h.isLocalDiffeomorph_snd.contMDiff.continuous (he₂.ray_subset_closure hp hy)
      (forall_mem_range.2 fun t => ⟨-t, (h.apply_end p (-t)).trans (by rw [neg_neg])⟩)⟩

end TriangleSpinClass

end FloerAnalysis
