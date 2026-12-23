import Canon.Lemmas.Topology.SuperlevelComponent
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SphereCritical
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Zigzag
import Canon.Published3.Manifold.ReebEdge
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Edges of the Reeb graph of a function on the unit sphere

A proof about bridge spheres follows the edges `Canon.BridgeSphere.IsEdge g σ τ A` between the
saddles of a function `g` on the unit sphere of space.  They are the edges of the Reeb graph of the
restriction of `g` to the sphere, `Published3.IsReebEdge`, whose two ends are saddles.

## Main result

* `Published3.Links.ReebEdge.isEdge_iff`: the two notions of an edge agree.
-/

open Canon.BridgeSphere Manifold Metric Module Set Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace Published3.Links.ReebEdge

variable {g : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The critical points of a function on the unit sphere. -/
theorem isCriticalPoint_iff (hg : Differentiable ℝ g)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsCriticalPoint (𝓡 2) (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => g x) x ↔
      (x : EuclideanSpace ℝ (Fin 3)) ∈ sphereCritical g := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hv : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) x :=
    (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => g x) x :=
    (hg x).mdifferentiableAt.comp x hv
  have h : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => g x) x =
      (fderiv ℝ g x).comp (mvfderiv (𝓡 2)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) x) :=
    (mfderiv_comp x (hg x).mdifferentiableAt hv).trans (by rw [mfderiv_eq_fderiv]; rfl)
  rw [mem_sphereCritical_iff hg, and_iff_right (mem_sphere_zero_iff_norm.1 x.2), IsCriticalPoint,
    and_iff_right hd, h]
  have hr (v : EuclideanSpace ℝ (Fin 3)) : ⟪(x : EuclideanSpace ℝ (Fin 3)), v⟫ = 0 ↔
      v ∈ (mvfderiv (𝓡 2)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) x).range := by
    rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right]
  refine ⟨fun h0 v hv => ?_, fun h0 => ContinuousLinearMap.ext fun u => h0 _ ((hr _).2 ⟨u, rfl⟩)⟩
  obtain ⟨u, rfl⟩ := (hr v).1 hv
  exact DFunLike.congr_fun h0 u

/-- **The edges agree.**  Let `g` be a differentiable function on space.  A set `A` is an edge from
the point `σ` up to the point `τ` for the proof exactly when both points are saddles and `A` is an
edge from `σ` up to `τ` of the Reeb graph of the restriction of `g` to the unit sphere. -/
theorem isEdge_iff (hg : Differentiable ℝ g) {σ τ : EuclideanSpace ℝ (Fin 3)}
    {A : Set (EuclideanSpace ℝ (Fin 3))} :
    IsEdge g σ τ A ↔ (IsJoin g σ ∨ IsJoin (fun x => -g x) σ) ∧
      (IsJoin g τ ∨ IsJoin (fun x => -g x) τ) ∧
        ∃ (p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (B : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)), p = σ ∧ q = τ ∧ (↑) '' B = A ∧
            IsReebEdge (𝓡 2) (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => g x) p q B := by
  have hcrit {x : EuclideanSpace ℝ (Fin 3)} (hx : IsJoin g x ∨ IsJoin (fun x => -g x) x) :
      x ∈ sphereCritical g := by
    rcases hx with hx | hx
    · exact hx.1
    · have h := (mem_sphereCritical_iff hg.neg).1 hx.1
      refine (mem_sphereCritical_iff hg).2 ⟨h.1, fun v hv => ?_⟩
      have h' := h.2 v hv
      rw [fderiv_neg] at h'
      simpa using h'
  have hset (p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      {x | ‖x‖ = 1 ∧ g p < g x ∧ g x < g q} =
        (↑) '' {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | g p < g x ∧ g x < g q} := by
    ext x
    exact ⟨fun h => ⟨⟨x, mem_sphere_zero_iff_norm.2 h.1⟩, h.2, rfl⟩,
      fun ⟨y, hy, e⟩ => e ▸ ⟨mem_sphere_zero_iff_norm.1 y.2, hy⟩⟩
  constructor
  · intro h
    obtain ⟨p, rfl⟩ : ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, p = σ :=
      ⟨⟨σ, mem_sphere_zero_iff_norm.2 (norm_of_mem_sphereCritical (hcrit h.lower))⟩, rfl⟩
    obtain ⟨q, rfl⟩ : ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, q = τ :=
      ⟨⟨τ, mem_sphere_zero_iff_norm.2 (norm_of_mem_sphereCritical (hcrit h.upper))⟩, rfl⟩
    obtain ⟨y, hy, hA⟩ := h.component
    rw [hset] at hA
    obtain ⟨x, hx, rfl⟩ := connectedComponentIn_subset _ _ (hA ▸ hy)
    rw [← IsEmbedding.subtypeVal.image_connectedComponentIn_eq] at hA
    subst hA
    refine ⟨h.lower, h.upper, p, q, _, rfl, rfl, rfl, (isCriticalPoint_iff hg p).2 (hcrit h.lower),
      (isCriticalPoint_iff hg q).2 (hcrit h.upper), ⟨x, hx, rfl⟩, fun z hz hz' => ?_,
      closure_subtype.2 h.mem_lower, closure_subtype.2 h.mem_upper⟩
    exact (h.critical.subset ⟨(isCriticalPoint_iff hg z).1 hz', mem_image_of_mem _ hz⟩).elim
  · rintro ⟨hσ, hτ, p, q, B, rfl, rfl, rfl, h⟩
    obtain ⟨x, hx, hB⟩ := h.isComponent
    refine ⟨hσ, hτ, ⟨x, mem_image_of_mem _ (hB ▸ mem_connectedComponentIn hx), ?_⟩, ?_,
      closure_subtype.1 h.lower_mem_closure, closure_subtype.1 h.upper_mem_closure⟩
    · rw [hset, ← IsEmbedding.subtypeVal.image_connectedComponentIn_eq, ← hB]
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨hz, z, hzB, rfl⟩
      exact h.not_isCriticalPoint z hzB ((isCriticalPoint_iff hg z).2 hz)

end Published3.Links.ReebEdge
