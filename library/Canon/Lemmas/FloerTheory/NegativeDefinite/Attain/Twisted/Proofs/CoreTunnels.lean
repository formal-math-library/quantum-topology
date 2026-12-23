/-
The tube with tunnels of a knot read round the new core of a filling.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleDiagrams
import Canon.Lemmas.Manifold3.OrientedSurgeryCompose

/-!
# Tunnels round the new core

A filling of a knot has a tube round its new core, with the new solid torus as closed tube.  The
tunnels of a tube of the knot, compressed off the knot and carried into the filling, are tunnels
of this tube, with the same exterior, surface and collar.  Surgeries along it are surgeries
along the old tube, with the coefficients changed by the matrix of the filling.

## Main results

* `FloerTheory.NegativeDefinite.exists_coreTunnels`: the tube, its filling back, the charts and
  the collar.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Diag
  FloerAnalysis.Surgery

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- The closed cylinder of a tunnel between the planes of its feet, with side at most one. -/
theorem abs_apply_le_one_of_mem {q : E3} (hr : q 0 ^ 2 + q 1 ^ 2 ≤ 1) (hz : |q 2| ≤ 1) (k : Fin 3) :
    |q k| ≤ 1 := by
  have h0 : |q 0| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (q 1)])
  have h1 : |q 1| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (q 0)])
  fin_cases k
  exacts [h0, h1, hz]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
  {p q r s : ℤ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {t : ℕ} {φ : Fin t → E3 → Y}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

/-- **The tunnels round the new core of a filling.** -/
theorem exists_coreTunnels (F : Filling oY T p q r s M oM) (hT : T.PreservesOrientation oY)
    (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) (hC : SurfaceCollar oY T φ oX C) :
    ∃ (K' : Knot.Link (𝓡 3) M 1) (T' : Knot.Tube K') (ψ : Fin t → E3 → M),
      T'.PreservesOrientation oM ∧ (∀ x, T' 0 x = F.h x) ∧
      (∀ y ∈ K.complement, F.extend y ∈ T'.boundaryTorus 0 ↔ y ∈ T.boundaryTorus 0) ∧
      IsTunnelCharts T'.closedTube ψ ∧
      (∀ i x, x 0 ^ 2 + x 1 ^ 2 ≤ 1 → |x 2| ≤ 1 → ψ i x = F.extend (φ i x)) ∧
      tunnelExterior T' ψ = F.extend '' tunnelExterior T φ ∧
      IsSmoothHandlebody (t + 1) (tunnelExterior T' ψ) ∧
      SurfaceCollar oM T' ψ oX (F.extend ∘ C) ∧
      (∃ G : Filling oM T' s (-q) (-r) p Y oY,
        range G.e = (K.complement : Set Y) ∧ ∀ x, G.h x = T 0 x) ∧
      ∀ (a b : ℤ) {P : Type} [TopologicalSpace P] [ChartedSpace E3 P] [IsManifold (𝓡 3) ∞ P]
        (oP : Manifold.Orientation (𝓡 3) P),
        IsOrientedDehnSurgery oY T (fun _ => p * a + r * b) (fun _ => q * a + s * b) oP →
          IsOrientedDehnSurgery oM T' (fun _ => a) (fun _ => b) oP := by
  have hcov : (range F.e ∪ ⋃ _ : Fin 1, range F.h) = univ := by rw [iUnion_const, F.cover]
  obtain ⟨K', T', e', hT', he', hes', heo', hcov', hinv, hglue'⟩ :=
    SurgeryData.exists_dual (T := T) F.isOpenEmbedding F.contMDiff_e F.orientation
      (fun _ : Fin 1 => F.contMDiff_h) (fun _ => F.bijective_mfderiv_h) hcov (fun _ => F.det)
      F.glue'
  have hcore : ∀ i t, K' i t = F.h (t, 0) := fun i t => by rw [← T'.core, hT']
  have hr := SurgeryData.range_eq_complement F.isOpenEmbedding.isInducing
    (fun _ : Fin 1 => F.contMDiff_h.continuous) hcov F.glue' hcore
  have hr' : range e' = (K.complement : Set Y) := by
    ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨z, hz⟩ := (Set.ext_iff.1 hr m).2 m.2
      rw [hinv m z hz.symm]
      exact z.2
    · exact ⟨⟨F.e ⟨y, hy⟩, (Set.ext_iff.1 hr _).1 (mem_range_self _)⟩, hinv _ ⟨y, hy⟩ rfl⟩
  have hT'0 : ∀ x, T' 0 x = F.h x := fun x => hT' 0 x
  have htorus : T'.closedTube = F.solidTorus := by
    ext m
    simp only [Filling.solidTorus, Knot.Tube.closedTube, mem_iUnion, mem_image, hT']
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
  have hK' : ∀ y ∈ K.complement, F.extend y ∈ K'.complement := fun y hy => by
    rw [K'.mem_complement]
    intro i b e
    rw [← T'.core, hT' i] at e
    rw [F.extend_apply ⟨y, hy⟩] at e
    exact SurgeryData.core_notMem_range F.isOpenEmbedding.isEmbedding.isInducing
      (fun _ => F.contMDiff_h.continuous) F.glue' (0 : Fin 1) b ⟨⟨y, hy⟩, e.symm⟩
  -- the compressed charts
  have hβ : ∀ i, ∃ β : E3 → E3, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ β ∧ Injective β ∧
      (∀ x, φ i (β x) ∈ K.complement) ∧ (∀ x : E3, (∀ k, |x k| ≤ 1) → β x = x) ∧
      ∀ x, 1 ≤ |β x 2| ↔ 1 ≤ |x 2| := by
    intro i
    set U := φ i ⁻¹' (K.complement : Set Y)
    have hU : IsOpen U := K.complement.isOpen.preimage (continuous_chart hφ i)
    set c : E3 ≃L[ℝ] (Fin 3 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ
    have hcU : Metric.closedBall (0 : Fin 3 → ℝ) 1 ⊆ c.symm ⁻¹' U := fun x hx =>
      apply_mem_complement_of_abs_le T (continuous_chart hφ i) (hφ.2.2 i)
        ((norm_le_pi_norm x 2).trans (mem_closedBall_zero_iff.1 hx))
    obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : Fin 3 → ℝ) 1).exists_cthickening_subset_open
      (hU.preimage c.symm.continuous) hcU
    rw [cthickening_closedBall hδ.le zero_le_one] at hδU
    refine ⟨boxSquash δ, isLocalDiffeomorph_boxSquash hδ, boxSquash_injective hδ, fun x => ?_,
      fun x hx => PiLp.ext fun k => boxSquash_apply_of_abs_le hδ (hx k),
      fun x => one_le_abs_boxSquash_iff hδ x 2⟩
    have h : c (boxSquash δ x) ∈ Metric.closedBall (0 : Fin 3 → ℝ) (δ + 1) := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
      exact fun k => (abs_boxSquash_lt hδ x k).le.trans (by linarith)
    show boxSquash δ x ∈ U
    simpa using hδU h
  choose β hβd hβi hβU hβid hβ2 using hβ
  set ψ : Fin t → E3 → M := fun i => F.extend ∘ φ i ∘ β i
  have hψeq : ∀ i x, x 0 ^ 2 + x 1 ^ 2 ≤ 1 → |x 2| ≤ 1 → ψ i x = F.extend (φ i x) :=
    fun i x hr hz => by simp [ψ, hβid i x (abs_apply_le_one_of_mem hr hz)]
  have hψ : IsTunnelCharts T'.closedTube ψ := by
    refine ⟨fun i => ⟨fun x => ((hβd i x).comp _ _ ((hφ.1 i).1 _)).comp _ _
      (F.isLocalDiffeomorphAt_extend (hβU i x)), fun x y e => hβi i ((hφ.1 i).2
        (F.extend_injOn (hβU i x) (hβU i y) e))⟩, fun i j hij => ?_, fun i => ?_⟩
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact Set.disjoint_left.1 (hφ.2.1 hij) (mem_range_self (β i x))
        ⟨_, F.extend_injOn (hβU j y) (hβU i x) hy⟩
    · ext x
      rw [htorus]
      exact (F.extend_mem_solidTorus_iff (hβU i x)).trans
        ((Set.ext_iff.1 (hφ.2.2 i) _).trans (hβ2 i x))
  have hbody : tunnelBody T' ψ = F.upperBody φ := by
    rw [tunnelBody_eq hψ, htorus, Filling.upperBody]
    refine congrArg _ (iUnion_congr fun i => ?_)
    rw [image_image]
    exact image_congr fun x hx =>
      hψeq i x (sq_add_sq_lt_one_of_mem_tunnelPiece hx).le hx.2.le
  have hsplit := F.isSmoothHeegaardSplitting hφ hH
  have hext : tunnelExterior T' ψ = F.lowerBody φ := by
    rw [tunnelExterior, hbody]
    refine subset_antisymm (closure_minimal (fun m hm => ?_)
      hsplit.isSmoothHandlebody_fst.isCompact.isClosed) fun m hm => ?_
    · have h : m ∈ F.lowerBody φ ∪ F.upperBody φ := hsplit.union_eq_univ.symm ▸ mem_univ m
      exact h.resolve_right hm
    · by_cases hU : m ∈ F.upperBody φ
      · exact frontier_subset_closure (by rw [frontier_compl]; exact
          hsplit.inter_eq_frontier_snd ▸ ⟨hm, hU⟩)
      · exact subset_closure hU
  have hT'o : T'.PreservesOrientation oM := fun i x => by
    rw [show T' i = F.h from funext (hT' i)]
    exact F.preserves_h x
  refine ⟨K', T', ψ, hT'o, hT'0, fun y hy => ?_, hψ, hψeq, hext, ?_, ?_,
    ⟨⟨e', T 0, he', hes', heo', T.contMDiff_self 0, hT 0,
      by rw [← hcov']; congr 1; ext; simp [Fin.exists_fin_one],
      by linear_combination F.det, hglue' 0⟩, hr', fun _ => rfl⟩, ?_⟩
  · constructor
    · rintro ⟨x, ⟨-, hx⟩, e⟩
      rw [mem_sphere_zero_iff_norm] at hx
      rw [hT'0] at e
      obtain ⟨y', a, w, h1, h2, h3⟩ := SurgeryData.exists_tube_eq F.glue' (0 : Fin 1) (x := x)
        (fun h0 => by simp [h0] at hx)
      have hyy : (y' : Y) = y := F.extend_injOn y'.2 hy (by rw [F.extend_apply, ← h1, e])
      rw [← hyy, h2]
      exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, h3.trans hx⟩
    · rintro ⟨⟨a, w⟩, ⟨-, hw⟩, e⟩
      rw [mem_sphere_zero_iff_norm] at hw
      obtain ⟨x, h1, h2⟩ := SurgeryData.exists_apply_eq (fun _ : Fin 1 => F.det) F.glue'
        (0 : Fin 1) ⟨y, hy⟩ e.symm
      refine ⟨x, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (h2.trans hw)⟩, ?_⟩
      rw [hT'0, F.extend_apply ⟨y, hy⟩, h1]
  · exact hext ▸ hsplit.isSmoothHandlebody_fst
  · refine ⟨hC.isLocalDiffeomorph_comp F, hC.injective_comp F, hC.preserves_comp F,
      fun z => hK' _ (hC.mem_complement z), fun x u => ?_, fun x u => ?_, ?_⟩
    · rw [hext]
      exact hC.mem_lowerBody_iff F x u
    · rw [hbody]
      exact hC.mem_upperBody_iff F hφ x u
    · rw [hbody, ← hsplit.inter_eq_frontier_snd, F.lowerBody_inter_upperBody hφ, ← hC.range_level,
        ← range_comp]
      rfl
  · rintro a b P _ _ _ oP ⟨hP, -, e₂, g, r₂, s₂, he₂, hes₂, heo₂, hgs, hgo, hcov₂, hdet₂, hglue₂⟩
    obtain ⟨E, hE, hEs, hEo, hEcov, hEglue⟩ :=
      SurgeryData.exists_compose he' hes' heo' hglue' hr' (fun _ _ => rfl) he₂ hes₂ heo₂ hcov₂
        hglue₂
    refine ⟨hP, hT'o, E, g, fun i => s * r₂ i - r * s₂ i, fun i => p * s₂ i - q * r₂ i,
      hE, hEs, hEo, hgs, hgo, hEcov, fun i => ?_, fun i m t u θ hm => hEglue i m t u θ ?_⟩
    · linear_combination hdet₂ i
    · have hd : (s : ℝ) * p - q * r = 1 := by exact_mod_cast F.det
      rw [hm]
      congr 2
      · push_cast [Pi.neg_apply]
        linear_combination -(θ * b) * hd
      · congr 4
        push_cast [Pi.neg_apply]
        linear_combination -(θ * a) * hd

end FloerTheory.NegativeDefinite

end
