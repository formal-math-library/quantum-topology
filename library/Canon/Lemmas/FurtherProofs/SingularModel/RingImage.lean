/-
Diffeomorphisms of the 3-sphere carry solid tori round the end of an arc to such solid tori.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.TransportModel
import Canon.Lemmas.FurtherProofs.SingularModel.RingTube

/-!
# Images of solid tori round the end of an arc

A diffeomorphism of the 3-sphere which keeps the orientation and carries one link with an arc to
another one carries the solid tori round the end of the arc to solid tori round the end of the other
arc.

## Main results

* `FurtherProofs.InstantonKnot.IsArcLinkEquiv.isModelMap`
* `FurtherProofs.SingularModel.IsRingTube.exists_comp`
-/

open scoped Quaternion ContDiff Topology RealInnerProductSpace Manifold
open Function Set Filter Manifold Metric SingularInstanton SingularInstanton.ArcLink
open FurtherProofs.SingularCube FurtherProofs.SingularModel

noncomputable section

namespace FurtherProofs

variable {m n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Ψ : ℍ[ℝ] → ℂ × ℂ}

/-- **Transport of model maps.** -/
theorem InstantonKnot.IsArcLinkEquiv.isModelMap {A B : ℍ[ℝ] → ℍ[ℝ]} (h : IsArcLinkEquiv Γ Γ' A B)
    (hΨ : IsModelMap Γ' Ψ) : IsModelMap Γ (Ψ ∘ A) := by
  -- tangent vectors
  have key {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x w v : ℍ[ℝ]} {k : ℝ} (hk : k ≠ 0)
      (hx : ‖x‖ = 1) (hw : ⟪x, w⟫ = 0) (hv : ⟪x, v⟫ = 0) {u : ℍ[ℝ]} (hu : fderiv ℝ A x w = k • u)
      {T : ℂ × ℂ →L[ℝ] F} (hT : ∀ y, ⟪A x, y⟫ = 0 → T (fderiv ℝ Ψ (A x) y) = 0 → ∃ l : ℝ, y = l • u)
      (h0 : T (fderiv ℝ (Ψ ∘ A) x v) = 0) : ∃ l : ℝ, v = l • w := by
    rw [fderiv_comp x (hΨ.contDiff.differentiable (by simp) _)
      (h.contDiff.differentiable (by simp) _)] at h0
    obtain ⟨l, hl⟩ := hT _ (h.inner_fderiv hx hv) h0
    refine ⟨l / k, ?_⟩
    rw [← h.fderiv_fderiv hx hv, hl, ← h.fderiv_fderiv hx hw, hu, map_smul, map_smul, smul_smul,
      div_mul_cancel₀ _ hk]
  have hl (i t) : ⟪toQuaternion (Γ.link i t),
      toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) t)⟫ = 0 :=
    inner_deriv_eq_zero_of_norm_eq_one (norm_link i) (hasDerivAt_link i t)
  have ha (s) : ‖toQuaternion (Γ.arcCoe s)‖ = 1 :=
    (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 (Γ.arcCoe_mem_sphere s))
  exact
  { contDiff := hΨ.contDiff.comp h.contDiff
    ne_zero x hx := hΨ.ne_zero _ (h.apply_mem_singularSet hx)
    eventually_mem x hx := (h.contDiff.continuous.continuousAt.eventually
      (hΨ.eventually_mem _ (h.apply_mem_singularSet hx))).mono fun y hy hy' =>
        hy (h.apply_mem_complement hy')
    link i t := by
      obtain ⟨j, s, hs⟩ := h.maps.link i t
      obtain ⟨T, hT, h0, h1⟩ := hΨ.link j s
      obtain ⟨k, hk, h2⟩ := h.exists_fderiv_link hs
      rw [← hs] at h0 h1
      exact ⟨T, hT, h0, fun v hv => key hk (norm_link i t) (hl i t) hv h2 h1⟩
    arc t ht := by
      obtain ⟨s, hs, hts⟩ := h.exists_arc ht
      obtain ⟨k, hk, h2⟩ := h.exists_fderiv_arc ht (Ioo_subset_Icc_self hs) hts
      have h1 := hΨ.arc s hs
      rw [← hts] at h1
      exact ⟨h1.1, h1.2.1, fun v hv => key hk (ha t) (inner_deriv_eq_zero_of_norm_eq_one ha
        (hasDerivAt_toQuaternion (Γ.contDiff_arcCoe.differentiable (by simp) t).hasDerivAt)) hv h2
          h1.2.2⟩ }

/-- **Images of solid tori round the end of an arc.** -/
theorem SingularModel.IsRingTube.exists_comp
    {τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsRingTube Γ Ψ τ)
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : (sphereOrientation 3).Preserves (sphereOrientation 3) Φ)
    (hl : Φ '' Γ.link.carrier = Γ'.link.carrier)
    (ha : Φ '' (Γ.arc '' Icc 0 1) = Γ'.arc '' Icc 0 1) : ∃ Ψ', IsRingTube Γ' Ψ' (Φ ∘ τ) := by
  obtain ⟨A, B, hAB, hA, hB⟩ := InstantonKnot.exists_isArcLinkEquiv hl ha
  have hBΦ (y) : B (toQuaternion (Φ y)) = toQuaternion y := by
    rw [hB, Φ.symm_apply_apply]
  exact ⟨Ψ ∘ B,
  { isModelMap := hAB.symm.isModelMap h.isModelMap
    isLocalDiffeomorph x := (h.isLocalDiffeomorph x).comp _ _ (Φ.isLocalDiffeomorph _)
    injective := Φ.injective.comp h.injective
    preserves := hΦ.comp h.preserves (Φ.contMDiff.mdifferentiable (by simp))
      ((h.isLocalDiffeomorph.contMDiff.comp contMDiff_tonguePoint).mdifferentiable (by simp))
    mem_carrier_iff x := by
      rw [← hl, ← h.mem_carrier_iff]
      exact Φ.injective.mem_set_image
    mem_arc_iff x := by
      rw [← ha, ← h.mem_arc_iff]
      exact Φ.injective.mem_set_image
    eventually_mem := by
      refine eventually_nhdsSet_iff_forall.2 fun y hy => ?_
      have h1 : Φ.symm y ∈ closure (range τ) := by
        refine map_mem_closure Φ.symm.continuous hy ?_
        rintro _ ⟨x, rfl⟩
        exact ⟨x, (Φ.symm_apply_apply _).symm⟩
      filter_upwards [Φ.symm.continuous.continuousAt.eventually
        (eventually_nhdsSet_iff_forall.1 h.eventually_mem _ h1)] with z hz hz'
      have h2 := hAB.symm.apply_mem_complement hz'
      rw [hB] at h2
      rw [comp_apply, hB]
      exact hz h2
    exists_eq := by
      obtain ⟨σ, b, c, hb, hc, h1⟩ := h.exists_eq
      refine ⟨σ, b, c, hb, hc, fun x => ⟨(h1 x).1, (h1 x).2.1, ?_⟩⟩
      exact (congrArg Ψ (hBΦ (τ x))).trans (h1 x).2.2 }⟩

end FurtherProofs
