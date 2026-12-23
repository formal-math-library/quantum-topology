/-
A closed curve that is straight next to a fibre is transverse to it.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Circles

/-!
# Straight curves are transverse

A map to the circle has a collar `u` of its fibre over `1` in which it depends on the height only.
A closed curve that consists of straight lines in this collar, over finitely many points of the
fibre, is transverse to the fibre.

## Main results

* `FurtherProofs.InstantonKnot.IsCircles.isTransverseCurve`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {θ : N → ℂ}

/-- A curve along which a map to the circle turns with non-zero speed is transverse to its fibre. -/
theorem angularForm_ne_zero_of_hasDerivAt {γ : ℝ → N} {t : ℝ} {r : ℝ} (hr : r ≠ 0)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t) (hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ (γ t))
    (h1 : θ (γ t) = 1) (h : HasDerivAt (θ ∘ γ) ((r : ℂ) * I) t) :
    Manifold.angularForm (𝓡 3) θ (γ t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) ≠ 0 := by
  have e : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) = (r : ℂ) * I := by
    refine (DFunLike.congr_fun (mfderiv_comp t hθ hγ) (1 : ℝ)).symm.trans ?_
    rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
    exact one_smul ℝ _
  have h2 : Manifold.angularForm (𝓡 3) θ (γ t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) =
      (2 * Real.pi)⁻¹ * (conj (θ (γ t)) * ((r : ℂ) * I)).im :=
    congrArg (fun a : ℂ => (2 * Real.pi)⁻¹ * (conj (θ (γ t)) * a).im) e
  rw [h2, h1]
  simp [hr, Real.pi_ne_zero]

/-- Where a curve runs through another one with speed zero, its velocity is zero. -/
theorem mfderiv_eq_zero_of_deriv_eq_zero {γ g : ℝ → N} {τ : ℝ → ℝ} {t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) g (τ t)) (hτ : DifferentiableAt ℝ τ t)
    (h : γ =ᶠ[𝓝 t] g ∘ τ) (h0 : deriv τ t = 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) = 0 := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) τ t = 0 := by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring (fderiv_apply_one_eq_deriv.trans h0)
  have h2 := mfderiv_comp t hg hτ.mdifferentiableAt
  rw [h1, ContinuousLinearMap.comp_zero] at h2
  rw [h.mfderiv_eq]
  exact DFunLike.congr_fun h2 (1 : ℝ)

variable {w : Set N} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [T1Space S] {F : Set S} {m : ℝ → ℝ} {m' : ℝ}

/-- A smooth curve that runs in vertical lines of a collar, in which a map to the circle depends on
the height only, is transverse to the fibre of the map. -/
theorem angularForm_ne_zero_of_straight (hθ : IsCircleMap θ) {u : S × ℝ → N} {s : S}
    (hu : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u (s, 0)) (hF : F.Finite)
    (hw : ∀ᶠ p in 𝓝 (s, (0 : ℝ)), u p ∈ w ↔ p.1 ∈ F) (hm : HasDerivAt m m' 0) (hm' : m' ≠ 0)
    (hθu : ∀ᶠ p in 𝓝 (s, (0 : ℝ)), θ (u p) = exp (m p.2 * I)) {γ : ℝ → N} {t : ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hγ' : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ) ≠ 0)
    (hγw : ∀ r, γ r ∈ w) (hs : u (s, 0) = γ t) (hk : θ (γ t) = 1) :
    Manifold.angularForm (𝓡 3) θ (γ t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) ≠ 0 := by
  have hu' := hu.contMDiffAt
  obtain ⟨Φ, hΦ, hΦu⟩ := hu
  have hs : Φ (s, 0) = γ t := (hΦu hΦ).symm.trans hs
  have hγt : γ t ∈ Φ.target := hs ▸ Φ.map_source hΦ
  -- the curve in the collar
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → S × ℝ, β = fun t => Φ.symm (γ t) := ⟨_, rfl⟩
  have hβt : β t = (s, 0) := by
    rw [hβ, ← Φ.left_inv hΦ]
    exact congrArg Φ.symm hs.symm
  have hβs : ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β t := by
    rw [hβ]
    exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hγt)).comp t hγ.contMDiffAt
  have hβc : Tendsto β (𝓝 t) (𝓝 (s, 0)) := hβt ▸ hβs.continuousAt
  have hβu : ∀ᶠ r in 𝓝 t, u (β r) = γ r := by
    filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hγt)]
      with r hr
    rw [hβ]
    exact (hΦu (Φ.map_target hr)).trans (Φ.right_inv hr)
  -- it is a vertical line
  have hβ1 : ∀ᶠ r in 𝓝 t, (β r).1 = s := by
    have h2 : (F \ {s})ᶜ ∈ 𝓝 s := (hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [hβu, hβc.eventually hw, (continuous_fst.tendsto _).comp hβc h2] with r h3 h4 h5
    by_contra h7
    exact h5 ⟨h4.1 (h3 ▸ hγw r), h7⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → ℝ, τ = fun r => (β r).2 := ⟨_, rfl⟩
  have hτd : DifferentiableAt ℝ τ t := by
    rw [hτ]
    exact (contMDiffAt_snd.comp t hβs).contDiffAt.differentiableAt (by simp)
  have hτ0 : τ t = 0 := by rw [hτ]; exact congrArg Prod.snd hβt
  have hβτ : ∀ᶠ r in 𝓝 t, β r = (s, τ r) := by
    filter_upwards [hβ1] with r h3
    rw [hτ, ← h3]
  have hτ' : deriv τ t ≠ 0 := fun h0 => by
    refine hγ' (mfderiv_eq_zero_of_deriv_eq_zero (g := fun a => u (s, a)) ?_ hτd ?_ h0)
    · rw [hτ0]
      exact (hu'.mdifferentiableAt (by simp)).comp (0 : ℝ)
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    · filter_upwards [hβu, hβτ] with r h3 h4
      rw [comp_apply, ← h4, h3]
  refine angularForm_ne_zero_of_hasDerivAt (r := m' * deriv τ t) (mul_ne_zero hm' hτ')
    (hγ.mdifferentiable (by simp) t) (hθ.contMDiff.mdifferentiable (by simp) _) hk ?_
  have h3 : θ ∘ γ =ᶠ[𝓝 t] fun r => exp (m (τ r) * I) := by
    filter_upwards [hβu, hβτ, hβc.eventually hθu] with r h3 h4 h5
    rw [comp_apply, ← h3, h5, h4]
  have h4 : exp (m (τ t) * I) = 1 := h3.self_of_nhds.symm.trans hk
  have h5 : HasDerivAt (fun r => m (τ r)) (m' * deriv τ t) t :=
    HasDerivAt.comp t (hτ0.symm ▸ hm) hτd.hasDerivAt
  refine ((h5.ofReal_comp.mul_const I).cexp.congr_of_eventuallyEq h3).congr_deriv ?_
  rw [h4, one_mul]

/-- **A closed curve that is straight next to a fibre is transverse to it.** -/
theorem IsCircles.isTransverseCurve [IsManifold (𝓡 3) ∞ N] {n : ℕ}
    {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯} (hc : IsCircles w c) (hθ : IsCircleMap θ) {u : S × ℝ → N}
    (hu : ∀ s, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u (s, 0))
    (h1 : ∀ y, θ y = 1 → ∃ s, u (s, 0) = y) (hF : F.Finite)
    (hw : ∀ s, ∀ᶠ p in 𝓝 (s, (0 : ℝ)), u p ∈ w ↔ p.1 ∈ F)
    (hm : HasDerivAt m m' 0) (hm' : m' ≠ 0)
    (hθu : ∀ s, ∀ᶠ p in 𝓝 (s, (0 : ℝ)), θ (u p) = exp (m p.2 * I)) :
    IsTransverseCurve (𝓡 3) θ w := by
  refine ⟨n, c, hc.isEmbedding, hc.pairwise_disjoint, hc.eq_iUnion, fun k t =>
    ⟨hc.mfderiv_ne_zero k t, fun hk => ?_⟩⟩
  obtain ⟨s, hs⟩ := h1 _ hk
  exact angularForm_ne_zero_of_straight (γ := fun r => c k (Circle.exp r)) hθ (hu s) hF (hw s) hm
    hm' (hθu s) ((c k).contMDiff.comp contMDiff_circleExp) (hc.mfderiv_ne_zero k t)
    (fun r => hc.eq_iUnion ▸ mem_iUnion.2 ⟨k, Circle.exp r, rfl⟩) hs hk

end FurtherProofs.InstantonKnot
