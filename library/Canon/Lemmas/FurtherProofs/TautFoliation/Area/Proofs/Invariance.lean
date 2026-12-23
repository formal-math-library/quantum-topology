/-
Closed forms with a field in their kernel are carried along the flow.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.TunnelCut
import Canon.Lemmas.Manifold.DifferentialForm.CylinderHomotopy

/-!
# Closed forms and flows

A closed form is preserved by the flow of a field, near orbits along which the field lies in the
kernel of the form.  So if it vanishes near one point of such an orbit, it does near all of them.

## Main results

* `FurtherProofs.TautFoliation.eventually_pullback_flow_eq`: the form is preserved;
* `FurtherProofs.TautFoliation.eventually_extDeriv_eq_zero_flow`: where the differential of a
  one-form vanishes.
-/

open Set Filter Topology
open Canon Canon.MorseDynamics Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {φ : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin n)}

/-- The speed of a flow run with another clock. -/
theorem mfderiv_flow_time (hφ : IsFlowOf φ X) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (y : M) (t : ℝ) :
    mfderiv ((𝓡 n).prod 𝓘(ℝ)) (𝓡 n) (fun p : M × ℝ => φ (θ p.2) p.1) (y, t)
      ((0, 1) : EuclideanSpace ℝ (Fin n) × ℝ) =
        (deriv θ t • X (φ (θ t) y) : EuclideanSpace ℝ (Fin n)) := by
  have hΦ : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) (𝓡 n) ∞ fun p : M × ℝ => φ (θ p.2) p.1 :=
    hφ.contMDiff.comp ((hθ.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)
  have h1 := ((hΦ.mdifferentiable (by simp) (y, t)).hasMFDerivAt.comp t
    ((hasMFDerivAt_const y t).prodMk (hasMFDerivAt_id t)))
  have h2 := (hφ.isIntegralCurve y (θ t)).comp t
    (hθ.differentiable (by simp) t).hasDerivAt.hasFDerivAt.hasMFDerivAt
  refine (DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)).trans ?_
  show ((1 : ℝ) • deriv θ t) • X (φ (θ t) y) = _
  rw [one_smul]

/-- **A closed form is preserved by a flow** near orbits along which the field is in its kernel. -/
theorem eventually_pullback_flow_eq (hφ : IsFlowOf φ X) {q : ℕ}
    {σ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (q + 1)]→L[ℝ] ℝ} (hσ : IsSmoothForm (𝓡 n) σ)
    (hd : extDeriv (𝓡 n) σ = 0) {x : M} {T : ℝ}
    (h : ∀ᶠ y in 𝓝 x, ∀ s ∈ uIcc 0 T, ∀ v : Fin q → EuclideanSpace ℝ (Fin n),
      σ (φ s y) (Fin.cons (X (φ s y)) v) = 0) :
    ∀ᶠ y in 𝓝 x, pullback (𝓡 n) (𝓡 n) (φ T) σ y = σ y := by
  set θ : ℝ → ℝ := fun t => T * Real.smoothTransition t
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.mul Real.smoothTransition.contDiff
  set Φ : M × ℝ → M := fun p => φ (θ p.2) p.1
  have hΦ : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) (𝓡 n) ∞ Φ :=
    hφ.contMDiff.comp ((hθ.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)
  obtain ⟨ζ, -, hζ, hζ0⟩ := exists_cylinderPrimitive (hσ.pullback hΦ) (by
    rw [extDeriv_pullback hσ hΦ, hd, pullback_zero])
  have hslice : ∀ t, pullback (𝓡 n) ((𝓡 n).prod 𝓘(ℝ)) (fun y : M => (y, t))
      (pullback ((𝓡 n).prod 𝓘(ℝ)) (𝓡 n) Φ σ) = pullback (𝓡 n) (𝓡 n) (φ (θ t)) σ := fun t => by
    rw [← pullback_comp (hΦ.mdifferentiable (by simp))
      ((contMDiff_slice t).mdifferentiable (by simp))]
    rfl
  have h0 : ∀ᶠ y in 𝓝 x, ζ y = 0 := by
    filter_upwards [h] with y hy
    ext v
    refine hζ0 y v fun t => ?_
    have h1 : θ t ∈ uIcc 0 T := by
      have h2 := Real.smoothTransition.nonneg t
      have h3 := Real.smoothTransition.le_one t
      rcases le_total 0 T with h4 | h4
      · rw [uIcc_of_le h4]
        exact ⟨mul_nonneg h4 h2, mul_le_of_le_one_right h4 h3⟩
      · rw [uIcc_of_ge h4]
        exact ⟨by simp only [θ]; nlinarith, mul_nonpos_of_nonpos_of_nonneg h4 h2⟩
    have h2 := hy (θ t) h1 fun i => mfderiv ((𝓡 n).prod 𝓘(ℝ)) (𝓡 n) Φ (y, t)
      ((v i, 0) : EuclideanSpace ℝ (Fin n) × ℝ)
    have h3 : (fun i => mfderiv ((𝓡 n).prod 𝓘(ℝ)) (𝓡 n) Φ (y, t)
        ((Fin.cons (0, 1) fun i => (v i, 0) : Fin (q + 1) → EuclideanSpace ℝ (Fin n) × ℝ) i)) =
        Fin.cons (deriv θ t • X (φ (θ t) y)) fun i => mfderiv ((𝓡 n).prod 𝓘(ℝ)) (𝓡 n) Φ (y, t)
          ((v i, 0) : EuclideanSpace ℝ (Fin n) × ℝ) :=
      funext fun i => Fin.cases (mfderiv_flow_time hφ hθ y t) (fun _ => rfl) i
    rw [pullback_apply]
    refine (congrArg (σ (φ (θ t) y)) h3).trans
      (((σ (φ (θ t) y)).toMultilinearMap.cons_smul _ _ _).trans ?_)
    exact (congrArg (deriv θ t • ·) h2).trans (smul_zero _)
  filter_upwards [h0.eventually_nhds] with y hy
  have h1 := congrFun hζ y
  have h2 : extDeriv (𝓡 n) (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) = 0 := by
    simpa using extDeriv_smul (0 : ℝ) (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ)
  rw [extDeriv_congr_of_eventuallyEq (η' := 0) hy, h2, hslice, hslice,
    show φ (θ 0) = id from funext fun z => by simp [θ, hφ.map_zero],
    show θ 1 = T by simp [θ], pullback_id] at h1
  exact sub_eq_zero.1 h1.symm

/-- **Where the differential of a one-form vanishes** near a point, it vanishes near the later and
earlier points of its orbit, as long as the field lies in its kernel. -/
theorem eventually_extDeriv_eq_zero_flow (hφ : IsFlowOf φ X)
    {l : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ} (hl : IsSmoothForm (𝓡 n) l) {U : Set M}
    (hU : IsOpen U) (hker : ∀ y ∈ U, ∀ v : EuclideanSpace ℝ (Fin n),
      extDeriv (𝓡 n) l y ![X y, v] = 0) {x : M} {T : ℝ} (hx : ∀ s ∈ uIcc 0 T, φ s x ∈ U)
    (h0 : ∀ᶠ y in 𝓝 x, extDeriv (𝓡 n) l y = 0) : ∀ᶠ y in 𝓝 (φ T x), extDeriv (𝓡 n) l y = 0 := by
  have hc : ∀ t, ContMDiff (𝓡 n) (𝓡 n) ∞ (φ t) := fun t =>
    hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hflow : Continuous fun p : M × ℝ => φ p.2 p.1 :=
    hφ.contMDiff.continuous.comp (continuous_snd.prodMk continuous_fst)
  have h : ∀ᶠ y in 𝓝 x, ∀ s ∈ uIcc 0 T, ∀ v : Fin 1 → EuclideanSpace ℝ (Fin n),
      extDeriv (𝓡 n) l (φ s y) (Fin.cons (X (φ s y)) v) = 0 := by
    filter_upwards [isCompact_uIcc.eventually_forall_of_forall_eventually
      (P := fun y s => φ s y ∈ U) fun s hs =>
        hflow.continuousAt.eventually (hU.mem_nhds (hx s hs))] with y hy s hs v
    rw [show v = ![v 0] from funext (Fin.forall_fin_one.2 rfl)]
    exact hker _ (hy s hs) (v 0)
  have h1 : Tendsto (φ (-T)) (𝓝 (φ T x)) (𝓝 x) := by
    have h2 := (hc (-T)).continuous.tendsto (φ T x)
    rwa [← hφ.map_add, neg_add_cancel, hφ.map_zero] at h2
  filter_upwards [h1.eventually ((eventually_pullback_flow_eq hφ hl.extDeriv
    (extDeriv_extDeriv hl) h).and h0)] with y ⟨h2, h3⟩
  rw [h3] at h2
  have h4 : pullback (𝓡 n) (𝓡 n) (φ (-T))
      (pullback (𝓡 n) (𝓡 n) (φ T) (extDeriv (𝓡 n) l)) y = 0 := by
    ext v
    rw [pullback_apply, h2]
    rfl
  rwa [← pullback_comp ((hc T).mdifferentiable (by simp)) ((hc (-T)).mdifferentiable (by simp)),
    show φ T ∘ φ (-T) = id from funext fun z => by
      rw [Function.comp_apply, ← hφ.map_add, add_neg_cancel, hφ.map_zero]; rfl, pullback_id] at h4

end FurtherProofs.TautFoliation
