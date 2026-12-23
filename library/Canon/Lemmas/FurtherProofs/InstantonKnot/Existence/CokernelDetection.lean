/-
Cylinder functions detect the solutions of the adjoint equation along a trajectory.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.CompactClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.LiftPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.TimeSeparation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.VelocityEquation

/-!
# Cylinder functions detect the cokernel along a trajectory

A decaying solution of the adjoint of the linearised equation along a trajectory on which the
derivatives of all cylinder functions have integral zero is at each time the sum of a multiple of
the velocity and an infinitesimal gauge transformation.  As it is coclosed, it is a multiple of the
velocity, and then it vanishes.  Cylinder functions suffice that vanish near a set of connections
which is compact up to isomorphisms of the marked bundle, if the trajectory does not meet their
classes.

## Main results

* `FurtherProofs.InstantonKnot.eq_zero_of_eq_smul_velocity`: solutions of the adjoint equation
  that are multiples of the velocity vanish.
* `FurtherProofs.InstantonKnot.exists_integral_deriv_eval_ne_zero_of_frame`: the detection.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter MeasureTheory TopologicalSpace InstantonWeb GaugeAnalysis
open InstantonFloer.Closed (OrientedFrame gaugeGroup gaugeTransform)
open InstantonFloer.Admissible (IsTransverseCurve)
open FarTopology.InstantonClosed (curveTransport loopVariation IsFlatPath)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

section Multiple

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {g : BifoldMetric A}
  {U w : Set M} {π : Perturbation A U w} {L : SpinLift P (U \ (∅ ∪ w))} {B : ℝ → FrameOneForm A}

/-- **A decaying solution of the adjoint equation that is a multiple of the velocity at each time
vanishes**: its product with the velocity is constant. -/
theorem eq_zero_of_eq_smul_velocity {α β : FrameOneForm A} (h : IsFlowLine g π L α β B)
    {v : ℝ → FrameOneForm A} (hv : (fun t => ((0 : FrameZeroForm A), v t)) ∈ cylinderSections P)
    (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (heq : ∀ t i μ, ∀ x ∈ A.domain i, deriv (fun s => v s i x μ) t =
      starTwo g (covCurl (B t) (v t)) i x μ + π.gradientDeriv g L (B t) (v t) i x μ)
    (hr : ∀ t, ∃ r : ℝ, v t = r • (velocity B t).2) : v = 0 := by
  have hB := isGradientPath_of_isFlowLine h
  choose r hr using hr
  funext t i x
  by_cases hx : x ∈ A.domain i
  swap
  · exact (hv.1 t).2.2.1 i x hx
  funext μ
  refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).2 fun ℓ => ?_
  have hy := fun t => isOneForm_velocity hB.isConnection hB.contDiffOn t
  have hlin : ∀ s, deriv (fun s => v s i x μ) s =
      -(r s • deriv (fun s => (velocity B s).2 i x μ) s) := fun s => by
    have e : v s = (velocity B s).2 + (r s - 1) • (velocity B s).2 := by
      rw [hr s, sub_smul, one_smul, add_sub_cancel]
    rw [heq s i μ x hx, (hasDerivAt_velocity hB s hx μ).deriv, e,
      (covAdjoint_add_smul g π L (hB.isConnection s) (hy s) (hy s) _ hx).2]
    module
  have hp : ∀ s, HasDerivAt (fun s => ℓ (v s i x μ) * ℓ ((velocity B s).2 i x μ)) 0 s := fun s => by
    have h1 := ℓ.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_path ((hv.2.1 i).2 μ) hx (t := s)).differentiableAt.hasDerivAt
    have h2 := ℓ.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_velocity hB s hx μ).differentiableAt.hasDerivAt
    refine (h1.mul h2).congr_deriv ?_
    simp only [Function.comp_apply, hlin s, congrFun (congrFun (congrFun (hr s) i) x) μ,
      Pi.smul_apply, map_neg, map_smul, smul_eq_mul]
    ring
  have hlim : Tendsto (fun s => ℓ (v s i x μ) * ℓ ((velocity B s).2 i x μ)) atTop (𝓝 0) := by
    have h1 := (ℓ.continuous.tendsto 0).comp
      (tendsto_of_isExpSmall hv.2.2 univ_mem tendsto_abs_atTop_atTop hx μ)
    have h2 := (ℓ.continuous.tendsto 0).comp (tendsto_of_isExpSmall
      (velocity_mem_cylinderSections h hα hβ).2.2 univ_mem tendsto_abs_atTop_atTop hx μ)
    simpa using h1.mul h2
  have hconst := is_const_of_deriv_eq_zero (fun s => (hp s).differentiableAt) fun s => (hp s).deriv
  have h0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun s => hconst t s) hlim
  have e := congrArg ℓ (congrFun (congrFun (congrFun (hr t) i) x) μ)
  rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, map_smul, smul_eq_mul] at e
  refine pow_eq_zero_iff two_ne_zero |>.1 ?_
  calc ℓ (v t i x μ) ^ 2 = r t * (ℓ (v t i x μ) * ℓ ((velocity B t).2 i x μ)) := by
        rw [sq]
        nth_rw 2 [e]
        ring
    _ = 0 := by rw [h0, mul_zero]

end Multiple

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {θ : M → ℂ} {w : Set M}
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {A : BifoldAtlas 3 (𝓡 3) M ∅}
  {P : BifoldBundle A} (hw : IsClosed w) {L : SpinLift P (offCurve hw)} (σ : LiftFrame L)
  (g : BifoldMetric A) {B v : ℝ → FrameOneForm A}

/-- If the derivatives of all cylinder functions that vanish near given connections have integral
zero along a path, then so have those of the functions of transports that do. -/
theorem integral_loopVariation_eq_zero (hB : ∀ t, P.IsConnection (B t))
    (hBs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i))
    (hv : (fun t => ((0 : FrameZeroForm A), v t)) ∈ cylinderSections P)
    {Γ : Set (FrameOneForm A)} (hΓ : IsCompactUpToIso g L Γ) (hΓ' : ∀ γ ∈ Γ, P.IsConnection γ)
    (h0 : ∀ D : CylinderDatum A univ w, (∀ k, D.marked k = true) → VanishesNear g L Γ D →
      ∫ t, deriv (fun s : ℝ => D.eval L (B t + s • v t)) 0 = 0) {l : ℕ} {x₀ : offCurve hw}
    {c : Fin l → ℝ → offCurve hw} (hc : ∀ j, IsFlatPath x₀ x₀ (c j)) {h : (Fin l → ℍ[ℝ]) → ℝ}
    (hh : ContDiff ℝ ∞ h)
    (hinv : ∀ (q : ℍ[ℝ]) (v : Fin l → ℍ[ℝ]), ‖q‖ = 1 → h (fun j => q * v j * star q) = h v)
    (hnear : ∀ γ ∈ Γ, ∀ᶠ q in 𝓝 fun j => curveTransport (openFrame e _) (σ.form e γ) (c j) 1,
      h q = 0) :
    ∫ t, loopVariation (openFrame e _) h c (σ.form e (B t)) (σ.read e (v t)) = 0 := by
  obtain ⟨D, hDm, hD, ⟨K, hK⟩, hvan⟩ := exists_seq_cylinderDatum e σ hc hh hinv
  obtain ⟨K', hK', hread⟩ := exists_norm_read_le_of_gram e σ g
  obtain ⟨R, δ, hR, hδ, hdec⟩ := exists_norm_read_exp_le e σ (fun t => (hv.1 t).2) hv.2.2
  have hev : ∀ᶠ n in atTop, VanishesNear g L Γ (D n) := by
    obtain ⟨ε, hε, h⟩ := hΓ.exists_eval_eq_zero (D := D) fun γ hγ => by
      obtain ⟨ε, hε, hz⟩ := hvan γ (hΓ' γ hγ) (hnear γ hγ)
      refine ⟨ε / K', div_pos hε hK', hz.mono fun n hn B' hB' hg => hn B' hB' fun a u => ?_⟩
      exact (hread (B' - γ) (isOneForm_sub hB' (hΓ' γ hγ)) (ε / K') (by positivity) hg a
        u).trans_eq (mul_div_cancel₀ _ hK'.ne')
    exact h.mono fun n hn γ hγ => ⟨ε, hε, hn γ hγ⟩
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (fun t => K * (R * Real.exp (-δ * |t|)))
    (fun n => (continuous_deriv_eval (D n) L hB (fun t => (hv.1 t).2) hBs
      fun i => (hv.2.1 i).2).aestronglyMeasurable)
    (((integrable_exp_neg_mul_abs hδ).const_mul R).const_mul K)
    (fun n => ae_of_all _ fun t => hK n (B t) (v t) _ (hB t) (hv.1 t).2 (hdec t (mem_univ t)))
    (ae_of_all _ fun t => hD (B t) (v t) (hB t) (hv.1 t).2))
    (tendsto_const_nhds.congr' (hev.mono fun n hn => (h0 (D n) (hDm n) hn).symm))

include e σ in
/-- **A solution of the adjoint equation along a trajectory is seen by a cylinder function that
vanishes near a compact set of connections** in other classes, for a lift with a frame.  All loops
take their holonomy in the lift. -/
theorem exists_integral_deriv_eval_ne_zero_of_frame [ConnectedSpace M] (hA : A.IsOriented)
    (hwθ : IsTransverseCurve (𝓡 3) θ w) {π : Perturbation A univ w} {α β : FrameOneForm A}
    (h : IsFlowLine g π L α β B) (hα : α ∈ criticalForms g π L) (hβ : β ∈ criticalForms g π L)
    (hne : ∀ t, B t ∉ criticalForms g π L) (hirr : ∀ t, HasNoParallel P (B t))
    (hv : (fun t => ((0 : FrameZeroForm A), v t)) ∈ cylinderSections P)
    (hslice : ∀ t i, ∀ x ∈ A.domain i, covAdjoint g (B t) (v t) i x = 0)
    (heq : ∀ t i μ, ∀ x ∈ A.domain i, deriv (fun s => v s i x μ) t =
      starTwo g (covCurl (B t) (v t)) i x μ + π.gradientDeriv g L (B t) (v t) i x μ)
    (hv0 : v ≠ 0) {Γ : Set (FrameOneForm A)} (hΓ : IsCompactUpToIso g L Γ)
    (hΓ' : ∀ γ ∈ Γ, P.IsConnection γ) (hneΓ : ∀ t, ∀ γ ∈ Γ, ∀ τ, P.IsBundleIso P τ →
      L.IsCompatible L (univ \ (∅ ∪ w)) τ → ¬ Carries τ (B t) γ) :
    ∃ D : CylinderDatum A univ w, (∀ k, D.marked k = true) ∧
      ∫ t, deriv (fun s : ℝ => D.eval L (B t + s • v t)) 0 ≠ 0 ∧ VanishesNear g L Γ D := by
  by_contra hcon
  have h0 : ∀ D : CylinderDatum A univ w, (∀ k, D.marked k = true) → VanishesNear g L Γ D →
      ∫ t, deriv (fun s : ℝ => D.eval L (B t + s • v t)) 0 = 0 := fun D hm hD =>
    by_contra fun hne => hcon ⟨D, hm, hne, hD⟩
  have := preconnectedSpace_offCurve hw hwθ
  have hB := isGradientPath_of_isFlowLine h
  have hBc := hB.isConnection
  have hy := fun t => isOneForm_velocity hBc hB.contDiffOn t
  obtain ⟨R, δ, hR, hδ, hdec⟩ := exists_norm_read_exp_le e σ (fun t => (hv.1 t).2) hv.2.2
  obtain ⟨R', δ', hR', hδ', hdec'⟩ := exists_norm_read_exp_le e σ hy
    (velocity_mem_cylinderSections h hα.1 hβ.1).2.2
  have hvel := formVelocity_form e σ hB.contDiffOn
  -- gauge transformations off the curve do not carry the path to critical connections
  have hcrit : ∀ t, ∀ γ ∈ criticalForms g π L, ∀ q ∈ gaugeGroup (offCurve hw),
      gaugeTransform (openFrame e _) q (σ.form e (B t)) ≠ σ.form e γ := fun t γ hγ q hq heq => by
    obtain ⟨τ, hτ, hc, hL⟩ := exists_isBundleIso_of_gaugeTransform e hw σ hwθ (hBc t) hγ.1 hq heq
    exact hne t (hB.mem_criticalSet hτ hL hγ hc)
  -- coclosed forms are determined off the curve up to infinitesimal gauge transformations
  have hcov : ∀ t b, P.IsOneForm b → (∀ i, ∀ x ∈ A.domain i, covAdjoint g (B t) b i x = 0) →
      ∀ ξ : offCurve hw → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ → (∀ u, (ξ u).re = 0) →
        InstantonFloer.Closed.covDeriv (openFrame e _) (σ.form e (B t)) ξ = σ.read e b → b = 0 :=
    fun t b hb hb0 ξ hξ hre heq => by
      obtain ⟨γ, hγ, hγb, -⟩ := exists_isZeroForm_of_covDeriv e hw σ hwθ (hBc t) hb hξ hre heq
      exact eq_zero_of_covAdjoint_covDeriv g hA (hBc t) hγ hb
        (fun i x hx => funext fun μ => (hγb i x hx μ).symm) hb0
  obtain ⟨m, hm⟩ := (Official.dense_compl (isClosed_and_isLocallyStraight hwθ).2).nonempty
  refine hv0 (eq_zero_of_eq_smul_velocity h hv hα.1 hβ.1 heq fun t₀ => ?_)
  obtain ⟨n, c₁, hc₁, η, hη, hsep⟩ := hΓ.exists_loops e hw σ hwθ hΓ' (hBc t₀) (hirr t₀) (hneΓ t₀)
    ⟨m, (mem_offCurve hw).2 hm⟩
  obtain ⟨r, ξ, hξ, hre, hξv⟩ := covDeriv_of_integral_loopVariation_near (openFrame e (offCurve hw))
    (A := fun t => σ.form e (B t)) (w := fun t => σ.read e (v t)) (C := max R R') (δ := δ)
    (α := σ.form e α) (β := σ.form e β) (t₀ := t₀) (S := σ.form e '' Γ)
    (isSmoothPath_form e σ hBc hB.contDiffOn) (fun t => isConnection_form e σ (hBc t))
    (isSmoothPath_read e σ (fun t => (hv.1 t).2) fun i => (hv.2.1 i).2)
    (fun t => isConnection_read e σ (hv.1 t).2) hδ
    (fun t a u => (hdec t (mem_univ t) a u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    (fun t a u => by
      rw [hvel t]
      refine (hdec' t (mem_univ t) a u).trans (le_trans (mul_le_of_le_one_right hR' ?_)
        (le_max_right _ _))
      exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))
    (isConnection_form e σ hα.1) (isConnection_form e σ hβ.1)
    (tendstoUniformly_form e σ hBc hα.1 h.2.2.2.1 (Iic_mem_atBot 0) tendsto_abs_atBot_atTop)
    (tendstoUniformly_form e σ hBc hβ.1 h.2.2.2.2 (Ici_mem_atTop 0) tendsto_abs_atTop_atTop)
    (isIrreducible_form e hw σ hwθ (hBc t₀) (hirr t₀))
    (fun ξ hξ hre heq => by
      rw [hvel t₀] at heq
      have hy0 := hcov t₀ _ (hy t₀) (fun i x hx => covAdjoint_velocity hA hB t₀ hx) ξ hξ hre heq
      refine hne t₀ ⟨hBc t₀, fun i x hx => neg_eq_zero.1 ?_⟩
      rw [← velocity_eq_neg_vectorField hB t₀ hx, hy0]
      rfl)
    (fun t ht q hq heq => by
      obtain ⟨τ, hτ, hc, hL⟩ :=
        exists_isBundleIso_of_gaugeTransform e hw σ hwθ (hBc t₀) (hBc t) hq heq
      exact hne t₀ (mem_criticalSet_of_carries hA h hα.1 hβ.1 hτ hL ht.symm hc t₀))
    (hcrit t₀ α hα) (hcrit t₀ β hβ)
    (forall_mem_image.2 fun γ hγ => isConnection_form e σ (hΓ' γ hγ)) hc₁ hη
    (forall_mem_image.2 hsep)
    (fun l x₀ c f hc hf hinv hnear => integral_loopVariation_eq_zero e hw σ g hBc hB.contDiffOn hv
      hΓ hΓ' h0 hc hf (fun q v hq => hinv q v hq) fun γ hγ => hnear _ (mem_image_of_mem _ hγ))
  refine ⟨r, ?_⟩
  have hz := hcov t₀ (v t₀ + (-r) • (velocity B t₀).2)
    (isOneForm_add (hv.1 t₀).2 (isOneForm_smul (-r) (hy t₀))) (fun i x hx => by
      rw [(covAdjoint_add_smul g π L (hBc t₀) (hv.1 t₀).2 (hy t₀) (-r) hx).1,
        hslice t₀ i x hx, covAdjoint_velocity hA hB t₀ hx, smul_zero, add_zero]) ξ hξ hre (by
      rw [σ.read_add_smul, ← hvel t₀, hξv]
      module)
  rw [← sub_eq_zero, ← hz]
  module

end FurtherProofs.InstantonKnot

end
