/-
The velocity of a path along the gradient of the perturbed functional.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.IsolationCompatible
import Canon.Lemmas.GaugeAnalysis.WebGradientPlane
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.GradientPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.GradientSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Trajectories
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.GaugeAnalysis.WebFloer.Bianchi
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses

/-!
# The velocity of a trajectory

The velocity of a path along the downward gradient is coclosed and solves the linearised equation.
A trajectory whose connections at two times correspond under an automorphism that lifts stands
still: it is periodic up to automorphisms, and its velocity decays.

## Main results

* `FurtherProofs.InstantonKnot.covAdjoint_velocity`: the velocity is coclosed.
* `FurtherProofs.InstantonKnot.hasDerivAt_velocity`: the linearised equation.
* `FurtherProofs.InstantonKnot.mem_criticalSet_of_carries`: the times are separated.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.Marking

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {g : BifoldMetric A}
  {U w : Set M} {π : Perturbation A U w} {L : SpinLift P (U \ (∅ ∪ w))} {B : ℝ → FrameOneForm A}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The velocity of a path along the gradient. -/
theorem velocity_eq_neg_vectorField (h : IsGradientPath g π L B) (t : ℝ) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) : (velocity B t).2 i x = -vectorField g π L (B t) i x :=
  funext fun μ => eq_neg_of_add_eq_zero_left (h.deriv_add t i μ x hx)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The velocity of a smooth path of connections is a one-form. -/
theorem isOneForm_velocity (hB : ∀ t, P.IsConnection (B t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i))
    (t : ℝ) : P.IsOneForm (velocity B t).2 := by
  obtain ⟨c, hc, -, -, hc0⟩ := exists_eq_add_smul hB hs t
  exact hc0 ▸ hc 0

variable (g π L) in
/-- The operators of the linearised equation are linear on one-forms. -/
theorem covAdjoint_add_smul {B₀ : FrameOneForm A} (hB : P.IsConnection B₀) {u u' : FrameOneForm A}
    (hu : P.IsOneForm u) (hu' : P.IsOneForm u') (a : ℝ) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) :
    covAdjoint g B₀ (u + a • u') i x = covAdjoint g B₀ u i x + a • covAdjoint g B₀ u' i x ∧
      ∀ μ, starTwo g (covCurl B₀ (u + a • u')) i x μ + π.gradientDeriv g L B₀ (u + a • u') i x μ =
        starTwo g (covCurl B₀ u) i x μ + π.gradientDeriv g L B₀ u i x μ +
          a • (starTwo g (covCurl B₀ u') i x μ + π.gradientDeriv g L B₀ u' i x μ) := by
  have h0 : P.IsZeroForm (0 : FrameZeroForm A) :=
    ⟨fun _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ => by simp,
      fun i j U ψ _ r _ _ => by simp⟩
  have h3 : covDeriv B₀ (0 : FrameZeroForm A) = 0 := by
    funext i x μ
    simp [covDeriv, pderiv]
  have e : ((0, u) + a • (0, u') : FramePair A) = (0, u + a • u') :=
    Prod.ext (by rw [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]) rfl
  have h1 (v : FrameOneForm A) : extendedHessian g π L B₀ (0, v) =
      (-covAdjoint g B₀ v, starTwo g (covCurl B₀ v) + π.gradientDeriv g L B₀ v) := by
    rw [extendedHessian, h3, sub_zero]
  have h2 := extendedHessian_linear g π L hB (u := (0, u)) (u' := (0, u')) ⟨h0, hu⟩ ⟨h0, hu'⟩ a hx
  rw [e, h1, h1, h1] at h2
  refine ⟨neg_injective (h2.1.trans ?_), congrFun h2.2⟩
  show -covAdjoint g B₀ u i x + a • -covAdjoint g B₀ u' i x = _
  module

/-- **The velocity is coclosed.** -/
theorem covAdjoint_velocity (hA : A.IsOriented) (h : IsGradientPath g π L B) (t : ℝ) {i : A.Index}
    {x : Coord 3} (hx : x ∈ A.domain i) : covAdjoint g (B t) (velocity B t).2 i x = 0 := by
  have hv := isOneForm_velocity h.isConnection h.contDiffOn t
  have hG := isOneForm_gradient π g L (h.isConnection t)
  have hW := isOneForm_add hv hG
  have h1 := (covAdjoint_add_smul g π L (h.isConnection t) hv hG 1 hx).1
  have h2 := (covAdjoint_add_smul g π L (h.isConnection t) hW hW (-2) hx).1
  have h3 : ∀ᶠ y in 𝓝 x, ((velocity B t).2 + π.gradient g L (B t) +
      (-2 : ℝ) • ((velocity B t).2 + π.gradient g L (B t))) i y =
        starTwo g (curvature (B t)) i y := by
    filter_upwards [(A.isOpen_domain i).mem_nhds hx] with y hy
    have e : (velocity B t).2 i y + π.gradient g L (B t) i y =
        -starTwo g (curvature (B t)) i y := by
      rw [velocity_eq_neg_vectorField h t hy, vectorField, Pi.add_apply, Pi.add_apply]
      abel
    simp only [Pi.add_apply, Pi.smul_apply, e]
    module
  rw [covAdjoint_congr g (B t) h3, covAdjoint_starTwo_curvature g ((h.isConnection t).1 i) hx] at h2
  rw [one_smul, one_smul, covAdjoint_gradient g hA π L (h.isConnection t)
    (isRegularPoint_of_mem_domain hx), add_zero] at h1
  rw [← h1]
  have h4 : (-1 : ℝ) • covAdjoint g (B t) ((velocity B t).2 + π.gradient g L (B t)) i x = 0 := by
    rw [h2]
    module
  simpa using h4

/-- **The velocity solves the linearised equation.** -/
theorem hasDerivAt_velocity (h : IsGradientPath g π L B) (t : ℝ) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) (μ : Fin 3) :
    HasDerivAt (fun s => (velocity B s).2 i x μ)
      (-(starTwo g (covCurl (B t) (velocity B t).2) i x μ +
        π.gradientDeriv g L (B t) (velocity B t).2 i x μ)) t := by
  have hs := h.contDiffOn
  have hF : ∀ a c, HasDerivAt (fun s => curvature (B s) i x a c)
      (covCurl (B t) (velocity B t).2 i x a c) t := fun a c => by
    have p1 := hasDerivAt_pderiv (hs i c) (t := t) hx a
    have p2 := hasDerivAt_pderiv (hs i a) (t := t) hx c
    have q1 : HasDerivAt (fun s => B s i x a) ((velocity B t).2 i x a) t :=
      (hasDerivAt_path (hs i a) hx).differentiableAt.hasDerivAt
    have q2 : HasDerivAt (fun s => B s i x c) ((velocity B t).2 i x c) t :=
      (hasDerivAt_path (hs i c) hx).differentiableAt.hasDerivAt
    refine ((p1.sub p2).add ((q1.mul q2).sub (q2.mul q1))).congr_deriv ?_
    simp only [covCurl]
    abel
  have hstar : HasDerivAt (fun s => starTwo g (curvature (B s)) i x μ)
      (starTwo g (covCurl (B t) (velocity B t).2) i x μ) t :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun d _ =>
      (hF (d + 1) (d + 2)).fun_const_smul (g.gram i x μ d)).fun_const_smul _
  refine (hstar.add (hasDerivAt_gradient π g L h.isConnection hs t hx μ)).neg.congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  exact congrFun (velocity_eq_neg_vectorField h s hx) μ

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Translations in time carry paths along the gradient to such paths. -/
theorem IsGradientPath.translate (h : IsGradientPath g π L B) (T : ℝ) :
    IsGradientPath g π L fun t => B (t + T) :=
  ⟨fun t => h.isConnection _, fun i μ => (h.contDiffOn i μ).comp
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      fun p hp => ⟨mem_univ _, hp.2⟩, fun t i μ x hx => by
      rw [deriv_comp_add_const (fun s => B s i x μ)]
      exact h.deriv_add _ i μ x hx⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The velocity of a carried path is the conjugate of the velocity. -/
theorem hasDerivAt_carriedForm (h : IsGradientPath g π L B) (τ : FrameZeroForm A) (t : ℝ)
    {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) (μ : Fin 3) :
    HasDerivAt (fun s => carriedForm τ (B s) i x μ)
      (τ i x * (velocity B t).2 i x μ * star (τ i x)) t := by
  have h1 : HasDerivAt (fun s => B s i x μ) ((velocity B t).2 i x μ) t :=
    (hasDerivAt_path (h.contDiffOn i μ) hx).differentiableAt.hasDerivAt
  exact (((h1.const_mul (τ i x)).sub_const (pderiv μ (τ i) x)).mul_const
    (star (τ i x))).congr_of_eventuallyEq (Eventually.of_forall fun s => if_pos hx)

/-- A path along the gradient is at a critical connection whenever an automorphism that lifts
carries its value to one. -/
theorem IsGradientPath.mem_criticalSet (h : IsGradientPath g π L B) {τ : FrameZeroForm A}
    (hτ : P.IsBundleIso P τ) (hL : L.IsCompatible L (U \ (∅ ∪ w)) τ) {γ : FrameOneForm A}
    (hγ : γ ∈ criticalForms g π L) {t : ℝ} (hc : Carries τ (B t) γ) :
    B t ∈ criticalForms g π L := by
  refine ⟨h.isConnection t, fun i x hx => ?_⟩
  have e := eq_carriedForm_of_carries hτ.2.1 hγ.1.2.1 hc
  have hr := isRotation_iff_isRot.1 (hτ.2.1 i x hx)
  refine neg_eq_zero.1 ((velocity_eq_neg_vectorField h t hx).symm.trans (funext fun μ => ?_))
  have h1 := (h.carried hτ hL).deriv_add t i μ x hx
  rw [(hasDerivAt_carriedForm h τ t hx μ).deriv, ← e, hγ.2 i x hx, Pi.zero_apply, add_zero] at h1
  have h2 := congrArg (star (τ i x) * · * τ i x) h1
  simp only [mul_assoc, hr.star_mul_self, mul_one, mul_zero, zero_mul] at h2
  rwa [← mul_assoc, hr.star_mul_self, one_mul] at h2

/-- **Times are separated.**  If an automorphism that lifts carries the connection of a trajectory
at one time to that at another, then the trajectory consists of critical connections. -/
theorem mem_criticalSet_of_carries [CompactSpace M] (hA : A.IsOriented) {α β : FrameOneForm A}
    (h : IsFlowLine g π L α β B) (hα : P.IsConnection α) (hβ : P.IsConnection β)
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso P τ) (hL : L.IsCompatible L (U \ (∅ ∪ w)) τ) {s t : ℝ}
    (hst : s ≠ t) (hc : Carries τ (B s) (B t)) (r : ℝ) : B r ∈ criticalForms g π L := by
  have hB := isGradientPath_of_isFlowLine h
  set T := t - s with hT
  have hT0 : T ≠ 0 := sub_ne_zero.2 hst.symm
  have e := (hB.carried hτ hL).eq_of_eq hA (hB.translate T) (t₀ := s) (by
    rw [hT, add_sub_cancel]
    exact (eq_carriedForm_of_carries hτ.2.1 (hB.isConnection t).2.1 hc).symm)
  refine ⟨hB.isConnection r, fun i x hx => ?_⟩
  have hper : ∀ μ, Function.Periodic (fun r => ‖(velocity B r).2 i x μ‖) T := fun μ r => by
    have h3 : (fun s => B (s + T) i x μ) = fun s => carriedForm τ (B s) i x μ :=
      funext fun s => by rw [← congrFun e s]
    have h4 : (velocity B (r + T)).2 i x μ = τ i x * (velocity B r).2 i x μ * star (τ i x) := by
      rw [← (hasDerivAt_carriedForm hB τ r hx μ).deriv, ← h3,
        deriv_comp_add_const (fun s => B s i x μ)]
      rfl
    refine (norm_eq_of_conj (hτ.2.1 i x hx) ?_).symm
    rw [h4, mul_assoc, mul_assoc, (isRotation_iff_isRot.1 (hτ.2.1 i x hx)).star_mul_self, mul_one]
  have hlim : Tendsto (fun n : ℕ => |r + n * T|) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => n * |T| - |r|) (fun n => ?_)
      (tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 hT0)))
    have h1 := abs_sub_abs_le_abs_sub (n * T) (-r)
    rwa [abs_mul, Nat.abs_cast, abs_neg, sub_neg_eq_add, add_comm (n * T)] at h1
  have hv := (velocity_mem_cylinderSections h hα hβ).2.2
  refine neg_eq_zero.1 ((velocity_eq_neg_vectorField hB r hx).symm.trans (funext fun μ => ?_))
  have h0 := (tendsto_of_isExpSmall hv (l := comap (fun t : ℝ => |t|) atTop) univ_mem tendsto_comap
    hx μ).norm.comp (tendsto_comap_iff.2 hlim)
  rw [norm_zero] at h0
  exact norm_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr fun n =>
    ((hper μ).nat_mul n r).symm) h0)

end FurtherProofs.InstantonKnot

end
