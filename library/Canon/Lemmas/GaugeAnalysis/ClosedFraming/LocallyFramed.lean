/-
Near every point of a family of switch squares a border frames the switch operators continuously.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ContinuousFraming
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FlowLineRegular
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathTerms
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SwitchPath

/-!
# Locally framed switch squares

The operators of the switch square of a path of connections are `d/dt - T + K₀(t - a) +
s(t - b) K₁(t - a)` for two paths of order zero, so their lifts depend continuously on `(a, b)` in
the supremum over the time.  Where the Hessians converge exponentially and the late one is
injective they are Fredholm on the sections of the orientations, with gaps at both ends, and near
each point one border frames them continuously, and in a family of paths with lifts continuous in
the parameter every framing stays one nearby.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.exists_switchFamily`: the family of terms.
* `FarTopology.InstantonClosed.Cylinder.exists_isFraming_switch`: framings in families of squares.
* `FarTopology.InstantonClosed.Cylinder.isLocallyFramed_hessian`: locally framed squares.
* `FarTopology.InstantonClosed.Cylinder.isLocallyFramed_of_isEndPath`: those of paths with ends.
* `FarTopology.InstantonClosed.Cylinder.isLocallyFramed_const`: those of constant lines.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- Two bounded Lipschitz paths, one of them switched, give a family that is continuous in the two
centres, uniformly in the time. -/
theorem exists_continuous_switch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} {s : ℝ → ℝ} (hF : IsBddSmooth 1 F) (hG : IsBddSmooth 1 G)
    (hs : IsBddSmooth 1 s) :
    ∃ Φ : ℝ × ℝ → ℝ →ᵇ E, Continuous Φ ∧
      ∀ p t, Φ p t = F (t - p.1) + s (t - p.2) • G (t - p.1) := by
  obtain ⟨CF, hCF⟩ := hF.exists_bound
  obtain ⟨CG, hCG⟩ := hG.exists_bound
  obtain ⟨Cs, hCs⟩ := hs.exists_bound
  have hG0 : 0 ≤ CG := (norm_nonneg _).trans (hCG 0)
  have hs0 : 0 ≤ Cs := (norm_nonneg _).trans (hCs 0)
  obtain ⟨LF, hLF0, hLF⟩ := hF.exists_norm_sub_le
  obtain ⟨LG, hLG0, hLG⟩ := hG.exists_norm_sub_le
  obtain ⟨Ls, hLs0, hLs⟩ := hs.exists_norm_sub_le
  let Φ : ℝ × ℝ → ℝ →ᵇ E := fun p => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => F (t - p.1) + s (t - p.2) • G (t - p.1))
    ((hF.continuous.comp (continuous_sub_right _)).add
      ((hs.continuous.comp (continuous_sub_right _)).smul
        (hG.continuous.comp (continuous_sub_right _))))
    (CF + Cs * CG) fun t => (norm_add_le _ _).trans (add_le_add (hCF _)
      ((norm_smul_le _ _).trans (mul_le_mul (hCs _) (hCG _) (norm_nonneg _) hs0)))
  refine ⟨Φ, (LipschitzWith.of_dist_le_mul (K := ⟨LF + (Ls * CG + Cs * LG), by positivity⟩)
    fun p q => (BoundedContinuousFunction.dist_le (mul_nonneg (NNReal.coe_nonneg _)
      dist_nonneg)).2 fun t => ?_).continuous, fun p t => rfl⟩
  have h1 : |(t - p.1) - (t - q.1)| ≤ dist p q := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm, ← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have h2 : |(t - p.2) - (t - q.2)| ≤ dist p q := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm, ← Real.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  show dist (F (t - p.1) + s (t - p.2) • G (t - p.1)) (F (t - q.1) + s (t - q.2) • G (t - q.1)) ≤
    (LF + (Ls * CG + Cs * LG)) * dist p q
  rw [dist_eq_norm, show F (t - p.1) + s (t - p.2) • G (t - p.1) -
      (F (t - q.1) + s (t - q.2) • G (t - q.1)) = (F (t - p.1) - F (t - q.1)) +
        ((s (t - p.2) - s (t - q.2)) • G (t - p.1) +
          s (t - q.2) • (G (t - p.1) - G (t - q.1))) by module]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  rw [add_mul, add_mul, mul_right_comm Ls, mul_assoc Cs]
  exact add_le_add ((hLF _ _).trans (mul_le_mul_of_nonneg_left h1 hLF0)) (add_le_add
    ((norm_smul_le _ _).trans (mul_le_mul ((hLs _ _).trans (mul_le_mul_of_nonneg_left h2 hLs0))
      (hCG _) (norm_nonneg _) (mul_nonneg hLs0 dist_nonneg)))
    ((norm_smul_le _ _).trans (mul_le_mul (hCs _)
      ((hLG _ _).trans (mul_le_mul_of_nonneg_left h1 hLG0)) (norm_nonneg _) hs0)))

/-- A bounded path which decays exponentially after some time does so from the start. -/
theorem exists_norm_le_exp_of_bounded {E : Type*} [SeminormedAddCommGroup E] {g : ℝ → E}
    {N C κ T : ℝ} (hκ : 0 ≤ κ) (hN : ∀ t, ‖g t‖ ≤ N)
    (h : ∀ t, T ≤ t → ‖g t‖ ≤ C * Real.exp (-κ * t)) :
    ∃ K, ∀ t, 0 ≤ t → ‖g t‖ ≤ K * Real.exp (-κ * t) := by
  refine ⟨max C (N * Real.exp (κ * T)), fun t _ => ?_⟩
  rcases le_or_gt T t with ht | ht
  · exact (h t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine (hN t).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.exp_pos _).le))
  rw [mul_assoc, ← Real.exp_add]
  exact le_mul_of_one_le_right ((norm_nonneg _).trans (hN t)) (Real.one_le_exp (by nlinarith))

/-- An operator of a completion is a combination of two when it is one on the space. -/
theorem eq_add_smul_of_forall_coe {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {F G H : Completion S →L[ℝ] Completion S} {f g h : S → S} {c : ℝ}
    (hF : ∀ u : S, F u = f u) (hG : ∀ u : S, G u = g u) (hH : ∀ u : S, H u = h u)
    (hfgh : ∀ u, f u = g u + c • h u) : F = G + c • H := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq F.continuous (G + c • H).continuous
  | ih u =>
    rw [add_apply, smul_apply, hF, hG, hH, hfgh, Completion.coe_add, Completion.coe_smul]

/-- A lift of a combination of two operators is the combination of their lifts. -/
theorem apply_add_smul_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι F G F' G' : E →L[ℝ] E} (hF : ∀ x, ι (F' x) = F (ι x)) (hG : ∀ x, ι (G' x) = G (ι x))
    (c : ℝ) (x : E) : ι ((F' + c • G') x) = (F + c • G) (ι x) := by
  rw [add_apply, smul_apply, map_add, map_smul, hF, hG, add_apply, smul_apply]

/-- A combination of an operator and its conjugates is bounded by the operator. -/
theorem norm_neg_add_smul_conj_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X J : E →L[ℝ] E) {c C : ℝ} (hc : |c| ≤ C) :
    ‖-X + c • (X + J ∘L X ∘L J)‖ ≤ (1 + C * (1 + ‖J‖ * ‖J‖)) * ‖X‖ := by
  rw [add_mul, one_mul, mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add (norm_neg X).le ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul hc ?_ (norm_nonneg _) ((abs_nonneg c).trans hc)
  rw [add_mul, one_mul, mul_assoc, mul_comm ‖J‖ ‖X‖]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg J))))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A translate in time of a path of order zero is one. -/
theorem IsZeroOrderPath.exists_shift {A₀ : Form M} {hA₀ : IsConnection A₀}
    {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath hA₀ K B) (c : ℝ) :
    ∃ B', IsZeroOrderPath hA₀ (fun t => K (t - c)) B' := by
  obtain ⟨Bs, h1, h2⟩ := hK.exists_lifts
  exact ⟨B.compContinuous ⟨fun t => t - c, continuous_sub_right c⟩,
    fun t u => hK.apply_coe (t - c) u, fun n t => Bs n (t - c),
    fun n hn j => (h1 n hn j).comp_sub_const c, fun n hn t x => h2 n hn (t - c) x⟩

/-- **The switched family.**  For two paths of order zero the paths `K₀(t - a) + s(t - b) K₁(t - a)`
are paths of order zero, with lifts which depend continuously on `(a, b)`. -/
theorem IsZeroOrderPath.exists_switchFamily {A₀ : Form M} {hA₀ : IsConnection A₀}
    {K₀ K₁ : ℝ → End ℝ (PairFields e)}
    {B₀ B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (h₀ : IsZeroOrderPath hA₀ K₀ B₀) (h₁ : IsZeroOrderPath hA₀ K₁ B₁) {s : ℝ → ℝ}
    (hs : ∀ j, IsBddSmooth j s) :
    ∃ B : ℝ × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ p, IsZeroOrderPath hA₀ (fun t => K₀ (t - p.1) + s (t - p.2) • K₁ (t - p.1)) (B p)) ∧
      ∀ n, 2 ≤ n →
        ∃ Bn : ℝ × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
          Continuous Bn ∧ ∀ p t x,
            ((solvableOperator_extendedHessianEnd hA₀).inclusion ^ n) (Bn p t x) =
              B p t (((solvableOperator_extendedHessianEnd hA₀).inclusion ^ n) x) := by
  have hp : ∀ p : ℝ × ℝ, ∃ B', IsZeroOrderPath hA₀
      (fun t => K₀ (t - p.1) + s (t - p.2) • K₁ (t - p.1)) B' := fun p => by
    obtain ⟨_, ha⟩ := h₀.exists_shift p.1
    obtain ⟨_, hb⟩ := h₁.exists_shift p.1
    obtain ⟨_, hc⟩ := hb.exists_smul fun j => (hs j).comp_sub_const p.2
    exact ha.exists_add hc
  choose B hB using hp
  have hval : ∀ p t, B p t = B₀ (t - p.1) + s (t - p.2) • B₁ (t - p.1) := fun p t =>
    eq_add_smul_of_forall_coe ((hB p).apply_coe t) (h₀.apply_coe _) (h₁.apply_coe _)
      fun _ => rfl
  obtain ⟨Bs₀, hs₀, hl₀⟩ := h₀.exists_lifts
  obtain ⟨Bs₁, hs₁, hl₁⟩ := h₁.exists_lifts
  refine ⟨B, hB, fun n hn => ?_⟩
  obtain ⟨Bn, hBn, hBnv⟩ := exists_continuous_switch (hs₀ n hn 1) (hs₁ n hn 1) (hs 1)
  refine ⟨Bn, hBn, fun p t x => ?_⟩
  rw [hBnv, hval]
  exact apply_add_smul_lift (hl₀ n hn _) (hl₁ n hn _) _ x

variable [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element} {α β : Form M}

omit [ConnectedSpace M] in
/-- The switched deformed operators along one path are paths of order zero with lifts continuous in
the two centres. -/
theorem exists_deformedSquare {A₀ : Form M} (hA₀ : IsConnection A₀) {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t))
    (hdiff : ∃ B, IsZeroOrderPath hA₀ (fun t => hessianEnd P π (hA t) - hessianEnd P π hA₀) B)
    {s : ℝ → ℝ} (hs : ∀ j, IsBddSmooth j s) :
    ∃ B : ℝ × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ p : ℝ × ℝ, IsZeroOrderPath hA₀
        (fun t => deformedTerm P π hA₀ (hA (t - p.1)) (s (t - p.2))) (B p)) ∧
      ∀ n, 2 ≤ n →
        ∃ Bn : ℝ × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
          Continuous Bn ∧ ∀ p t x,
            ((solvableOperator_extendedHessianEnd hA₀).inclusion ^ n) (Bn p t x) =
              B p t (((solvableOperator_extendedHessianEnd hA₀).inclusion ^ n) x) := by
  have hc : ∀ (c : ℝ) j, IsBddSmooth j fun _ : ℝ => c := fun c => isBddSmooth_const c
  obtain ⟨_, hB₀⟩ := exists_isZeroOrderPath_deformed P π hA hdiff (s := fun _ => 0) (hc 0)
  obtain ⟨_, hB₁⟩ := exists_isZeroOrderPath_deformed P π hA hdiff (s := fun _ => 1) (hc 1)
  obtain ⟨_, hn⟩ := hB₀.exists_smul (hc (-1))
  obtain ⟨_, hd⟩ := hB₁.exists_add hn
  obtain ⟨B, hB, hl⟩ := hB₀.exists_switchFamily hd hs
  refine ⟨B, fun p => ?_, hl⟩
  convert hB p using 1
  funext t
  simp only [deformedTerm]
  module

omit [T2Space M] [ConnectedSpace M] in
/-- The switched deformed operators converge exponentially to the deformed ones of the two ends. -/
theorem exists_switch_limits {A₀ : Form M} (hA₀ : IsConnection A₀) {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) (hα : IsConnection α) (hβ : IsConnection β) {s : ℝ → ℝ}
    (hs0 : ∀ t, 0 ≤ t → s t = 0) (hs1 : ∀ t, t ≤ -1 → s t = 1) (p : ℝ × ℝ)
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t (u : PairFields e), B t u = (deformedTerm P π hA₀ (hA (t - p.1)) (s (t - p.2)) u :
      Completion (PairFields e)))
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hBp : ∀ u : PairFields e, Bp u = (deformedTerm P π hA₀ hβ 0 u : Completion (PairFields e)))
    (hBm : ∀ u : PairFields e, Bm u = (deformedTerm P π hA₀ hα 1 u : Completion (PairFields e)))
    {κ C : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hp : ∀ t, 0 ≤ t → ∀ u : PairFields e,
      ‖hessianEnd P π (hA t) u - hessianEnd P π hβ u‖ ≤ C * Real.exp (-κ * t) * ‖u‖)
    (hm : ∀ t, t ≤ 0 → ∀ u : PairFields e,
      ‖hessianEnd P π (hA t) u - hessianEnd P π hα u‖ ≤ C * Real.exp (κ * t) * ‖u‖) :
    ∃ K, (∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ K * Real.exp (-κ * t)) ∧
      ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ K * Real.exp (κ * t) := by
  have hend : ∀ t {c : Form M} (hc : IsConnection c) (σ R : ℝ)
      (B' : Completion (PairFields e) →L[ℝ] Completion (PairFields e)), 0 ≤ R →
      s (t - p.2) = σ → σ ∈ Icc (0 : ℝ) 1 →
      (∀ u : PairFields e, B' u = (deformedTerm P π hA₀ hc σ u : Completion (PairFields e))) →
      (∀ u : PairFields e,
        ‖hessianEnd P π (hA (t - p.1)) u - hessianEnd P π hc u‖ ≤ R * ‖u‖) →
      ‖B t - B'‖ ≤ R := fun t c hc σ R B' hR hσ hσI hB' h => by
    refine norm_le_of_forall_coe hR fun u => ?_
    rw [sub_apply, hB, hB', hσ, ← Completion.coe_sub, Completion.norm_coe]
    exact norm_deformedTerm_sub_le P π _ _ hσI h u
  obtain ⟨Kp, hKp⟩ := exists_norm_le_exp_of_bounded (g := fun t => B t - Bp) hκ
    (fun t => (norm_sub_le _ _).trans (add_le_add (B.norm_coe_le_norm t) le_rfl))
    (C := C * Real.exp (κ * p.1)) (T := |p.1| + |p.2|) fun t ht => by
      refine hend t hβ 0 _ Bp (by positivity) (hs0 _ ?_) (left_mem_Icc.2 zero_le_one) hBp
        fun u => ?_
      · linarith [le_abs_self p.2, abs_nonneg p.1]
      refine (hp (t - p.1) (by linarith [le_abs_self p.1, abs_nonneg p.2]) u).trans_eq ?_
      rw [show -κ * (t - p.1) = κ * p.1 + -κ * t by ring, Real.exp_add]
      ring
  obtain ⟨Km, hKm⟩ := exists_norm_le_exp_of_bounded (g := fun t => B (-t) - Bm) hκ
    (fun t => (norm_sub_le _ _).trans (add_le_add (B.norm_coe_le_norm _) le_rfl))
    (C := C * Real.exp (-κ * p.1)) (T := |p.1| + |p.2| + 1) fun t ht => by
      refine hend (-t) hα 1 _ Bm (by positivity) (hs1 _ ?_) (right_mem_Icc.2 zero_le_one) hBm
        fun u => ?_
      · linarith [neg_abs_le p.2, abs_nonneg p.1]
      refine (hm (-t - p.1) (by linarith [neg_abs_le p.1, abs_nonneg p.2]) u).trans_eq ?_
      rw [show κ * (-t - p.1) = -κ * p.1 + -κ * t by ring, Real.exp_add]
      ring
  refine ⟨max Kp Km, fun t ht => (hKp t ht).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (Real.exp_pos _).le), fun t ht => ?_⟩
  have h := hKm (-t) (neg_nonneg.2 ht)
  rw [neg_neg, neg_mul_neg] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

omit [ConnectedSpace M] in
/-- The deformed operators of an end with injective Hessian without deformation and of one with
deformation have gaps, the second of a weight beside zero. -/
theorem exists_switch_gaps {A₀ : Form M} (hA₀ : IsConnection A₀) (hα : IsConnection α)
    (hβ : IsConnection β) (hinj : Function.Injective (hessianEnd P π hβ)) :
    ∃ (Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (μ γ : ℝ), 0 < μ ∧
      0 < γ ∧ IsEndGap (toCompletion : PairFields e →ₗ[ℝ] _)
        (-((toCompletion : PairFields e →ₗ[ℝ] _) ∘ₗ extendedHessianEnd hA₀)) Bp μ ∧
      IsEndGap (toCompletion : PairFields e →ₗ[ℝ] _)
        (-((toCompletion : PairFields e →ₗ[ℝ] _) ∘ₗ extendedHessianEnd hA₀))
        (Bp - (0 : ℝ) • ContinuousLinearMap.id ℝ (Completion (PairFields e))) μ ∧
      IsEndGap (toCompletion : PairFields e →ₗ[ℝ] _)
        (-((toCompletion : PairFields e →ₗ[ℝ] _) ∘ₗ extendedHessianEnd hA₀))
        (Bm - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ ∧
      (∀ u : PairFields e, Bp u = (deformedTerm P π hA₀ hβ 0 u : Completion (PairFields e))) ∧
      ∀ u : PairFields e, Bm u = (deformedTerm P π hA₀ hα 1 u : Completion (PairFields e)) := by
  obtain ⟨Bp, hBp, -, -⟩ := exists_endBasis_hessian P π hA₀ hβ hinj
  obtain ⟨μ, hμ, hgp⟩ := exists_isEndGap_hessian hA₀ hβ hinj hBp
  obtain ⟨γ, hγ, hle⟩ := exists_gap_eigenvalues
    (solvableOperator_complexPart_hessianEnd P π hα).toRegularOperator
  obtain ⟨Bm, -, -, hBm, hgap⟩ := exists_isEndGap_complexEnd P π hα hA₀
  refine ⟨Bp, Bm, μ, γ, hμ, hγ, hgp, by rwa [zero_smul, sub_zero], hgap γ γ hγ fun ν u h h0 => ?_,
    fun u => ?_, fun u => ?_⟩
  · rw [show -ν - γ = -(ν + γ) by ring, abs_neg]
    exact (hle ν u h h0).2
  · rw [hBp]
    simp [deformedTerm]
  · rw [hBm]
    congr 1
    simp only [deformedTerm, LinearMap.add_apply, LinearMap.sub_apply, one_smul]
    abel

section Family

variable {Z : Type*} [TopologicalSpace Z] {A₀ : Form M} (hA₀ : IsConnection A₀)
  {A : Z → ℝ → Form M} (hA : ∀ z t, IsConnection (A z t))
  (hdiff : ∀ z, ∃ B,
    IsZeroOrderPath hA₀ (fun t => hessianEnd P π (hA z t) - hessianEnd P π hA₀) B)
  (hlift : ∀ n, 2 ≤ n →
    ∃ Dn : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      Continuous Dn ∧ ∀ z t u, Dn z t ((solvableOperator_extendedHessianEnd hA₀).embed n u) =
        (solvableOperator_extendedHessianEnd hA₀).embed n
          ((hessianEnd P π (hA z t) - hessianEnd P π hA₀) u))

omit [ConnectedSpace M] in
include hdiff hlift in
/-- **The deformed family.**  Along a family of paths whose Hessians have lifts continuous in the
parameter, the switched deformed operators are paths of order zero with lifts continuous in the
parameter and the two centres. -/
theorem exists_deformedFamily {s : ℝ → ℝ} (hs : ∀ j, IsBddSmooth j s) :
    ∃ B : Z × ℝ × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ q, IsZeroOrderPath hA₀
        (fun t => deformedTerm P π hA₀ (hA q.1 (t - q.2.1)) (s (t - q.2.2))) (B q)) ∧
      ∀ n, 2 ≤ n →
        ∃ Bn : Z × ℝ × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
          Continuous Bn ∧ ∀ q t x,
            ((solvableOperator_extendedHessianEnd hA₀).inclusion ^ n) (Bn q t x) =
              B q t (((solvableOperator_extendedHessianEnd hA₀).inclusion ^ n) x) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hA₀
  have hz := fun z => exists_deformedSquare hA₀ (hA z) (hdiff z) hs
  choose B hB hl using hz
  refine ⟨fun q => B q.1 q.2, fun q => hB q.1 q.2, fun n hn => ?_⟩
  choose Bn hBn hBl using fun z => hl z n hn
  obtain ⟨Dn, hDn, hDe⟩ := hlift n hn
  refine ⟨fun q => Bn q.1 q.2, ?_, fun q => hBl q.1 q.2⟩
  set J := SolvableOperator.scaleMap
    ((isJetBounded_pairIEnd (e := e)).isScaleBounded hA₀ hn) with hJ
  obtain ⟨Cs, hCs⟩ := (hs 0).exists_bound
  have hemb : ∀ z p t u, Bn z p t (hT.embed n u) =
      hT.embed n (deformedTerm P π hA₀ (hA z (t - p.1)) (s (t - p.2)) u) := fun z p t u =>
    hT.injective_inclusion_pow n (by
      rw [hBl, inclusion_pow_embed_self, inclusion_pow_embed_self, (hB z p).apply_coe])
  have heq : ∀ z z' p t, Bn z p t - Bn z' p t = -(Dn z (t - p.1) - Dn z' (t - p.1)) +
      (s (t - p.2) / 2) • ((Dn z (t - p.1) - Dn z' (t - p.1)) +
        J ∘L (Dn z (t - p.1) - Dn z' (t - p.1)) ∘L J) := fun z z' p t =>
    SolvableOperator.ext_embed (hT := hT) (m := n) fun u => by
      simp only [sub_apply, add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        hJ, SolvableOperator.scaleMap_embed, hemb, hDe, ← map_sub, ← map_neg, ← map_add,
        ← map_smul]
      refine congrArg _ ?_
      simp only [deformedTerm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        complexPart_apply, map_sub]
      module
  have hbd : ∀ z z' p, dist (Bn z p) (Bn z' p) ≤
      (1 + |Cs| / 2 * (1 + ‖J‖ * ‖J‖)) * dist (Dn z) (Dn z') := fun z z' p => by
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
    rw [dist_eq_norm, heq z z' p t]
    refine (norm_neg_add_smul_conj_le _ _ ?_).trans (mul_le_mul_of_nonneg_left
      ((dist_eq_norm _ _).symm.trans_le (BoundedContinuousFunction.dist_coe_le_dist _))
      (by positivity))
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right ((hCs _).trans (le_abs_self _)) zero_le_two
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun q => (dist_triangle _ (Bn q₀.1 q.2) _).trans (add_le_add (hbd _ _ _) le_rfl)) ?_
  have h : Continuous fun q : Z × ℝ × ℝ =>
      (1 + |Cs| / 2 * (1 + ‖J‖ * ‖J‖)) * dist (Dn q.1) (Dn q₀.1) +
        dist (Bn q₀.1 q.2) (Bn q₀.1 q₀.2) := by fun_prop
  simpa using h.tendsto q₀

include hdiff hlift in
/-- **Framings of switch squares in families.**  Along a family of paths whose Hessians converge
exponentially, the late ones to an injective one, and have lifts continuous in the parameter, each
switch operator has a framing and each of its framings frames continuously nearby. -/
theorem exists_isFraming_switch (hα : IsConnection α) (hβ : IsConnection β)
    (hconv : ∀ z, ∃ κ > 0, ∃ C, 0 ≤ C ∧
      (∀ t, 0 ≤ t → ∀ u : PairFields e,
        ‖hessianEnd P π (hA z t) u - hessianEnd P π hβ u‖ ≤ C * Real.exp (-κ * t) * ‖u‖) ∧
      ∀ t, t ≤ 0 → ∀ u : PairFields e,
        ‖hessianEnd P π (hA z t) u - hessianEnd P π hα u‖ ≤ C * Real.exp (κ * t) * ‖u‖)
    (hinj : Function.Injective (hessianEnd P π hβ)) (q₀ : Z × ℝ × ℝ) :
    (∃ g : Border (PairPath M) (PairPath M),
      g.IsFraming (switchOperator (fun t => hessian P π (A q₀.1 t)) q₀.2) (orientationSubmodule e)
        (orientationSubmodule e) (evalForms M)) ∧
    ∀ g : Border (PairPath M) (PairPath M),
      g.IsFraming (switchOperator (fun t => hessian P π (A q₀.1 t)) q₀.2) (orientationSubmodule e)
        (orientationSubmodule e) (evalForms M) →
      ∃ V ∈ 𝓝 q₀, IsContinuousFraming
        (fun q : Z × ℝ × ℝ => switchOperator (fun t => hessian P π (A q.1 t)) q.2)
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g := by
  let s : ℝ → ℝ := fun t => Real.smoothTransition (-t)
  have hs0 : ∀ t, 0 ≤ t → s t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)
  have hs1 : ∀ t, t ≤ -1 → s t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (le_neg.1 ht)
  have hs : ∀ j, IsBddSmooth j s := isBddSmooth_of_eventually_const (p := 1) (q := 0)
    (Real.smoothTransition.contDiff.comp contDiff_neg) (fun t ht => hs1 t ht.le)
    fun t ht => hs0 t (zero_le_one.trans ht.le)
  obtain ⟨B, hB, hBl⟩ := exists_deformedFamily hA₀ hA hdiff hlift hs
  obtain ⟨Bp, Bm, μ, γ, hμ, hγ, hgp, hgp', hgm, hBp, hBm⟩ :=
    exists_switch_gaps hA₀ hα hβ hinj
  have hlim : ∀ q, ∃ κ > 0, ∃ K, (∀ t, 0 ≤ t → ‖B q t - Bp‖ ≤ K * Real.exp (-κ * t)) ∧
      ∀ t, t ≤ 0 → ‖B q t - Bm‖ ≤ K * Real.exp (κ * t) := fun q => by
    obtain ⟨κ, hκ, C, hC, hp, hm⟩ := hconv q.1
    obtain ⟨K, hK⟩ := exists_switch_limits hA₀ (hA q.1) hα hβ hs0 hs1 q.2 (hB q).apply_coe
      hBp hBm hκ.le hC hp hm
    exact ⟨κ, hκ, K, hK⟩
  have hU : ∀ u, u ∈ orientationSubmodule e ↔ ∃ i : Ioi (0 : ℝ), ∀ j : Ioi (0 : ℝ),
      IsBddPairPath e fun t => Real.exp (weightExponent j.1 i.1 t) • u t := fun u => by
    rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff]
    exact ⟨fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, fun j => h _ j.2⟩,
      fun ⟨i, h⟩ => ⟨_, i.2, fun η hη => h ⟨η, hη⟩⟩⟩
  have hne : ∀ i : Ioi (0 : ℝ), ∃ j : Ioi (0 : ℝ), j.1 ≤ γ ∧ 0 ≤ i.1 :=
    fun i => ⟨⟨γ, hγ⟩, le_rfl, i.2.le⟩
  have hD : ∀ (q : Z × ℝ × ℝ) (u : smoothPaths M) t,
      switchOperator (fun t => hessian P π (A q.1 t)) q.2 u t = timeDeriv (u : PairPath M) t +
        toPair (deformedTerm P π hA₀ (hA q.1 (t - q.2.1)) (s (t - q.2.2)) (smoothField e u t) -
          extendedHessianEnd hA₀ (smoothField e u t)) := fun q u t =>
    pathOperator_eq_deformedTerm P π hA₀ (fun r => hA q.1 (r - q.2.1)) (fun r => s (r - q.2.2)) u t
  have hlin : ∀ q : Z × ℝ × ℝ, IsLinearMap ℝ fun u : orientationSubmodule e =>
      switchOperator (fun t => hessian P π (A q.1 t)) q.2 u := fun q =>
    isLinearMap_pathOperator (fun t => hA q.1 (t - q.2.1)) _ orientationSubmodule_le_smoothPaths
  have hdecay : ∀ (q : Z × ℝ × ℝ) (i : Ioi (0 : ℝ)) f x,
      (∀ j : Ioi (0 : ℝ), f ∈ weightedBounded (weightExponent j.1 i.1)) →
      x ∈ weightedBounded (weightExponent γ 0) →
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) (B q) f x →
      ∃ i' : Ioi (0 : ℝ), ∀ j : Ioi (0 : ℝ), x ∈ weightedBounded (weightExponent j.1 i'.1) ∧
        ∃ k : Ioi (0 : ℝ), k.1 ≤ j.1 ∧ i'.1 ≤ i.1 := fun q i f x hf hx hw => by
    obtain ⟨κ, hκ, K, hKp, hKm⟩ := hlim q
    obtain ⟨r, hr, hxr⟩ := exists_orientation_decay hκ (B q).continuous hw hKp hKm hgp' hgm
      ⟨hμ.le, by linarith⟩ (d := γ) ⟨hγ, by linarith⟩ (by simpa using hμ) hx i.2
      fun η hη => hf ⟨η, hη⟩
    exact ⟨⟨min r i.1, lt_min hr i.2⟩, fun j => ⟨weightedBounded_weightExponent_mono le_rfl
      (min_le_left _ _) (hxr _ j.2), j, le_rfl, min_le_right _ _⟩⟩
  obtain ⟨κ, hκ, K, hKp, hKm⟩ := hlim q₀
  have hexp : Tendsto (fun t : ℝ => K * Real.exp (-κ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hκ))).const_mul K
  have hexp' : Tendsto (fun t : ℝ => K * Real.exp (κ * t)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul K
  obtain ⟨hker, hcok⟩ := fredholm_orientation hgp hgm (B q₀).continuous
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun t =>
      norm_nonneg _) ((eventually_ge_atTop 0).mono hKp) hexp))
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun t =>
      norm_nonneg _) ((eventually_le_atBot 0).mono hKm) hexp'))
  refine ⟨(hB q₀).exists_isFraming hA₀ (hD q₀) hU (hlin q₀) hne hker hcok (hdecay q₀)
    (fun q hq => isLinearMap_evalForms _ hq) fun u _ hq => eq_zero_of_evalForms hq,
    fun g hg => IsZeroOrderPath.exists_mem_nhds_isContinuousFraming hA₀ hD hU hne hB hBl hdecay
      hcok hg⟩

end Family

variable {A : ℝ → Form M}

/-- **Locally framed switch squares.**  Along a path of connections whose Hessians converge
exponentially, to an injective one late, near every point one border frames the switch operators
continuously. -/
theorem isLocallyFramed_hessian {A₀ : Form M} (hA₀ : IsConnection A₀)
    (hA : ∀ t, IsConnection (A t)) (hα : IsConnection α) (hβ : IsConnection β)
    (hdiff : ∃ B, IsZeroOrderPath hA₀ (fun t => hessianEnd P π (hA t) - hessianEnd P π hA₀) B)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hp : ∀ t, 0 ≤ t → ∀ u : PairFields e,
      ‖hessianEnd P π (hA t) u - hessianEnd P π hβ u‖ ≤ C * Real.exp (-κ * t) * ‖u‖)
    (hm : ∀ t, t ≤ 0 → ∀ u : PairFields e,
      ‖hessianEnd P π (hA t) u - hessianEnd P π hα u‖ ≤ C * Real.exp (κ * t) * ‖u‖)
    (hinj : Function.Injective (hessianEnd P π hβ)) :
    IsLocallyFramed e fun t => hessian P π (A t) := fun p => by
  obtain ⟨D, hD⟩ := hdiff
  obtain ⟨Ds, hDs, hDl⟩ := hD.exists_lifts
  have hl : ∀ n, 2 ≤ n →
      ∃ Dn : Unit → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        Continuous Dn ∧ ∀ z t (u : PairFields e),
          Dn z t ((solvableOperator_extendedHessianEnd hA₀).embed n u) =
            (solvableOperator_extendedHessianEnd hA₀).embed n
              ((hessianEnd P π (hA t) - hessianEnd P π hA₀) u) := fun n hn => by
    obtain ⟨Cn, hCn⟩ := (hDs n hn 0).exists_bound
    refine ⟨fun _ => BoundedContinuousFunction.ofNormedAddCommGroup (Ds n) (hDs n hn 0).continuous
      Cn hCn, continuous_const, fun _ t u =>
        (solvableOperator_extendedHessianEnd hA₀).injective_inclusion_pow n ?_⟩
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, hDl n hn, inclusion_pow_embed_self,
      inclusion_pow_embed_self, hD.apply_coe]
  obtain ⟨⟨g, hg⟩, h⟩ := exists_isFraming_switch hA₀ (A := fun (_ : Unit) t => A t)
    (fun _ => hA) (fun _ => ⟨D, hD⟩) hl hα hβ
    (fun _ => ⟨κ, hκ, C, hC, hp, hm⟩) hinj ((), p)
  obtain ⟨V, hV, hgV⟩ := h g hg
  have hc : Continuous fun q : ℝ × ℝ => ((), q) := by fun_prop
  exact ⟨isLinearMap_pathOperator (fun t => hA (t - p.1)) _ orientationSubmodule_le_smoothPaths,
    g, _, hc.continuousAt.preimage_mem_nhds hV,
    hgV.comp (γ := fun q : ℝ × ℝ => ((), q)) hc.continuousOn fun _ hq => hq⟩

/-- **Paths with ends.**  The switch square of a path with the ends of a trajectory, the late one
of injective Hessian, is locally framed. -/
theorem isLocallyFramed_of_isEndPath (h : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hinj : Function.Injective (hessianEnd P π hβ)) :
    IsLocallyFramed e fun t => hessian P π (A t) := by
  obtain ⟨hdiff, κ, hκ, C, hC, hp, hm⟩ :=
    exists_hessianEnd_sub_le_of_ends hα h.1 h.2.1 h.2.2.1 h.2.2.2 hα hβ
  exact isLocallyFramed_hessian hα h.1 hα hβ hdiff hκ hC hp hm hinj

/-- **Constant lines.**  The switch square of a connection with an injective Hessian is locally
framed. -/
theorem isLocallyFramed_const (hα : IsConnection α)
    (hinj : Function.Injective (hessianEnd P π hα)) :
    IsLocallyFramed e fun _ => hessian P π α :=
  isLocallyFramed_hessian hα (fun _ => hα) hα hα
    ((isJetBounded_hessianEnd_sub hα P π hα).exists_isZeroOrderPath hα)
    one_pos (C := 0) le_rfl (fun t _ u => by simp) (fun t _ u => by simp) hinj

end FarTopology.InstantonClosed.Cylinder

end
