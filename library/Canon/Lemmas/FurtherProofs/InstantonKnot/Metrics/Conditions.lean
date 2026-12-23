/-
Exhaustions, the inequality of Sobolev and bounds of the curvature for another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyEquiv
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Exhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Piece

/-!
# Conditions on a manifold for another metric

Let a Riemannian metric be changed on a compact set.  Exhaustions stay exhaustions, the inequality
of Sobolev still holds, and bundles with bounded curvature have bounded curvature for the new
metric, with one constant for the metrics of a smooth family near one of them.

## Main results

* `FurtherProofs.PropertyP.IsExhaustion.stretch`,
  `FurtherProofs.InstantonKnot.IsSecondExhaustion.stretch`: exhaustions.
* `FurtherProofs.PropertyP.IsSobolevPiece.exists_stretch`: the inequality of Sobolev.
* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.exists_isCurvatureBound`: the
  curvature for another metric.
* `FurtherProofs.InstantonKnot.MetricBundle.IsFamilyEquiv.exists_isCurvatureBound`: the curvature
  for the metrics of a family.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

open InstantonKnot MetricBundle

section Exhaustion

variable [T2Space M] {T : MetricFrame I M n} {τ : M → ℝ} {G : T.Stretch} {K : Set M}

omit [FiniteDimensional ℝ E] in
/-- The derivative of a function for another metric. -/
private theorem gradient_stretch_eq (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) {x : M} (hx : x ∉ K) :
    (trivial (T.stretch G) ℝ).gradient τ x = (trivial T ℝ).gradient τ x :=
  (((trivial T ℝ).isIdentification_stretch hK.isClosed.isOpen_compl
    h).toIsIdentification.trivial.gradient_comp hx ((isSmooth_trivial.2 hτ).isDiffAt x)).symm

/-- **An exhaustion for another metric** which differs on a compact set only. -/
theorem PropertyP.IsExhaustion.stretch (hτ : IsExhaustion T.frame τ) (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) : IsExhaustion (T.stretch G).frame τ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd (T : MetricFrame I M n) (i : Fin n) (x : M) :
      frameDeriv T.frame i τ x = (trivial T ℝ).gradient τ x i := (deriv_trivial i τ x).symm
  obtain ⟨B, hB⟩ := hτ.exists_bound
  have hs := isSmooth_gradient (isSmooth_trivial (T := T.stretch G).2 hτ.contMDiff)
  obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn hs.continuous_norm.continuousOn
  simp only [norm_norm] at hB'
  refine ⟨hτ.contMDiff, hτ.isCompact_le, max B B', fun x i => ?_⟩
  by_cases hx : x ∈ K
  · rw [hd]
    exact (PiLp.norm_apply_le _ i).trans ((hB' x hx).trans (le_max_right _ _))
  · rw [hd, gradient_stretch_eq hτ.contMDiff hK h hx, ← hd]
    exact (hB x i).trans (le_max_left _ _)

/-- **A second exhaustion for another metric** which differs on a compact set only. -/
theorem InstantonKnot.IsSecondExhaustion.stretch (hτ : IsSecondExhaustion T τ) (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) : IsSecondExhaustion (T.stretch G) τ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hO := hK.isClosed.isOpen_compl
  have hid := ((trivial T ℝ).isIdentification_stretch hO h).toIsIdentification.trivial (V := ℝ)
  have hs := isSmooth_gradient (isSmooth_trivial (T := T.stretch G).2 hτ.contMDiff)
  obtain ⟨C, hC⟩ := hτ.exists_bound_gradient
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn
    (isSmooth_gradient hs).continuous_norm.continuousOn
  simp only [norm_norm] at hC'
  refine ⟨hτ.toIsExhaustion.stretch hK h, max C C', fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hC' x hx).trans (le_max_right _ _)
  · refine (congrArg norm ((hid.forms.gradient_comp hx (hs.isDiffAt x)).symm.trans
      (gradient_congr ?_))).trans_le ((hC x).trans (le_max_left _ _))
    exact eventually_of_mem (hO.mem_nhds hx) fun y hy => gradient_stretch_eq hτ.contMDiff hK h hy

end Exhaustion

section Sobolev

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {T T' : MetricFrame I M n} {B C : ℝ≥0}

/-- The derivatives of functions for two metrics. -/
theorem InstantonKnot.MetricBundle.IsJetField.norm_gradient_trivial_le
    (h : IsJetField (trivial T ℝ) (trivial T' ℝ) (fun _ => ContinuousLinearMap.id ℝ ℝ) B)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    ‖(trivial T' ℝ).gradient f x‖ ≤ B * ‖(trivial T ℝ).gradient f x‖ := by
  have h1 (T : MetricFrame I M n) : (trivial T ℝ).gradient (fun y => f y + -f x) x =
      (trivial T ℝ).gradient f x := by
    ext i
    rw [gradient_apply, gradient_apply, deriv_trivial, deriv_trivial, frameDeriv_fun_add T.frame i
      (hf.mdifferentiableAt (by simp)) mdifferentiableAt_const, frameDeriv_fun_const, add_zero]
  have h2 := h.norm_gradient_le (u := fun y => f y + -f x) x
    (isSmooth_trivial.2 (hf.add contMDiff_const))
  simpa [h1] using h2

/-- **The inequality of Sobolev for another metric.** -/
theorem PropertyP.IsSobolevPiece.of_isJetField (hC : IsSobolevPiece I T.frame univ C)
    (h : IsJetField (trivial T ℝ) (trivial T' ℝ) (fun _ => ContinuousLinearMap.id ℝ ℝ) B)
    (h' : IsJetField (trivial T' ℝ) (trivial T ℝ) (fun _ => ContinuousLinearMap.id ℝ ℝ) B) :
    IsSobolevPiece I T'.frame univ (B * (C * (B * B ^ 2) ^ 2)) := by
  intro w hw hc _
  have hB : (1 : ℝ≥0∞) ≤ B := by exact_mod_cast h.one_le
  have h0 (T : MetricFrame I M n) (x : M) : ∑ i, ‖frameDeriv T.frame i w x‖ₑ ^ 2 =
      ‖(trivial T ℝ).gradient w x‖ₑ ^ 2 := by
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    exact Finset.sum_congr rfl fun i _ => by rw [gradient_apply, deriv_trivial]
  have h1 : frameEnergy T.frame w ≤ B * B ^ 2 * frameEnergy T'.frame w := by
    have h2 (x : M) : ‖w x‖ₑ ^ 2 + ∑ i, ‖frameDeriv T.frame i w x‖ₑ ^ 2 ≤
        B ^ 2 * (‖w x‖ₑ ^ 2 + ∑ i, ‖frameDeriv T'.frame i w x‖ₑ ^ 2) := by
      rw [h0, h0, mul_add, ← mul_pow, ← mul_pow]
      gcongr
      · exact le_mul_of_one_le_left zero_le hB
      · rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
        exact_mod_cast h'.norm_gradient_trivial_le hw x
    refine (lintegral_mono' h'.volume_le h2).trans_eq ?_
    rw [lintegral_smul_measure, lintegral_const_mul' _ _ (by simp), smul_eq_mul, mul_assoc]
    rfl
  have h2 : ∫⁻ x, ‖w x‖ₑ ^ 4 ∂T'.volume ≤ B * ∫⁻ x, ‖w x‖ₑ ^ 4 ∂T.volume := by
    rw [← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' h.volume_le le_rfl
  refine h2.trans ((mul_le_mul_right ((hC w hw hc (subset_univ _)).trans
    (mul_le_mul_right (pow_le_pow_left₀ zero_le h1 2) _)) _).trans_eq ?_)
  push_cast
  ring

/-- **The inequality of Sobolev for the metrics of a smooth family.** -/
theorem PropertyP.IsSobolevPiece.exists_stretch [BoundarylessManifold I M] [SigmaCompactSpace M]
    [T2Space M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → T.Stretch} {K : Set M}
    (hC : IsSobolevPiece I T.frame univ C) (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K)
    (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) (s₀ : P) :
    ∃ C', ∀ᶠ s in 𝓝 s₀, IsSobolevPiece I (T.stretch (G s)).frame univ C' := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨B, hB⟩ := (isFamilyEquiv_trivial (V := ℝ) h).exists_isJetField hG hK h s₀
  exact ⟨_, hB.mono fun s hs => hC.of_isJetField hs.1 hs.2⟩

end Sobolev

namespace InstantonKnot.MetricBundle

variable [BoundarylessManifold I M] [T2Space M] {T T' : MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {N : ℝ} {K : Set M}

/-- The curvature as a field of endomorphisms. -/
theorem IsCurvatureBound.norm_curvatureMap_le (hN : F.IsCurvatureBound N) (i j : Fin n) (x : M) :
    ‖F.curvatureMap i j x‖ ≤ N := by
  refine ContinuousLinearMap.opNorm_le_bound _ hN.nonneg fun p => ?_
  obtain ⟨u, hu, hp⟩ := F.exists_read_eventuallyEq (T.mem_source_index x)
    (F.turn (T.index x) x p)
  have h1 : u x = p := (F.turn (T.index x) x).injective hp.self_of_nhds
  rw [← h1, ← F.extDeriv_gradient (hu.isSmoothAt x)]
  exact hN.norm_extDeriv_le u hu i j x

/-- Bounds of the curvature off a set and on it. -/
private theorem isCurvatureBound_max (hK : IsClosed K) {C : ℝ} (hN : F.IsCurvatureBound N)
    (h : F.IsIdentification F' (.ofSet Kᶜ hK.isOpen_compl))
    (hC : ∀ x ∈ K, ∀ i j, ‖F'.curvatureMap i j x‖ ≤ C) : F'.IsCurvatureBound (max N C) :=
  isCurvatureBound_of_curvatureMap (hN.nonneg.trans (le_max_left _ _)) fun x i j => by
    by_cases hx : x ∈ K
    · exact (hC x hx i j).trans (le_max_right _ _)
    · exact (congrArg norm (h.curvatureMap_eq hx i j).symm).trans_le
        ((hN.norm_curvatureMap_le i j x).trans (le_max_left _ _))

/-- **The curvature for another metric** and another bundle which differ on a compact set only. -/
theorem IsIdentification.exists_isCurvatureBound (hK : IsCompact K)
    (h : F.IsIdentification F' (.ofSet Kᶜ hK.isClosed.isOpen_compl)) (hN : F.IsCurvatureBound N) :
    ∃ N', F'.IsCurvatureBound N' :=
  (F'.exists_norm_curvatureMap_le hK).imp' (max N) fun _ hC =>
    isCurvatureBound_max hK.isClosed hN h hC

/-- **The curvature for the metrics of a smooth family** has one bound near each parameter. -/
theorem IsFamilyEquiv.exists_isCurvatureBound {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P → T.Stretch} {B : ∀ s, MetricBundle (T.stretch (G s)) V} {Y : P → M → V ≃L[ℝ] V}
    (hY : IsFamilyEquiv K F B Y) (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K) (s₀ : P)
    (hN : F.IsCurvatureBound N) : ∃ N', ∀ᶠ s in 𝓝 s₀, (B s).IsCurvatureBound N' := by
  obtain ⟨C, hC⟩ := hY.isFamily.exists_norm_curvatureMap_le hG hK s₀
  exact ⟨max N C, hC.mono fun s hs =>
    isCurvatureBound_max hK.isClosed hN (hY.isIdentification s hK.isClosed) hs⟩

end InstantonKnot.MetricBundle

end FurtherProofs
