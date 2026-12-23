/-
The gauge directions and the cokernel of the linearised equation of anti-self-duality, over an
orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.ValueDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.GaugeDirection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.Orbifold.Monopole.Generic.GaugePart
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Poincare
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.ParallelMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothCongr
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Deformation

/-!
# Gauge directions and the cokernel over orbifolds

The values of the linearised equation of anti-self-duality are pairs of an imaginary section and a
self-dual form.  In the direction of the gauge group only the section is left, and it is a
Laplacian.  So the first part of a pair orthogonal to the range is covariantly constant, and it
vanishes if the volume is infinite.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsSolution.exists_covForm_eq_zero`: the first part
  is covariantly constant.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSolution.ae_apply_zero_eq_zero`: it vanishes.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot
  (ImaginaryForm imaginaryPart isDiracSymbol_imaginarySymbol re_toForm toForm toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace IsExhaustion)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M]

/-- The brackets of a form with a quaternion. -/
private theorem norm_lie_form_le {n : ℕ} (a : PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : ℍ[ℝ]) :
    ‖(WithLp.toLp 2 fun i => ⁅a i, p⁆ : PiLp 2 fun _ : Fin n => ℍ[ℝ])‖ ≤ 2 * ‖a‖ * ‖p‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [PiLp.toLp_apply, Ring.lie_def]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul]
  ring

omit [I.Boundaryless] in
/-- The sections of class `L²_1` do not depend on the connection. -/
private theorem isJetField_recentre {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) {K : ℝ≥0}
    (hK : ∀ x, ‖A x‖ ≤ K) : MetricBundle.IsJetField F.toMetricBundle
      (F.recentre hA.1).toMetricBundle (fun _ => ContinuousLinearMap.id ℝ ℍ[ℝ]) (1 + 2 * K) where
  volume_le := by
    refine Measure.le_iff.2 fun s _ => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast le_self_add)
  one_le := le_self_add
  isSmooth_cover hu := hu
  norm_le _ := ContinuousLinearMap.norm_id_le.trans (by exact_mod_cast le_self_add)
  norm_gradient_cover_le {u} y _ := by
    have h1 : (F.onCover.recentre (A := A ∘ proj) hA.1).gradient u y =
        F.onCover.gradient u y + WithLp.toLp 2 fun i => ⁅A (proj y) i, u y⁆ :=
      congrFun (InstantonKnot.QuaternionBundle.gradient_recentre (F := F.onCover) hA.1 u) y
    have h2 : ‖WithLp.toLp 2 fun i => ⁅A (proj y) i, u y⁆‖ ≤ 2 * K * ‖u y‖ :=
      (norm_lie_form_le _ _).trans (by gcongr; exact hK (proj y))
    refine (congrArg norm h1).trans_le ((norm_add_le_of_le le_rfl h2).trans ?_)
    have h3 : ((1 + 2 * K : ℝ≥0) : ℝ) = 1 + 2 * K := by push_cast; ring
    rw [h3, one_add_mul, mul_add]
    exact add_le_add (le_add_of_nonneg_right (norm_nonneg (u y)))
      (le_add_of_nonneg_left (by positivity))

variable [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A : M → FormSpace} {P : Perturbation F} {C : ℝ≥0} {τ : M → ℝ} {R : ℝ}

namespace QuaternionBundle.IsSolution

variable (hA : F.IsSolution P.toFun A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
  (hC : F.imaginaryForms.IsEmbedded C)

/-- The linearised equation in the direction of the gauge group. -/
private theorem exists_isJet_covForm {f : M → ℍ[ℝ]} (hf : F.IsTest f) :
    ∃ J : F.imaginaryForms.jets, ∀ᵐ x ∂T.volume,
      toForm (P.sliceDeriv hA.isConnection hb hC 0 J x) = WithLp.toLp 2
        (Fin.cons ((F.recentre hA.isConnection.1).divergence (F.covForm A f) x) 0) := by
  have ha := hA.isConnection.covForm hf.isSmooth hf.re_eq_zero
  have hac : HasCompactSupport (F.covForm A f) := hf.hasCompactSupport.mono' fun x hx => by
    by_contra h
    exact hx (covForm_eq_zero_of_notMem_tsupport A h)
  obtain ⟨J, hJ⟩ := ha.isSmooth_imaginaryPart.exists_isJet (hac.comp_left (map_zero _))
  have h0 : (fun x => toForm (imaginaryPart (F.covForm A f x))) = F.covForm A f :=
    funext fun x => toForm_imaginaryPart (ha.2 x)
  have h1 : P.sliceDeriv hA.isConnection hb hC 0 J = F.deformationOperator hA.isConnection hb J +
      P.valueDeriv hA.isConnection hC (F.imaginaryForms.jetValue J) := by
    rw [Perturbation.valueDeriv_jetValue]
    simp [Perturbation.sliceDeriv]
  refine ⟨J, ?_⟩
  filter_upwards [toForm_deformationOperator hA.isConnection hb hJ,
    P.toForm_valueDeriv hA.isConnection hC hJ, Lp.coeFn_add
      (F.deformationOperator hA.isConnection hb J)
      (P.valueDeriv hA.isConnection hC (F.imaginaryForms.jetValue J))] with x h2 h3 h4
  rw [h1, h4, Pi.add_apply, map_add, h2, h3, h0]
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [PiLp.add_apply, P.deriv_covForm hA.isConnection hf, P.apply_zero x hA.isConnection,
      Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero, deformation_apply_zero,
      ← divergence_recentre hA.isConnection.1]
    rfl
  · exact hA.deformation_covForm_add hf i x

variable (hτ : T.IsExhaustion τ) (hR : F.imaginaryValues.IsCurvatureBound R)
  {p : Lp (ImaginaryForm 4) 2 T.volume} (hp : ∀ K, ⟪p, P.sliceDeriv hA.isConnection hb hC 0 K⟫ = 0)
include hτ hR hp

/-- **The section in the cokernel is covariantly constant** at a solution. -/
theorem exists_covForm_eq_zero : ∃ f, F.IsSmooth f ∧ F.covForm A f = 0 ∧
    ∀ᵐ x ∂T.volume, toForm (p x) 0 = f x := by
  have hA' := hA.isConnection
  set G := F.recentre hA'.1
  -- the first part as a section of class `L²_1`
  obtain ⟨hm, e⟩ := P.exists_sliceDeriv_eq hA' hC hb
  obtain ⟨K, hK, -⟩ := isParallelSymbol_imaginarySymbol.exists_jet_of_weakSolution
    isDiracSymbol_imaginarySymbol hτ hR (q := 0) fun K => by
      rw [← e]
      exact (hp K).trans (inner_zero_left _).symm
  have hL : IsParallel F.imaginaryValues F.toMetricBundle
      ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0 : FormSpace →L[ℝ] ℍ[ℝ]) ∘L
        toForm.toContinuousLinearMap) := F.isParallel_values_proj.comp isParallel_toForm_values
  obtain ⟨B, hB⟩ := hb
  obtain ⟨Φ, -, -, hΦ⟩ := hL.isJetField.exists_jetMap
  obtain ⟨Ψ, -, -, hΨ⟩ := (isJetField_recentre hA' (K := B.toNNReal)
    fun x => (hB x).trans (le_max_left _ _)).exists_jetMap
  have h1 : G.jetValue (Ψ (Φ K)) =ᵐ[T.volume] fun x => toForm (p x) 0 := by
    filter_upwards [hΨ (Φ K), hΦ K] with x h1 h2
    rw [h1, ← hK]
    exact h2
  have h2 : G.jetGradient (Ψ (Φ K)) = 0 := by
    refine (MetricBundle.jetGradient_eq_zero_of_integral (q := fun _ => 0) continuous_const
      (fun _ => le_rfl) (C := 0) (fun _ => le_rfl) fun w hw hc => ?_).1
    have him : G.IsSmooth fun x => (w x).im := G.isParallel_im.isSmooth hw
    obtain ⟨J, hJ⟩ := exists_isJet_covForm hA ⟨B, hB⟩ hC (f := fun x => (w x).im)
      ⟨(isSmooth_recentre hA'.1).1 him, hc.comp_left rfl, fun _ => rfl⟩
    have h2 (x : M) : G.divergence (F.covForm A fun y => (w y).im) x =
        (G.divergence (G.gradient w) x).im := by
      refine Eq.trans ?_ (G.isParallel_im.divergence
        ((MetricBundle.isSmooth_gradient hw).isDiffAt x))
      rw [← gradient_recentre hA'.1]
      congr 1
      funext y
      ext i : 1
      exact G.isParallel_im.deriv (hw.isDiffAt y) i
    refine Eq.trans ?_ ((congrArg Neg.neg (hp J)).trans neg_zero)
    rw [L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [h1, hJ] with x h3 h4
    have h5 : ⟪toForm (p x) 0, (G.divergence (G.gradient w) x).im⟫ =
        ⟪toForm (p x) 0, G.divergence (G.gradient w) x⟫ := by
      have h6 : (toForm (p x) 0).re = 0 := re_toForm _ _
      simp [Quaternion.inner_def, h6]
      ring
    have h6 (a : FormSpace) (v : ℍ[ℝ]) : ⟪a, WithLp.toLp 2 (Fin.cons v 0)⟫ = ⟪a 0, v⟫ := by
      simp [PiLp.inner_apply, Fin.sum_univ_succ]
    rw [h3, ← toForm.inner_map_map, h4, h6, zero_smul, zero_sub, inner_neg_right, ← h5, ← h2]
  have h3 := MetricBundle.isLocalJet_jet (Ψ (Φ K))
  rw [h2] at h3
  obtain ⟨f, hf, hKf, hf0⟩ := (h3.congr (ae_eq_refl _) (Lp.coeFn_zero _ _ _)).exists_parallel
  refine ⟨f, (isSmooth_recentre hA'.1).1 hf, (gradient_recentre hA'.1 f).symm.trans hf0, ?_⟩
  filter_upwards [h1, hKf] with x h4 h5
  rw [← h4, h5]

/-- **The section in the cokernel vanishes** if all components have infinite volume. -/
theorem ae_apply_zero_eq_zero (hM : ∀ S : Set M, IsClopen S → S.Nonempty → T.volume S = ⊤) :
    ∀ᵐ x ∂T.volume, toForm (p x) 0 = 0 := by
  obtain ⟨f, hf, hf0, hpf⟩ := exists_covForm_eq_zero hA hb hC hτ hR hp
  have h1 : (F.recentre hA.isConnection.1).gradient f = 0 := (gradient_recentre _ f).trans hf0
  have h2 (x : M) : f x = 0 := by
    by_contra hx
    have h3 := MetricBundle.IsSmooth.isClopen_norm_sq_eq
      ((isSmooth_recentre hA.isConnection.1).2 hf) h1 (‖f x‖ ^ 2)
    have h5 : MemLp (fun x => toForm (p x) 0) 2 T.volume :=
      ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0 : FormSpace →L[ℝ] ℍ[ℝ]) ∘L
        toForm.toContinuousLinearMap).comp_memLp' (Lp.memLp p)
    have h4 : MemLp (fun _ : M => ‖f x‖) 2 (T.volume.restrict {y | ‖f y‖ ^ 2 = ‖f x‖ ^ 2}) := by
      refine ((h5.ae_eq hpf).norm.restrict _).ae_eq ?_
      filter_upwards [ae_restrict_mem h3.isOpen.measurableSet] with y hy
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hy
    rcases (memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top).1 h4 with h6 | h6
    · exact hx (norm_eq_zero.1 h6)
    · rw [Measure.restrict_apply_univ, hM _ h3 ⟨x, rfl⟩] at h6
      exact h6.ne rfl
  exact hpf.mono fun x hx => hx.trans (h2 x)

end QuaternionBundle.IsSolution

end FurtherProofs.Orbifold
