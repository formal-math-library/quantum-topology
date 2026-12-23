/-
The terms of the equation of critical points in another frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovedFamily
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.FlatFunction
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.HolonomyGradient

/-!
# Slice terms in another frame

The gradient of a function of the connections on a closed three-manifold depends on the metric, but
as a two-form it does not.  So the term for one frame gives the term with the same function for
every other frame, and the two have the same critical points.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.moved S ht ht'`: the term in the frame `f`.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.moved_function`: the function is the same.
* `FurtherProofs.PropertyP.SliceTerm.isCritical_moved_iff`: so are the critical points.
* `FurtherProofs.PropertyP.SliceTerm.IsHolonomyGradient.moved`,
  `FurtherProofs.PropertyP.SliceTerm.exists_isPeak_moved`: properties which carry over.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame matForm l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] {T : N → Matrix (Fin 3) (Fin 3) ℝ}

/-! ### Invariant fields of matrices -/

/-- A continuous field of matrices on a compact space is bounded. -/
theorem exists_formSize_matForm_le [CompactSpace N] (hT : ∀ a b, Continuous fun x => T x a b) :
    ∃ c : ℝ≥0, 1 ≤ c ∧ ∀ (A : Form N) x, formSize (matForm T A) x ≤ c * formSize A x := by
  choose C hC using fun a b => isCompact_univ.exists_bound_of_continuousOn (hT a b).continuousOn
  set c : ℝ≥0 := ∑ a, ∑ b, (C a b).toNNReal
  have hc : ∀ a b x, ‖T x a b‖ₑ ≤ (C a b).toNNReal := fun a b x => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC a b x (mem_univ x))
  refine ⟨1 + c, le_self_add, fun A x => ?_⟩
  calc formSize (matForm T A) x ≤ ∑ a, ∑ b, (C a b).toNNReal * ‖A b x‖ₑ :=
        Finset.sum_le_sum fun a _ => (enorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
          rw [enorm_smul]
          exact mul_le_mul' (hc a b x) le_rfl)
    _ ≤ ∑ a, ∑ b, (C a b).toNNReal * formSize A x := Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun b _ => mul_le_mul' le_rfl
          (Finset.single_le_sum (f := fun b => ‖A b x‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ b))
    _ ≤ _ := by
        simp only [← Finset.sum_mul]
        refine mul_le_mul' ?_ le_rfl
        push_cast [c]
        exact le_add_self

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {G : Type*} [Group G] [MulAction G N]
  {q : G → ℍ[ℝ]} {A a : Form N}

/-- An invariant field of matrices preserves paths of connections. -/
theorem IsConnectionPath.matForm {A : ℝ → Form N} (hA : IsConnectionPath (𝓡 3) q A)
    (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b) (hG : ∀ (g : G) x, T (g • x) = T x) :
    IsConnectionPath (𝓡 3) q fun t => matForm T (A t) where
  isConnection t a := ⟨contMDiff_finsetSum fun b _ => (hT a b).smul (hA.isConnection t b).1,
    fun x => by simp [InstantonFloer.Closed.matForm, Fin.sum_univ_three,
      (hA.isConnection t _).2.1 x], fun g x => by
    simp only [InstantonFloer.Closed.matForm, hG g x, (hA.isConnection t _).2.2 g x,
      Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]⟩
  contMDiff a := contMDiff_finsetSum fun b _ =>
    ((hT a b).comp contMDiff_snd).smul (hA.contMDiff b)

/-- An invariant field of matrices preserves the forms of connections. -/
theorem IsConnection.matForm (hA : IsConnection (𝓡 3) q A)
    (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b) (hG : ∀ (g : G) x, T (g • x) = T x) :
    IsConnection (𝓡 3) q (matForm T A) :=
  (hA.path.matForm hT hG).isConnection 0

variable [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e f : OrientedFrame o}

/-- The matrix of two invariant frames is invariant. -/
theorem IsTwist.transition_smul (ht : IsTwist e.toFun q) (ht' : IsTwist f.toFun q) (g : G) (x : N) :
    e.transition f (g • x) = e.transition f x :=
  ht.frameMatrix_smul ht' e.isFrame g x

/-- The cofactors of the matrix of two invariant frames are invariant. -/
theorem IsTwist.cofactorField_smul (ht : IsTwist e.toFun q) (ht' : IsTwist f.toFun q) (g : G)
    (x : N) : cofactorField e f (g • x) = cofactorField e f x := by
  rw [cofactorField, cofactorField, ht.transition_smul ht']

variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N]

/-- The inner product in another frame. -/
theorem l2Inner_matForm_cofactorField (e f : OrientedFrame o) (V a : Form N) :
    l2Inner f (matForm (cofactorField e f) V) a = l2Inner e V (matForm (f.transition e) a) := by
  rw [funext (cofactorField_symm_eq f e), l2Inner_matForm_inv_det_transpose]

/-- The volumes of two frames of a compact manifold. -/
theorem exists_frameVolume_le_smul (e f : OrientedFrame o) :
    ∃ c : ℝ≥0, 1 ≤ c ∧ frameVolume f.toFun ≤ (c : ℝ≥0∞) • frameVolume e.toFun := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_frameRatio e.isFrame f.isFrame).continuous.continuousOn
  refine ⟨1 + C.toNNReal, le_self_add, ?_⟩
  rw [frameVolume_eq_withDensity_frameRatio e.isFrame f.isFrame, ← withDensity_const]
  refine withDensity_mono (ae_of_all _ fun x => ?_)
  rw [ENNReal.coe_add]
  exact le_add_left (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x (mem_univ x))))

/-! ### The term -/

namespace SliceTerm

/-- The term in the frame `f`. -/
theorem exists_moved [T2Space N] (S : SliceTerm e.isFrame q) (ht : IsTwist e.toFun q)
    (ht' : IsTwist f.toFun q) : ∃ S' : SliceTerm f.isFrame q,
      (∀ A, S'.toFun A = matForm (cofactorField e f) (S.toFun (matForm (f.transition e) A))) ∧
      ∀ A a, S'.deriv A a = matForm (cofactorField e f)
        (S.deriv (matForm (f.transition e) A) (matForm (f.transition e) a)) := by
  obtain ⟨c, hc, hcb⟩ := exists_formSize_matForm_le fun a b =>
    (contMDiff_cofactorField e f a b).continuous
  obtain ⟨c', hc', hcb'⟩ := exists_formSize_matForm_le fun a b =>
    (contMDiff_transition f e a b).continuous
  obtain ⟨v, hv, hν⟩ := exists_frameVolume_le_smul e f
  obtain ⟨v', hv', hμ⟩ := exists_frameVolume_le_smul f e
  have hT : ∀ {A : Form N}, IsConnection (𝓡 3) q A →
      IsConnection (𝓡 3) q (matForm (f.transition e) A) := fun hA =>
    hA.matForm (contMDiff_transition f e) (ht'.transition_smul ht)
  have hTp : ∀ {A : ℝ → Form N}, IsConnectionPath (𝓡 3) q A →
      IsConnectionPath (𝓡 3) q fun t => matForm (f.transition e) (A t) := fun hA =>
    hA.matForm (contMDiff_transition f e) (ht'.transition_smul ht)
  have hC : ∀ {A : ℝ → Form N}, IsConnectionPath (𝓡 3) q A →
      IsConnectionPath (𝓡 3) q fun t => matForm (cofactorField e f) (A t) := fun hA =>
    hA.matForm (contMDiff_cofactorField e f) (ht.cofactorField_smul ht')
  have hm : ∀ {a : Form N} (x : N), (∀ i, Continuous (a i)) →
      S.majorant.toFun (formSize (matForm (f.transition e) a)) x ≤
        c' * S.majorant.toFun (formSize a) x := fun {a} x ha =>
    (S.majorant.mono (fun y => hcb' a y) x).trans_eq (congrFun (S.majorant.smul c'
      (Finset.measurable_sum _ fun i _ => (ha i).enorm.measurable)) x)
  have h1 : (c : ℝ≥0∞) ≤ c * c' := le_mul_of_one_le_right' (by exact_mod_cast hc')
  have h2 : (c' : ℝ≥0∞) ≤ c * c' := le_mul_of_one_le_left' (by exact_mod_cast hc)
  have hmul : ∀ {u v : N → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v → Continuous fun x => u x * v x := fun hu hv =>
    hu.continuous.mul hv.continuous
  refine ⟨{
    toFun := fun A => matForm (cofactorField e f) (S.toFun (matForm (f.transition e) A))
    deriv := fun A a => matForm (cofactorField e f)
      (S.deriv (matForm (f.transition e) A) (matForm (f.transition e) a))
    majorant := (c * c') • S.majorant.change hν hμ hv hv'
    bound := c * S.bound
    isConnectionPath := fun hA => hC (S.isConnectionPath (hTp hA))
    isConnectionPath_deriv := fun hA ha => hC (S.isConnectionPath_deriv (hTp hA) (hTp ha))
    hasDerivAt := fun {A} t i x hA => ?_
    deriv_add := fun hA ha hb => by
      rw [matForm_add, S.deriv_add (hT hA) (hT ha) (hT hb), matForm_add]
    deriv_smul := fun r hA ha => by
      rw [matForm_smul, S.deriv_smul r (hT hA) (hT ha), matForm_smul]
    formSize_le := fun x hA => by
      rw [ENNReal.coe_mul]
      exact (hcb _ x).trans (mul_le_mul' le_rfl (S.formSize_le x (hT hA)))
    formSize_deriv_le := fun {A a} x hA ha => ?_
    formSize_deriv_sub_le := fun {A a b} x hA ha hb => ?_
    formSize_mul_sub_le := fun {A B φ} x hA hB hφ hφq => ?_
    integral_inner_deriv := fun {A a b} hA ha hb => ?_
    covDivergence_eq_zero := fun {A} x hA => ?_ }, fun _ => rfl, fun _ _ => rfl⟩
  · have h3 : (fun j y => _root_.deriv (fun s => matForm (f.transition e) (A s) j y) t) =
        matForm (f.transition e) fun j y => _root_.deriv (fun s => A s j y) t :=
      funext fun j => funext fun y => (HasDerivAt.fun_sum fun b _ =>
        (hA.hasDerivAt t b y).const_smul (f.transition e y j b)).deriv
    rw [← h3]
    exact HasDerivAt.fun_sum fun b _ =>
      (S.hasDerivAt t b x (hTp hA)).const_smul (cofactorField e f x i b)
  · refine (hcb _ x).trans ((mul_le_mul' le_rfl ((S.formSize_deriv_le x (hT hA) (hT ha)).trans
      (hm x fun i => (ha i).1.continuous))).trans_eq ?_)
    rw [Majorant.smul_toFun, ENNReal.coe_mul, mul_assoc]
    rfl
  · rw [matForm_add, ← matForm_sub]
    refine (hcb _ x).trans ((mul_le_mul' le_rfl ((S.formSize_deriv_sub_le x (hT hA) (hT ha)
      (hT hb)).trans (mul_le_mul' (hm x fun i => (hb i).1.continuous)
        (hm x fun i => (ha i).1.continuous)))).trans ?_)
    rw [Majorant.smul_toFun, Majorant.smul_toFun, ENNReal.coe_mul]
    have h3 : ∀ u v : ℝ≥0∞, c * (c' * u * (c' * v)) ≤ c * c' * u * (c * c' * v) := fun u v => by
      rw [← mul_assoc, ← mul_assoc (c : ℝ≥0∞) c' u]
      exact mul_le_mul' le_rfl (mul_le_mul' h2 le_rfl)
    exact h3 _ _
  · have h3 : (fun i y => φ y * matForm (cofactorField e f)
        (S.toFun (matForm (f.transition e) B)) i y -
          matForm (cofactorField e f) (S.toFun (matForm (f.transition e) A)) i y * φ y) =
        matForm (cofactorField e f) fun i y => φ y * S.toFun (matForm (f.transition e) B) i y -
          S.toFun (matForm (f.transition e) A) i y * φ y := by
      funext i y
      simp only [InstantonFloer.Closed.matForm, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    have h4 : (fun i y => frameDeriv e.toFun i φ y + matForm (f.transition e) A i y * φ y -
        φ y * matForm (f.transition e) B i y) = matForm (f.transition e) fun i y =>
          frameDeriv f.toFun i φ y + A i y * φ y - φ y * B i y := by
      funext i y
      have h5 : frameDeriv e.toFun i φ y =
          ∑ b, f.transition e y i b • frameDeriv f.toFun b φ y :=
        deriv_eq_sum_transition f e i φ y
      simp only [h5, InstantonFloer.Closed.matForm, smul_add, smul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    rw [h3]
    refine (hcb _ x).trans ((mul_le_mul' le_rfl (S.formSize_mul_sub_le x (hT hA) (hT hB) hφ
      hφq)).trans ?_)
    rw [h4]
    refine (mul_le_mul' le_rfl (hm x fun i => ?_)).trans_eq ?_
    · exact ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn f.isFrame i)
        hφ).continuous.add (hmul (hA i).1 hφ)).sub (hmul hφ (hB i).1)
    · rw [Majorant.smul_toFun, ENNReal.coe_mul, mul_assoc]
      rfl
  · have h3 := S.integral_inner_deriv (hT hA) (hT ha) (hT hb)
    have h4 := l2Inner_matForm_cofactorField e f (S.deriv (matForm (f.transition e) A)
      (matForm (f.transition e) a)) b
    have h5 := l2Inner_matForm_cofactorField e f (S.deriv (matForm (f.transition e) A)
      (matForm (f.transition e) b)) a
    simp only [l2Inner] at h4 h5
    rw [h4, h3]
    simp only [real_inner_comm] at h5 ⊢
    exact h5.symm
  · have h3 : IsGaugeOrthogonal e (matForm (f.transition e) A)
        (S.toFun (matForm (f.transition e) A)) := fun ξ hξ _ => by
      refine (integral_sum_inner_covDeriv e.isFrame (hT hA) (S.isConnection (hT hA)) hξ).trans ?_
      simp [S.covDivergence_eq_zero _ (hT hA)]
    have h4 := h3.matForm_cofactor e f
    rw [matForm_transition_symm] at h4
    have h5 := congrFun (h4.covAdjoint_eq_zero (fun i => ⟨(hA i).1, (hA i).2.1⟩) fun i =>
      ⟨((hC (S.isConnectionPath (hTp hA.path))).isConnection 0 i).1,
        ((hC (S.isConnectionPath (hTp hA.path))).isConnection 0 i).2.1⟩) x
    exact neg_eq_zero.1 h5

variable [T2Space N] (S : SliceTerm e.isFrame q) (ht : IsTwist e.toFun q) (ht' : IsTwist f.toFun q)

/-- **The term in the frame `f`**: the gradient of the same function. -/
def moved : SliceTerm f.isFrame q :=
  (S.exists_moved ht ht').choose

theorem moved_toFun (A : Form N) : (S.moved ht ht').toFun A =
    matForm (cofactorField e f) (S.toFun (matForm (f.transition e) A)) :=
  (S.exists_moved ht ht').choose_spec.1 A

theorem moved_deriv (A a : Form N) : (S.moved ht ht').deriv A a = matForm (cofactorField e f)
    (S.deriv (matForm (f.transition e) A) (matForm (f.transition e) a)) :=
  (S.exists_moved ht ht').choose_spec.2 A a

theorem moved_toFun_matForm (A : Form N) : (S.moved ht ht').toFun (matForm (e.transition f) A) =
    matForm (cofactorField e f) (S.toFun A) := by
  rw [moved_toFun, matForm_transition_symm]

/-- **The function is the same.** -/
theorem moved_function (A : Form N) :
    (S.moved ht ht').function (matForm (e.transition f) A) = S.function A := by
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h := l2Inner_matForm_cofactorField e f (S.toFun (s • A)) (matForm (e.transition f) A)
  rw [matForm_transition_symm] at h
  beta_reduce
  rw [← matForm_smul, moved_toFun_matForm]
  exact h

variable {S ht ht'}

/-- **The critical points are the same.** -/
theorem isCritical_moved_iff :
    (S.moved ht ht').IsCritical (matForm (e.transition f) A) ↔ S.IsCritical A := by
  have h1 : IsConnection (𝓡 3) q (matForm (e.transition f) A) ↔ IsConnection (𝓡 3) q A :=
    ⟨fun h => by
      simpa only [matForm_transition_symm] using
        h.matForm (contMDiff_transition f e) (ht'.transition_smul ht),
      fun h => h.matForm (contMDiff_transition e f) (ht.transition_smul ht')⟩
  refine (and_congr_left' h1).trans (and_congr_right fun hA => ?_)
  have h2 : InstantonFloer.Closed.starCurvature f (matForm (e.transition f) A) +
      (S.moved ht ht').toFun (matForm (e.transition f) A) = matForm (cofactorField e f)
        (InstantonFloer.Closed.starCurvature e A + S.toFun A) := by
    rw [moved_toFun_matForm, matForm_add, starCurvature_matForm_transition e f fun i =>
      ⟨(hA i).1, (hA i).2.1⟩]
    rfl
  have h3 : ∀ {V : Form N}, matForm (cofactorField e f) V = 0 ↔ V = 0 := fun {V} =>
    ⟨fun h => by rw [← matForm_cofactorField_symm e f V, h, matForm_zero_right],
      fun h => by rw [h, matForm_zero_right]⟩
  have h4 : ∀ {V : Form N}, (∀ i x, V i x = 0) ↔ V = 0 := fun {V} =>
    ⟨fun h => funext fun i => funext (h i), fun h i x => by rw [h]; rfl⟩
  exact h4.trans ((Eq.congr_left h2).trans (h3.trans h4.symm))

/-- **Gradients of holonomy perturbations** carry over. -/
theorem IsHolonomyGradient.moved (hS : S.IsHolonomyGradient) (ht : IsTwist e.toFun q)
    (ht' : IsTwist f.toFun q) : (S.moved ht ht').IsHolonomyGradient := by
  obtain ⟨F, hF, h⟩ := hS
  obtain ⟨c, hc⟩ := mem_cylinderFunctions.1 hF
  refine ⟨fun A => F (matForm (f.transition e) A), mem_cylinderFunctions.2 ⟨c, fun A hA => ?_⟩,
    fun A hA => ?_⟩
  · simp only [hc _ (isConnection_matForm f e hA), eval_matForm f e]
  · obtain ⟨hν, hd⟩ := h _ (hA.matForm (contMDiff_transition f e) (ht'.transition_smul ht))
    rw [moved_toFun]
    refine ⟨isConnection_matForm_cofactor e f hν, fun b hb _ => ?_⟩
    have h1 := hd _ (isConnection_matForm f e hb) fun a => HasCompactSupport.of_compactSpace _
    rw [l2Inner_matForm_cofactorField]
    simpa only [matForm_add, matForm_smul] using h1

/-- **Peaks** carry over, up to a constant. -/
theorem exists_isPeak_moved (ht : IsTwist e.toFun q) (ht' : IsTwist f.toFun q) : ∃ C : ℝ,
    ∀ (S : SliceTerm e.isFrame q) (B : Form N) (δ : ℝ), S.IsPeak B δ →
      (S.moved ht ht').IsPeak (matForm (e.transition f) B) (C * δ) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  obtain ⟨C₁, hC₁, h1⟩ := exists_sum_norm_sq_matForm_le (T := cofactorField e f) fun a b =>
    (contMDiff_cofactorField e f a b).continuous
  obtain ⟨C₂, hC₂, h2⟩ := exists_integral_frameVolume_le e f
  have hT : ∀ {A : Form N}, IsConnection (𝓡 3) q A →
      IsConnection (𝓡 3) q (matForm (f.transition e) A) := fun hA =>
    hA.matForm (contMDiff_transition f e) (ht'.transition_smul ht)
  have hf : ∀ (S : SliceTerm e.isFrame q) (A : Form N),
      (S.moved ht ht').function A = S.function (matForm (f.transition e) A) := fun S A => by
    rw [← moved_function S ht ht', matForm_transition_symm]
  refine ⟨C₂ * C₁, fun S B δ h => ⟨fun {A} hA => ?_, fun {A} hA => ?_⟩⟩
  · rw [moved_function, hf]
    exact h.function_le (hT hA)
  · have h3 := S.isConnection (hT hA)
    have hc : ∀ {V : Form N}, (∀ i, Continuous (V i)) → Continuous fun y => ∑ i, ‖V i y‖ ^ 2 :=
      fun hV => continuous_finsetSum _ fun i _ => (hV i).norm.pow 2
    have hi : ∀ {F : N → ℝ}, Continuous F → Integrable F (frameVolume e.toFun) := fun hF =>
      hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h4 := hc fun i => ((S.moved ht ht').isConnection hA i).1.continuous
    have h5 := hc fun i => (h3 i).1.continuous
    rw [moved_function, hf, mul_assoc, mul_assoc]
    refine (h2 _ h4 fun y => Finset.sum_nonneg fun i _ => sq_nonneg _).trans
      (mul_le_mul_of_nonneg_left ?_ hC₂)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.integral_sq_le (hT hA)) hC₁)
    rw [← integral_const_mul]
    refine integral_mono (hi h4) ((hi h5).const_mul C₁) fun y => ?_
    rw [moved_toFun]
    exact h1 _ y

end SliceTerm

end FurtherProofs.PropertyP
