/-
Gradient lines whose perturbation is multiplied by a function of the time.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationForcing
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingMeanValue
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Calculus

/-!
# Gradient lines with a moving perturbation

The perturbation of the equation of gradient lines moves along a smooth path with bounded
derivatives.  Where such a line has little energy it is slow, and where it is slow all its
derivatives are bounded in some gauge; the constants depend on the bounds of the path alone.

## Main results

* `FurtherProofs.PropertyP.exists_slow_of_moving`: little energy makes the line slow.
* `FurtherProofs.PropertyP.exists_jets_of_moving`: the derivatives are bounded in some gauge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily l2Inner matForm vectorField)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The matrix from a frame to itself. -/
theorem transition_self (e : OrientedFrame o) (x : M) : e.transition e x = 1 := by
  ext a b
  rw [OrientedFrame.transition, Matrix.of_apply, IsLocalFrameOn.coeff_apply_of_mem _ (mem_univ x),
    ← IsLocalFrameOn.toBasisAt_coe e.isFrame (mem_univ x), Module.Basis.repr_self,
    Finsupp.single_apply, Matrix.one_apply]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The form is not changed by the matrix one. -/
theorem matForm_of_eq_one {T : M → Matrix (Fin 3) (Fin 3) ℝ} (hT : ∀ x, T x = 1) (A : Form M) :
    matForm T A = A := by
  funext a x
  simp [matForm, hT, Matrix.one_apply]

/-- The components of a path in a frame which does not move. -/
theorem fixedComponents_const (A : ℝ → Form M) : fixedComponents e (fun _ => e) A = A :=
  funext fun t => matForm_of_eq_one (transition_self e) (A t)

/-- The velocity in a frame which does not move. -/
theorem movingVelocity_const (A : ℝ → Form M) : movingVelocity e (fun _ => e) A = formVelocity A :=
  funext fun t => by
    rw [movingVelocity, fixedComponents_const]
    exact matForm_of_eq_one (transition_self e) _

/-- The cofactors in a frame which does not move. -/
theorem cofactorField_self (e : OrientedFrame o) (x : M) : cofactorField e e x = 1 := by
  simp [cofactorField, transition_self]

variable [MeasurableSpace M] [BorelSpace M]

/-- A gradient line with a moving perturbation solves the equation with a moving frame. -/
theorem isMovingSolutionOn_of_vectorField {P : PerturbationFamily e} {η : ℝ → P.Element}
    {A : ℝ → Form M} (hA : IsSmoothPath A) (hA' : ∀ t, InstantonFloer.Closed.IsConnection (A t))
    {J : Set ℝ} (h : ∀ t ∈ J, formVelocity A t = vectorField P (η t) (A t)) :
    IsMovingSolutionOn e (fun _ => e) (fun t => P.gradient (η t)) A J where
  conn := hA'
  smooth := hA
  flow t ht := by
    rw [movingVelocity_const, fixedComponents_const, matForm_of_eq_one (cofactorField_self e)]
    exact h t ht

/-- A smooth path of perturbations with bounded derivatives. -/
theorem isElementPath_of_bounded {P : PerturbationFamily e} {η : ℝ → P.Element}
    (hη : ContDiff ℝ ∞ η) {N : ℕ → ℝ} (hN : ∀ k t, ‖iteratedDeriv k η t‖ ≤ N k) :
    IsElementPath P η (fun t => P.gradient (η t)) (max (N 0) (N 1)) where
  bound t := by
    have h := hN 0 t
    rw [iteratedDeriv_zero] at h
    exact h.trans (le_max_left _ _)
  lipschitz s t := by
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (C := N 1) (f := η)
      (fun x _ => hη.differentiable (by simp) x) (fun x _ => by
        have h := hN 1 x
        rwa [iteratedDeriv_one] at h) (mem_univ t) (mem_univ s)
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  eq _ _ _ := rfl

variable [CompactSpace M] [T2Space M]

/-- **Little energy makes a gradient line slow**, for moving perturbations. -/
theorem exists_slow_of_moving (P : PerturbationFamily e) (N : ℕ → ℝ) : ∃ ε > 0, ∃ C > 0,
    ∀ η : ℝ → P.Element, ContDiff ℝ ∞ η → (∀ k t, ‖iteratedDeriv k η t‖ ≤ N k) →
      ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, InstantonFloer.Closed.IsConnection (A t)) →
        ∀ t E, 0 < E → E ≤ ε →
          (∀ s ∈ Ioo (t - 1) (t + 1), formVelocity A s = vectorField P (η s) (A s)) →
            ∫ s in Icc (t - 1) (t + 1), l2Inner e (formVelocity A s) (formVelocity A s) ≤ E →
              ∀ s, |s - t| ≤ 1 / 8 → ∀ i y, ‖formVelocity A s i y‖ ^ 10 ≤ C * E := by
  obtain ⟨L, hL, hLb⟩ := IsElementPath.exists_isBoundedGradient P (max (N 0) (N 1))
  have hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition ((fun _ _ : ℝ => e) p.1.1 p.1.2) p.2 a b := fun a b => by
    simp only [transition_self]
    exact contMDiff_const
  obtain ⟨ε, C, hε, hC, hsup⟩ := exists_moving_velocityDensity_le_of_integral_le (e := e)
    (F := fun _ _ => e) hF (c := 0) (d := 0) (a := 0) (b := 0) (e₀ := e) (e₁ := e)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hL
  obtain ⟨C', r, hC', hr, hmean⟩ := exists_mean_value_moving_velocity (e := e)
    (F := fun _ _ => e) hF (c := 0) (d := 0) (a := 0) (b := 0) (e₀ := e) (e₁ := e)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hL
  simp only [movingVelocity_const] at hsup hmean
  set B := C * ε * 17 + 1
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  set D := C' * (1 + B + (1 + √B) * B)
  refine ⟨min ε (min r (1 / 8) ^ 5), by positivity, D ^ 5, by positivity,
    fun η hη hN A hA hA' t E hE0 hE hflow hEt s hs i y => ?_⟩
  have hs' := abs_le.1 hs
  have hG := hLb η _ (isElementPath_of_bounded hη hN)
  have hsol := isMovingSolutionOn_of_vectorField hA hA' hflow
  have hint : ∀ t₀ ρ, 0 ≤ ρ → t - 1 ≤ t₀ - ρ → t₀ + ρ ≤ t + 1 → ∫ s in (t₀ - ρ)..(t₀ + ρ),
      ∫ y, velocityDensity (formVelocity A s) y ∂frameVolume e.toFun ≤ E := fun t₀ ρ hρ h1 h2 => by
    have hl2 : ∀ s, ∫ y, velocityDensity (formVelocity A s) y ∂frameVolume e.toFun =
        l2Inner e (formVelocity A s) (formVelocity A s) := fun s => by
      simp only [l2Inner, velocityDensity, real_inner_self_eq_norm_sq]
    simp only [hl2]
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_mono_set (continuous_energy e hA).integrableOn_Icc
      (.of_forall fun s => l2Inner_self_nonneg _) (Icc_subset_Icc h1 h2).eventuallyLE).trans hEt
  have hJ : ∀ s ∈ Ioo (t - 1) (t + 1), Ioo (t - 1) (t + 1) ∈ 𝓝 s := fun s hs =>
    isOpen_Ioo.mem_nhds hs
  have hB' : ∀ s', |s' - t| ≤ 1 / 4 → ∀ y, velocityDensity (formVelocity A s') y ≤ B :=
    fun s' hs' y => by
      have h1 := hsup 0 ⟨le_rfl, le_rfl⟩ _ A hG hsol t (1 / 2) (by norm_num) (fun s hs => by
        have h2 := abs_le.1 hs
        exact hJ s ⟨by linarith, by linarith⟩) ((hint t (1 / 2) (by norm_num) (by linarith)
          (by linarith)).trans (hE.trans (min_le_left _ _))) s' y (hs'.trans_eq (by norm_num))
      refine h1.trans (add_le_add_left ?_ 1)
      rw [show ((1 / 2 : ℝ) ^ 4)⁻¹ + 1 = 17 by norm_num]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hint t (1 / 2) (by norm_num)
        (by linarith) (by linarith)).trans (hE.trans (min_le_left _ _))) hC.le) (by norm_num)
  set ρ := E ^ (1 / 5 : ℝ)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hE0 _
  have hρE : ρ ^ 5 = E := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hE0.le]
    norm_num
  have hρr : ρ ≤ min r (1 / 8) :=
    le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity)
      (hρE.trans_le (hE.trans (min_le_right _ _)))
  have hρ8 := hρr.trans (min_le_right _ _)
  have h1 := hmean 0 ⟨le_rfl, le_rfl⟩ _ A hG hsol s ρ B hρ (hρr.trans (min_le_left _ _))
    (fun s' h => by
      have h2 := abs_le.1 h
      exact hJ s' ⟨by linarith, by linarith⟩) hB (fun s' y h => hB' s' (by
        rw [abs_le] at h ⊢
        exact ⟨by linarith, by linarith⟩) y) y
  have h2 : ‖formVelocity A s i y‖ ^ 2 ≤ D * ρ := by
    refine (Finset.single_le_sum (f := fun a => ‖formVelocity A s a y‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (h1.trans ?_)
    rw [show D * ρ = C' * ((1 + B + (1 + √B) * B) * ρ) from mul_assoc _ _ _]
    refine mul_le_mul_of_nonneg_left ?_ hC'.le
    have h3 : (ρ ^ 4)⁻¹ * (∫ s in (s - ρ)..(s + ρ),
        ∫ y, velocityDensity (formVelocity A s) y ∂frameVolume e.toFun) ≤ ρ := by
      rw [inv_mul_le_iff₀ (by positivity), ← pow_succ, hρE]
      exact hint s ρ hρ.le (by linarith) (by linarith)
    have h4 : ρ ^ 2 ≤ ρ := by nlinarith
    have h5 : 0 ≤ (1 + √B) * B := by positivity
    nlinarith
  calc ‖formVelocity A s i y‖ ^ 10 = (‖formVelocity A s i y‖ ^ 2) ^ 5 := by ring
    _ ≤ (D * ρ) ^ 5 := pow_le_pow_left₀ (sq_nonneg _) h2 5
    _ = D ^ 5 * E := by rw [mul_pow, hρE]

/-- **Slow gradient lines have bounded derivatives** in some gauge, for moving perturbations. -/
theorem exists_jets_of_moving [ConnectedSpace M] (P : PerturbationFamily e) (N : ℕ → ℝ) (V : ℝ) :
    ∃ C : ℕ → List (Fin 3) → ℝ, ∀ η : ℝ → P.Element, ContDiff ℝ ∞ η →
      (∀ k t, ‖iteratedDeriv k η t‖ ≤ N k) → ∀ A : ℝ → Form M, IsSmoothPath A →
        (∀ t, InstantonFloer.Closed.IsConnection (A t)) → ∀ t,
          (∀ s ∈ Icc (t - 1 / 8) (t + 1 / 8), formVelocity A s = vectorField P (η s) (A s)) →
            (∀ s ∈ Icc (t - 1 / 8) (t + 1 / 8), ∀ i y, ‖formVelocity A s i y‖ ≤ V) →
              ∃ g ∈ InstantonFloer.Closed.gaugeGroup M, ∀ s ∈ Icc (t - 1 / 16) (t + 1 / 16),
                ∀ k w i y, ‖e.iteratedDeriv w (formVelocity^[k]
                  (fun r => gaugeTransform e.toFun g (A r)) s i) y‖ ≤ C k w := by
  have hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition ((fun _ _ : ℝ => e) p.1.1 p.1.2) p.2 a b := fun a b => by
    simp only [transition_self]
    exact contMDiff_const
  obtain ⟨C, hC⟩ := exists_components_jet_bound (e := e) (F := fun _ _ => e) hF
    (J := {0}) isCompact_singleton (R := 0) le_rfl (fun _ _ _ => rfl) P P
    (fun k => max (N k) 0) V (1 / 4) (δ := 1 / 16) (by norm_num)
  refine ⟨C, fun η hη hN A hA hA' t hflow hV => ?_⟩
  have hG : IsMovingGradient P P (fun k => max (N k) 0) fun t => P.gradient (η t) := by
    refine ⟨η, fun _ => 0, hη, contDiff_const, fun k t => ⟨(hN k t).trans (le_max_left _ _), ?_⟩,
      fun t B hB => ?_⟩
    · rw [iteratedDeriv_const]
      split_ifs <;> simp
    · rw [matForm_of_eq_one (cofactorField_self e)]
      exact (add_zero _).symm.trans (congrArg _ (gradient_zero_element P _).symm)
  obtain ⟨g, hg, hg'⟩ := hC 0 rfl _ hG A hA hA' (t - 1 / 8) (t + 1 / 8) (by linarith)
    (fun s hs => by
      rw [hflow s hs, componentsField, matForm_of_eq_one (transition_self e),
        matForm_of_eq_one (cofactorField_self e)]
      rfl) hV
  exact ⟨g, hg, fun s hs => hg' s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

end FurtherProofs.PropertyP
