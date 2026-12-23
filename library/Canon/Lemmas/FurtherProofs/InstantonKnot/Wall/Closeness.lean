/-
Anti-self-dual connections over almost equal areas are close to reducible connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.ClosedSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.CutLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.EnergyBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.NearWall

/-!
# Solutions near the wall are close to reducible connections

The product of a round sphere and a flat torus of almost the same area carries a bundle which is odd
on both factors.  The curvature of its anti-self-dual connections is almost constant, so no energy
concentrates at a point, and the connections converge as the areas become equal.

## Main result

* `FurtherProofs.InstantonKnot.exists_norm_gaugeTransform_sub_wallForm_le`: anti-self-dual
  connections over almost equal areas are close to reducible ones.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Metric Real Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace} {r : ℝ}

/-- The components of the curvature are bounded by those for a larger torus. -/
private theorem norm_curvature_le (hA : wallBundle.IsConnection A) (hr : 0 ≤ r) (i j : Fin 4)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) : ‖wallBundle.curvature A i j x‖ ≤
      √((wallBundle.stretch (wallStretch r)).energyDensity ((wallStretch r).components A) x) := by
  refine le_trans ?_ ((wallBundle.stretch (wallStretch r)).norm_curvature_le_sqrt _ i j x)
  have h (i : Fin 4) : 1 ≤ (![1, 1, exp r, exp r] : Fin 4 → ℝ) i := by
    fin_cases i <;> simp [hr]
  rw [curvature_wallStretch hA, norm_smul, Real.norm_eq_abs]
  exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_mul_of_one_le_of_one_le (h i) (h j)).trans
    (le_abs_self _))

/-- The density of the energy of a solution. -/
private theorem energyDensity_eq_of_equation (hA : wallBundle.IsConnection A)
    (h : wallBundle.theory.equation (wallStretch r) A = 0)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    (wallBundle.stretch (wallStretch r)).energyDensity ((wallStretch r).components A) x =
      2 * (‖wallBundle.curvature A 0 1 x‖ ^ 2 + exp r ^ 2 *
        (‖wallBundle.curvature A 0 2 x‖ ^ 2 + ‖wallBundle.curvature A 0 3 x‖ ^ 2)) := by
  obtain ⟨h1, h2, h3⟩ := (equation_wallStretch_eq_zero_iff hA).1 h x
  rw [add_eq_zero_iff_eq_neg] at h1 h2 h3
  simp only [QuaternionBundle.energyDensity, curvature_wallStretch hA, Fin.sum_univ_three]
  simp [h1, h2, h3, norm_smul, mul_pow]
  ring

/-- The energy of a solution on a set of small volume is small. -/
private theorem setLIntegral_energyDensity_le (hA : wallBundle.IsConnection A)
    (h : wallBundle.theory.equation (wallStretch r) A = 0)
    (V : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2)) :
    ∫⁻ x in V, ENNReal.ofReal ((wallBundle.stretch (wallStretch r)).energyDensity
      ((wallStretch r).components A) x) ∂(wallFrame.stretch (wallStretch r)).volume ≤
        4 * wallFrame.volume V + ENNReal.ofReal (4 * ((exp r ^ 2 - 1) * π ^ 2)) := by
  set q := fun x => (‖wallBundle.curvature A 0 1 x‖ - 1) ^ 2 + exp r ^ 2 *
      (‖wallBundle.curvature A 0 2 x‖ ^ 2 + ‖wallBundle.curvature A 0 3 x‖ ^ 2)
  have hq (x) : 0 ≤ q x := by positivity
  have h1 : (wallFrame.stretch (wallStretch r)).volume ≤ wallFrame.volume := by
    have h2 (x) : ((wallStretch r).toFun x).det = exp r * exp r := by
      show (Matrix.diagonal ![1, 1, exp r, exp r]).det = _
      simp [Matrix.det_diagonal, Fin.prod_univ_four]
    rw [(wallStretch r).volume_stretch]
    refine (withDensity_mono (g := 1) (.of_forall fun x => ?_)).trans_eq withDensity_one
    rw [h2]
    have h3 := one_le_exp (nonneg_of_equation hA h)
    exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le h3 h3))
  have h2 : ∫ x, 4 * q x ∂wallFrame.volume ≤ 4 * ((exp r ^ 2 - 1) * π ^ 2) := by
    rw [integral_const_mul]
    gcongr
    exact integral_sq_le_of_equation hA h
  have h3 : Integrable (fun x => 4 * q x) wallFrame.volume :=
    (integrable_sq_of_equation hA h).const_mul 4
  calc _ ≤ ∫⁻ x in V, (4 + ENNReal.ofReal (4 * q x)) ∂wallFrame.volume := by
        refine lintegral_mono' (Measure.restrict_mono subset_rfl h1) fun x => ?_
        rw [energyDensity_eq_of_equation hA h, ← ENNReal.ofReal_ofNat 4,
          ← ENNReal.ofReal_add (by simp) (by have := hq x; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [q]
        nlinarith [sq_nonneg (‖wallBundle.curvature A 0 1 x‖ - 2), mul_nonneg (sq_nonneg (exp r))
          (add_nonneg (sq_nonneg ‖wallBundle.curvature A 0 2 x‖)
            (sq_nonneg ‖wallBundle.curvature A 0 3 x‖))]
    _ ≤ _ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const]
        gcongr
        refine (setLIntegral_le_lintegral _ _).trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal h3
          (.of_forall fun x => by have := hq x; positivity)]
        exact ENNReal.ofReal_le_ofReal h2

/-- **The curvature of the solutions near the wall is bounded.** -/
private theorem exists_norm_curvature_le : ∃ K : ℝ, ∃ δ > 0, ∀ r < δ,
    ∀ A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace,
      wallBundle.IsConnection A → wallBundle.theory.equation (wallStretch r) A = 0 →
        ∀ i j x, ‖wallBundle.curvature A i j x‖ ≤ K := by
  obtain ⟨ε, hε, h1⟩ := isSmoothFamily_wallStretch.exists_energyDensity_le wallBundle isCompact_univ
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨δ, hδ, h2⟩ : ∃ δ > 0, ∀ r, 0 ≤ r → r < δ →
      r ≤ 1 ∧ 4 * ((exp r ^ 2 - 1) * π ^ 2) ≤ ε / 2 := by
    have h2 : ContinuousAt (fun r : ℝ => 4 * ((exp r ^ 2 - 1) * π ^ 2)) 0 := by fun_prop
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1
      ((eventually_le_nhds one_pos).and (h2.eventually_le_const (u := ε / 2) (by simp [hε])))
    exact ⟨δ, hδ, fun r h0 hr => h3 (by rwa [dist_zero_right, norm_of_nonneg h0])⟩
  have h3 (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) : ∃ V ∈ 𝓝 x, ∃ K, ∀ r < δ,
      ∀ A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace,
        wallBundle.IsConnection A → wallBundle.theory.equation (wallStretch r) A = 0 →
          ∀ y ∈ V, ∀ i j, ‖wallBundle.curvature A i j y‖ ≤ K := by
    obtain ⟨V, hV, hε'⟩ :=
      wallFrame.exists_volume_le x (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 8))
    obtain ⟨V', hV', N, h4⟩ := h1 x (mem_univ x) V hV
    refine ⟨V', hV', √N, fun r hr A hA h y hy i j => ?_⟩
    have h0 := nonneg_of_equation hA h
    refine (norm_curvature_le hA h0 i j y).trans (sqrt_le_sqrt
      (h4 r ⟨h0, (h2 r h0 hr).1⟩ A hA (fun y _ i => ?_) ?_ y hy))
    · exact congrArg (fun v : FormSpace => v i.succ) (congrFun h y)
    · refine (setLIntegral_energyDensity_le hA h V).trans ?_
      refine (add_le_add (mul_le_mul_right hε' 4)
        (ENNReal.ofReal_le_ofReal (h2 r h0 hr).2)).trans_eq ?_
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by simp),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
  choose V hV K hK using h3
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover V fun x _ => hV x
  refine ⟨∑ x ∈ t, |K x|, δ, hδ, fun r hr A hA h i j x => ?_⟩
  obtain ⟨y, hy, hx⟩ := mem_iUnion₂.1 (ht.2 (mem_univ x))
  exact (hK y r hr A hA h x hx i j).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun x => |K x|) (fun _ _ => abs_nonneg _) hy))

/-- **Anti-self-dual connections over almost equal areas** are close to reducible ones. -/
theorem exists_norm_gaugeTransform_sub_wallForm_le {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ r < δ,
    ∀ A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace,
      wallBundle.IsConnection A → wallBundle.theory.equation (wallStretch r) A = 0 →
      ∃ θ, ∃ g ∈ wallBundle.gaugeGroup,
        ∀ x, ‖wallBundle.gaugeTransform g A x - wallForm θ x‖ ≤ ε := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank]
      simp) _ zero_le_one)
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  obtain ⟨K, δ, hδ, hK⟩ := exists_norm_curvature_le
  by_contra! h
  have hpos (n : ℕ) : 0 < δ / (n + 1) := by positivity
  choose r hr A hA h1 h2 using fun n : ℕ => h (δ / (n + 1)) (hpos n)
  have h0 (n : ℕ) : 0 ≤ r n := nonneg_of_equation (hA n) (h1 n)
  have hr0 : Tendsto r atTop (𝓝 0) := squeeze_zero h0 (fun n => (hr n).le) (by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ)
  have hK' (n : ℕ) (i j) (x) : ‖wallBundle.curvature (A n) i j x‖ ≤ K :=
    hK (r n) ((hr n).trans_le (div_le_self hδ.le (by simp))) (A n) (hA n) (h1 n) i j x
  have h3 (ε' : ℝ) (hε' : 0 < ε') : ∀ᶠ n in (Ultrafilter.of atTop : Ultrafilter ℕ), ∀ i x,
      ‖wallBundle.selfDualCurvature (A n) i x‖ ≤ ε' := by
    have h4 : ContinuousAt (fun r : ℝ => (exp r ^ 2 - 1) * K) 0 := by fun_prop
    have h5 := (h4.tendsto.comp hr0).eventually_le_const (u := ε') (by simpa)
    refine (h5.filter_mono (Ultrafilter.of_le _)).mono fun n hn i x => ?_
    obtain ⟨h6, h7, h8⟩ := (equation_wallStretch_eq_zero_iff (hA n)).1 (h1 n) x
    have h9 : 0 ≤ exp (r n) ^ 2 - 1 := sub_nonneg.2 (one_le_pow₀ (one_le_exp (h0 n)))
    fin_cases i
    · have h10 : wallBundle.selfDualCurvature (A n) 0 x =
          -((exp (r n) ^ 2 - 1) • wallBundle.curvature (A n) 2 3 x) := by
        rw [add_eq_zero_iff_eq_neg] at h6
        show wallBundle.curvature (A n) 0 1 x + wallBundle.curvature (A n) 2 3 x = _
        rw [h6]
        module
      show ‖wallBundle.selfDualCurvature (A n) 0 x‖ ≤ ε'
      rw [h10, norm_neg, norm_smul, norm_of_nonneg h9]
      exact (mul_le_mul_of_nonneg_left (hK' n 2 3 x) h9).trans hn
    · exact (norm_eq_zero.2 h7).trans_le hε'.le
    · exact (norm_eq_zero.2 h8).trans_le hε'.le
  obtain ⟨B, hB, h4⟩ := wallBundle.exists_isSolution_of_curvature_le hA (.of_forall hK') h3
  obtain ⟨θ, u, hu, hθ⟩ := exists_isGaugeEquivalent_of_isSolution hB
  obtain ⟨n, g, hg, h5⟩ := (h4 ε hε).exists
  obtain ⟨x, hx⟩ := h2 n θ (g * u) (mul_mem hg hu)
  refine hx.not_ge ?_
  rw [QuaternionBundle.gaugeTransform_mul hg hu, ← hθ,
    QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hu.2 x)]
  exact h5 x

end FurtherProofs.InstantonKnot
