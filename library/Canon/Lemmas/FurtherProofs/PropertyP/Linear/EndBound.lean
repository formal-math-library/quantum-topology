/-
The deformation operator of a connection with small curvature is bounded below on torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndSection

/-!
# Lower bounds on torus ends

## Main results

* `FurtherProofs.PropertyP.TorusEnd.setIntegral_region_eq`: integrals over an end as integrals of
  means over the slices.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP.TorusEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} (Φ : TorusEnd e G) {t₀ t₁ : ℝ}
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]

/-- **Integrals over an end** are integrals of means over the slices. -/
theorem setIntegral_region_eq (he : IsLocalFrameOn I E ∞ e univ) {f : M → ℝ} (hf : Continuous f)
    (h0 : 0 < t₀) (h01 : t₀ ≤ t₁)
    (hf0 : ∀ t x, 0 < t → t ∉ Ioc t₀ t₁ → f (Φ.toFun (t, x)) = 0) :
    ∫ x in Φ.region, f x ∂frameVolume e =
      (∏ i, Φ.length i) * ∫ t in t₀..t₁, sliceMean Φ.length (fun y => f (Φ.coord y)) t := by
  have hc : ContinuousOn (fun p => f (Φ.toFun p)) {p | 0 < p.1} :=
    hf.comp_continuousOn Φ.contMDiffOn_toFun.continuousOn
  have hS : Ioc t₀ t₁ ×ˢ univ.pi (fun _ : Fin 3 => Ico (0 : ℝ) 1) ⊆ endCube :=
    prod_mono (fun t ht => h0.trans ht.1) subset_rfl
  have hi : IntegrableOn (fun p => f (Φ.toFun p))
      (Ioc t₀ t₁ ×ˢ univ.pi (fun _ : Fin 3 => Ico (0 : ℝ) 1)) := by
    refine ((hc.mono ?_).integrableOn_compact (isCompact_Icc.prod isCompact_Icc) :
      IntegrableOn _ (Icc t₀ t₁ ×ˢ Icc (0 : Fin 3 → ℝ) 1)).mono_set
        (prod_mono Ioc_subset_Icc_self ?_)
    · rintro p ⟨hp, -⟩
      exact h0.trans_le hp.1
    · rw [← pi_univ_Icc]
      exact pi_mono fun i _ => Ico_subset_Icc_self
  have h2 : ∫ p in endCube, f (Φ.toFun p) =
      ∫ p in Ioc t₀ t₁ ×ˢ univ.pi (fun _ : Fin 3 => Ico (0 : ℝ) 1), f (Φ.toFun p) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_endCube hS fun p hp =>
      hf0 p.1 p.2 hp.1.1 fun h => hp.2 ⟨h, hp.1.2⟩
  rw [Φ.setIntegral_region he hf.aestronglyMeasurable, smul_eq_mul, h2, Measure.volume_eq_prod,
    setIntegral_prod _ hi, intervalIntegral.integral_of_le h01]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  have h1 (y : Fin 3 → ℝ) : Φ.coord (torusPoint Φ.length (t, y)) = Φ.toFun (t, y) := by
    rw [coord, torusCoord_torusPoint Φ.length_pos]
  simp only [sliceMean, h1]
  refine setIntegral_congr_set ?_
  exact (Measure.univ_pi_Ico_ae_eq_Icc (f := fun _ => 0) (g := fun _ => 1)).trans
    (Measure.univ_pi_Ioc_ae_eq_Icc (f := fun _ => 0) (g := fun _ => 1)).symm

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

variable {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]} {g h : G} {L m R : ℝ}
  [BoundarylessManifold I M]

/-- **A connection with small curvature** on the end in flat coordinates. -/
theorem isAlmostFlat_form (ht : IsTwist e q) (hA : IsConnection I q A)
    (hgh : q g * q h = -(q h * q g)) (hR : 0 ≤ R)
    (hm : ∀ t x, R < t → ∀ i j, ‖curvature he A i j (Φ.toFun (t, x))‖ ≤ m) :
    IsAlmostFlat Φ.length ![Φ.step g, Φ.step h] ![q g, q h] (Ioi R) (4 * m) (Φ.form he A) where
  isOpen := isOpen_Ioi
  length_pos := Φ.length_pos
  ne_zero k := by
    fin_cases k
    · exact Φ.step_ne_zero ht hgh
    · exact Φ.step_ne_zero ht (neg_eq_iff_eq_neg.1 hgh.symm)
  contDiffOn i := (Φ.contDiffOn_form (fun i => (hA i).1) i).mono fun _ hx => hR.trans_lt hx
  re_eq_zero i x _ := Φ.re_form (fun i => (hA i).2.1) i x
  isTwistedPair := Φ.isTwistedPair_form ht hA (fun _ hx => hR.trans_lt hx) hgh
  isSlicePeriodic := Φ.isSlicePeriodic_form fun _ hx => hR.trans_lt hx
  norm_curv_le i j x hx := by
    have hm' := hm (x 0) (torusCoord Φ.length x).2 hx
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm' 0 0)
    rw [Φ.curv_form (fun i => (hA i).1) (hR.trans_lt hx)]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h1 := sum_norm_rotated_sq (Matrix.mem_specialOrthogonalGroup_iff.1
      (Φ.turn_mem (torusCoord Φ.length x).2)).1 fun k l => curvature he A k l (Φ.coord x)
    refine ((Finset.single_le_sum (f := fun j => ‖rotated (Φ.turn (torusCoord Φ.length x).2)
      (fun k l => curvature he A k l (Φ.coord x)) i j‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖rotated
        (Φ.turn (torusCoord Φ.length x).2) (fun k l => curvature he A k l (Φ.coord x)) i j‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ i))).trans (h1.trans_le ?_)
    refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hm' k l) 2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- **The lower bound on an end**, for a section `v` whose norm is that of the function `w`, and on
which an operator of Dirac type has the norm of the function `D`. -/
theorem setIntegral_region_le {γ : Fin 4 → FormSpace →L[ℝ] FormSpace} (hγ : IsDiracSymbol γ)
    (hc : ∀ (T : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) k p, γ k (mapForm T p) = mapForm T (γ k p))
    (ht : IsTwist e q) (hA : IsConnection I q A) (hgh : q g * q h = -(q h * q g)) (hR : 0 ≤ R)
    (hm : ∀ t x, R < t → ∀ i j, ‖curvature he A i j (Φ.toFun (t, x))‖ ≤ m)
    (hL : ∀ k, ∑ j, |(![Φ.step g, Φ.step h] : Fin 2 → Space 4) k j| ≤ L)
    (hLm : 512 * (L * (L * m)) ≤ 1) {v : Space 4 → FormSpace}
    (hv : IsTwistedSection Φ.length ![Φ.step g, Φ.step h] ![q g, q h] (Ioi R) v)
    {w D : M → FormSpace} (hw : Continuous w) (hD : Continuous D)
    (hvw : ∀ y : Space 4, 0 < y 0 → ‖v y‖ = ‖w (Φ.coord y)‖)
    (hvD : ∀ y : Space 4, 0 < y 0 →
      ‖covDirac coefficientBracket (formConnection (Φ.form he A)) γ v y‖ = ‖D (Φ.coord y)‖)
    (h0 : R < t₀) (h01 : t₀ ≤ t₁)
    (hw0 : ∀ t x, 0 < t → t ∉ Ioo t₀ t₁ → w (Φ.toFun (t, x)) = 0 ∧ D (Φ.toFun (t, x)) = 0) :
    ∫ x in Φ.region, ‖w x‖ ^ 2 ∂frameVolume e ≤
      8 * L ^ 2 * ∫ x in Φ.region, ‖D x‖ ^ 2 ∂frameVolume e := by
  have h1 := (Φ.isAlmostFlat_form ht hA hgh hR hm).integral_sliceMean_le hv hγ hc hL (by linarith)
    h01 (fun t ht => h0.trans_le ht.1) fun x hx => by
      have hx0 : 0 < x 0 := by rcases hx with hx | hx <;> linarith
      rw [← norm_eq_zero, hvw x hx0, norm_eq_zero]
      exact (hw0 (x 0) (torusCoord Φ.length x).2 hx0 fun h2 => by
        rcases hx with hx | hx <;> linarith [h2.1, h2.2]).1
  have h2 {f g : Space 4 → ℝ} (hfg : ∀ y : Space 4, 0 < y 0 → f y = g y) :
      ∫ t in t₀..t₁, sliceMean Φ.length f t = ∫ t in t₀..t₁, sliceMean Φ.length g t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h01] at ht
    simp only [sliceMean]
    congr 1
    funext y
    refine hfg _ ?_
    rw [torusPoint_apply_zero]
    linarith [ht.1]
  have h3 {f : M → FormSpace} (hf : Continuous f)
      (hf0 : ∀ t x, 0 < t → t ∉ Ioo t₀ t₁ → f (Φ.toFun (t, x)) = 0) :
      ∫ x in Φ.region, ‖f x‖ ^ 2 ∂frameVolume e = (∏ i, Φ.length i) *
        ∫ t in t₀..t₁, sliceMean Φ.length (fun y => ‖f (Φ.coord y)‖ ^ 2) t :=
    Φ.setIntegral_region_eq he (f := fun x => ‖f x‖ ^ 2) (hf.norm.pow 2) (hR.trans_lt h0) h01
      fun t x ht ht' => by simp [hf0 t x ht fun h4 => ht' (Ioo_subset_Ioc_self h4)]
  rw [h3 hw fun t x ht ht' => (hw0 t x ht ht').1, h3 hD fun t x ht ht' => (hw0 t x ht ht').2,
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => (Φ.length_pos i).le)
  rw [h2 fun y hy => by rw [← hvw y hy], h2 (f := fun y => ‖D (Φ.coord y)‖ ^ 2) fun y hy => by
    rw [← hvD y hy]]
  exact h1

end FurtherProofs.PropertyP.TorusEnd
