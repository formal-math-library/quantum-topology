/-
Gradient lines which tend to non-degenerate critical connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LineSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Decay
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FiniteEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Basic

/-!
# Gradient lines with non-degenerate limits

Let a gradient line of the perturbed Chern-Simons function over a closed orbifold tend uniformly to
a non-degenerate connection in one direction.  Then it approaches this connection exponentially with
all its derivatives.  For a bounded gradient line has finite energy, so it is slow at late times,
and near a non-degenerate connection the extended Hessian is bounded below, so its velocity decays.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsFlowLine.exists_velocity_le_exp`: the velocity.
* `FurtherProofs.Orbifold.SliceTerm.IsFlowLine.expDecays_sub`: the difference with the limit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.InstantonKnot (ExpDecays norm_pathForm pathForm pathVelocity tendsto_mul_exp)

noncomputable section

namespace FurtherProofs.Orbifold

open intervalIntegral in
/-- If the integral of `f` is bounded by a constant and a multiple of the root of `f`, then it is
bounded, for otherwise it would be infinite after a finite time. -/
private theorem integral_le_of_forall_le {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t)
    {c D r : ℝ} (hc : 0 < c) (hD : 0 < D)
    (h : ∀ s, r ≤ s → ∀ l > 0, ∫ t in r..s, f t ≤ c + D * (l + f s / l)) {s : ℝ} (hs : r ≤ s) :
    ∫ t in r..s, f t ≤ 2 * c := by
  by_contra! hG
  set g : ℝ → ℝ := fun s => ∫ t in r..s, f t
  have hg' (t : ℝ) : HasDerivAt g (f t) t :=
    integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hg0 {t : ℝ} (ht : s ≤ t) : 2 * c < g t :=
    hG.trans_le (monotone_of_hasDerivAt_nonneg hg' hf0 ht)
  set κ := (16 * D ^ 2)⁻¹
  have hκ : 0 < κ := by positivity
  have hle {t : ℝ} (ht : s ≤ t) : κ * g t ^ 2 ≤ f t := by
    have h0 := hg0 ht
    have h0' : 0 < g t := by linarith
    have h1 : g t ≤ _ := h t (hs.trans ht) (g t / (4 * D)) (by positivity)
    have h2 : D * (g t / (4 * D) + f t / (g t / (4 * D))) = g t / 4 + 4 * D ^ 2 * f t / g t := by
      field_simp
    rw [h2] at h1
    have h3 : g t / 4 ≤ 4 * D ^ 2 * f t / g t := by linarith
    rw [le_div_iff₀ h0'] at h3
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  obtain ⟨T, hT, hT'⟩ : ∃ T, s ≤ T ∧ (g s)⁻¹ ≤ κ * (T - s) :=
    ⟨s + κ⁻¹ * (g s)⁻¹, by
      have := hg0 le_rfl
      have : 0 < (g s)⁻¹ := inv_pos.2 (by linarith)
      exact le_add_of_nonneg_right (by positivity), by
      rw [add_sub_cancel_left, mul_inv_cancel_left₀ hκ.ne']⟩
  have h1 := (convex_Icc s T).mul_sub_le_image_sub_of_le_deriv (f := fun t => -(g t)⁻¹) (C := κ)
    (fun t ht => ((hg' t).continuousAt.inv₀ (by linarith [hg0 ht.1])).neg.continuousWithinAt)
    (fun t ht => ((hg' t).inv (by linarith [hg0 (interior_subset ht).1])).neg
      |>.differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have h2 := hg0 (interior_subset ht).1
      refine le_of_le_of_eq ?_ ((hg' t).inv (by linarith)).neg.deriv.symm
      rw [neg_div, neg_neg, le_div_iff₀ (by nlinarith)]
      exact hle (interior_subset ht).1) s ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩ hT
  have h2 : 0 < (g T)⁻¹ := inv_pos.2 (by linarith [hg0 hT])
  linarith

/-- The integrals of an integrable function over short intervals are small far out. -/
private theorem exists_integral_le {f : ℝ → ℝ} {r : ℝ} (hf : IntegrableOn f (Ici r))
    (hf0 : ∀ t, 0 ≤ f t) {η : ℝ} (hη : 0 < η) :
    ∃ R, ∀ t, R ≤ t → ∫ s in Ioo (t - 1) (t + 1), f s ≤ η := by
  have h1 := tendsto_setIntegral_of_antitone (μ := volume) (f := f)
    (s := fun R : ℝ => Ici (max r R)) (fun R => measurableSet_Ici)
    (fun R R' h => Ici_subset_Ici.2 (max_le_max_left r h)) ⟨r, by rwa [max_self]⟩
  have h2 : ⋂ R : ℝ, Ici (max r R) = ∅ := eq_empty_of_forall_notMem fun t ht =>
    (lt_add_one t).not_ge ((le_max_right _ _).trans (mem_iInter.1 ht (t + 1)))
  rw [h2, setIntegral_empty] at h1
  obtain ⟨R, hR⟩ := (h1.eventually_le_const hη).exists
  refine ⟨max r R + 1, fun t ht => (setIntegral_mono_set
    (hf.mono_set (Ici_subset_Ici.2 (le_max_left r R))) (.of_forall hf0)
    (.of_forall fun s hs => ?_)).trans hR⟩
  exact show max r R ≤ s by linarith [hs.1]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  [CompactSpace N] [T2Space N] {S : SliceTerm F} {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace SliceTerm

/-- The extended Hessian is bounded below near a non-degenerate connection. -/
private theorem exists_gap_near (hX : F.IsConnection X) (h0 : ∀ u, S.hessian hX u = 0 → u = 0) :
    ∃ c > 0, ∃ η > 0, ∀ B (hB : F.IsConnection B), (∀ x, ‖B x - X x‖ ≤ η) →
      ∀ u, c * ‖u‖ ≤ ‖S.hessian hB u‖ := by
  obtain ⟨-, c, hc, hgap⟩ := (S.solvableOperator_hessian hX).exists_gap h0
  obtain ⟨C, hC, hsub⟩ := S.exists_norm_hessian_sub_le
  refine ⟨c / 2, half_pos hc, c / 2 / C, by positivity, fun B hB h u => ?_⟩
  have h1 := hgap u
  have h2 := hsub B X hB hX _ h u
  rw [mul_div_cancel₀ _ hC.ne'] at h2
  have h3 := norm_sub_norm_le (S.hessian hX u) (S.hessian hB u)
  rw [norm_sub_rev] at h3
  linarith

namespace IsFlowLine

variable {ε r : ℝ}

omit [CompactSpace N] [T2Space N] in
/-- Gradient lines are solutions on the cylinder. -/
private theorem isSolutionOn_pathForm {s : Set ℝ} (h : S.IsFlowLine s A) :
    S.IsSolutionOn s (pathForm A) where
  isConnection := h.isConnectionPath.isConnection_pathForm
  selfDualCurvature_add t ht y i := by
    rw [QuaternionBundle.selfDualCurvature, PropertyP.selfDual,
      h.isConnectionPath.curvature_pathForm_zero, h.velocity_eq ht, F.curvature_cylinder_succ
        (h.isConnectionPath.isConnection_pathForm.1.isDiffAt _), add_assoc]
    exact neg_add_cancel (S.gradient (A t) y i)

/-- **The energy of a bounded gradient line** is finite. -/
private theorem integrableOn_sliceEnergy (h : S.IsFlowLine {t | r ≤ ε * t} A) (hε : ε * ε = 1)
    (hX : F.IsConnection X) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t, r ≤ ε * t → ∀ x, ‖A t x - X x‖ ≤ C) :
    IntegrableOn (fun t => F.sliceEnergy (pathForm A) (ε * t)) (Ici r) := by
  have hA := h.isSolutionOn_pathForm
  obtain ⟨K, hK0, hK⟩ := hX.exists_energyDensity_pathForm_le
  set V := T.volume.real univ
  have hV : 0 ≤ V := measureReal_nonneg
  have hc := hA.isConnection.continuous_sliceEnergy.comp (continuous_const_mul ε)
  have h0 (t : ℝ) : 0 ≤ F.sliceEnergy (pathForm A) t := F.sliceEnergy_nonneg _ t
  have hAX (t : ℝ) (ht : r ≤ ε * t) (y : N) :
      ‖pathForm A (t, y) - pathForm (fun _ => X) (t, y)‖ ≤ C := by
    refine (congrArg norm (?_ : _ = pathForm (fun t => A t - X) (t, y))).trans_le
      ((norm_pathForm _ _).trans_le (hC t ht y))
    exact PiLp.ext (Fin.cases (sub_zero (0 : ℍ[ℝ])) fun i => rfl)
  have hεε (t : ℝ) : ε * (ε * t) = t := by rw [← mul_assoc, hε, one_mul]
  -- the flux through a slice
  set Φ : ℝ → ℝ := fun t =>
    |∫ y, F.cylinder.transgression (pathForm fun _ => X) (pathForm A) (t, y) 0 ∂T.volume|
  have hΦ (t : ℝ) (ht : r ≤ ε * t) (l : ℝ) (hl : 0 < l) : Φ t ≤
      V * (3 * (C * (K + 2 * S.bound) + C ^ 3)) +
        3 * (l * (V * C ^ 2) + F.sliceEnergy (pathForm A) t / l) := by
    refine (S.abs_integral_transgression_le hA.isConnection hX hl (fun y => (hK (t, y)).2)
      (hAX t ht) (hA.selfDualCurvature_add t ht)).trans ?_
    gcongr
    · refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le_const (C := C ^ 2)
        (.of_forall fun y => ?_)).trans_eq (mul_comm _ _))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hAX t ht y) 2
    · exact le_rfl
  have key (s : ℝ) (hs : r ≤ s) : ∫ t in r..s, F.sliceEnergy (pathForm A) (ε * t) ≤
      Φ (ε * r) + Φ (ε * s) + 2 * S.bound := by
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · simp only [one_mul]
      exact (hA.mono fun t ht => by simpa using ht.1).integral_sliceEnergy_le hX hs
    · simp only [neg_one_mul, intervalIntegral.integral_comp_neg]
      refine ((hA.mono fun t ht => ?_).integral_sliceEnergy_le hX (neg_le_neg hs)).trans_eq ?_
      · simpa using le_neg.1 ht.2
      · rw [add_comm |_| |_|]
  set c := Φ (ε * r) + 2 * S.bound + V * (3 * (C * (K + 2 * S.bound) + C ^ 3)) + 1
  have hcpos : 0 < c := by positivity
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (2 * c) r (l := atTop) (b := id)
    (fun s => (hc.integrableOn_Icc (a := r) (b := s)).mono_set Ioc_subset_Icc_self) tendsto_id ?_
  filter_upwards [eventually_ge_atTop r] with s hs
  simp only [Real.norm_of_nonneg (h0 _), id_eq]
  refine integral_le_of_forall_le hc (fun t => h0 (ε * t)) hcpos (D := 3 * (V * C ^ 2) + 3)
    (by positivity) (fun s hs l hl => (key s hs).trans ?_) hs
  have h1 := hΦ (ε * s) (by rwa [hεε]) l hl
  have h2 : 0 ≤ F.sliceEnergy (pathForm A) (ε * s) / l := div_nonneg (h0 _) hl.le
  have h3 : 0 ≤ V * C ^ 2 := by positivity
  have h4 := mul_nonneg h3 h2
  simp only [Function.comp_apply]
  nlinarith

/-- **The velocity of a gradient line with a non-degenerate limit** decays exponentially. -/
theorem exists_velocity_le_exp (h : S.IsFlowLine {t | r < ε * t} A) (hε : ε * ε = 1)
    (hX : F.IsConnection X) (h0 : ∀ u, S.hessian hX u = 0 → u = 0)
    (hAX : ∀ η > 0, ∃ R, ∀ t, R ≤ ε * t → ∀ x, ‖A t x - X x‖ ≤ η) :
    ∃ δ > 0, ∃ R C, ∀ t, R ≤ ε * t → ∀ x,
      ‖pathVelocity A t x‖ ≤ C * Real.exp (-δ * (ε * t)) := by
  obtain ⟨c, hc, η₀, hη₀, hgap⟩ := exists_gap_near hX h0
  obtain ⟨R₁, hR₁⟩ := hAX η₀ hη₀
  set r₁ := max (r + 1) R₁
  have hr₁ : {t | r₁ ≤ ε * t} ⊆ {t | r < ε * t} := fun t (ht : r₁ ≤ ε * t) =>
    (lt_add_one r).trans_le ((le_max_left _ _).trans ht)
  obtain ⟨η, hη, C, hC, hslow⟩ := S.exists_velocity_le
  obtain ⟨K, hK0, hK⟩ := S.exists_norm_hessian_sub_le
  have hεε (t : ℝ) : ε * (ε * t) = t := by rw [← mul_assoc, hε, one_mul]
  have h1 := (h.mono hr₁).integrableOn_sliceEnergy hε hX hη₀.le
    fun t ht => hR₁ t ((le_max_right _ _).trans ht)
  have hE {t : ℝ} (ht : r < ε * t) :
      F.sliceEnergy (pathForm A) t = ∫ x, ‖S.gradient (A t) x‖ ^ 2 ∂T.volume :=
    h.isSolutionOn_pathForm.sliceEnergy_eq ht
  have hmp : MeasurePreserving fun t : ℝ => ε * t := by
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · simp only [one_mul]
      exact .id _
    · simpa using Measure.measurePreserving_neg (volume : Measure ℝ)
  have hem : MeasurableEmbedding fun t : ℝ => ε * t :=
    (Homeomorph.mulLeft₀ ε (left_ne_zero_of_mul_eq_one hε)).measurableEmbedding
  have hpre (t : ℝ) : (fun s => ε * s) ⁻¹' Ioo (t - 1) (t + 1) = Ioo (ε * t - 1) (ε * t + 1) := by
    ext s
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · simp
    · simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hnear {s t : ℝ} (hs : s ∈ Ioo (t - 1) (t + 1)) : ε * t - 1 < ε * s := by
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> linarith [hs.1, hs.2]
  -- the line is slow at late times
  set e := min η (3 * c ^ 2 / (2 * (K * C)))
  have he : 0 < e := by positivity
  obtain ⟨R₀, hR₀⟩ := exists_integral_le h1 (fun t => F.sliceEnergy_nonneg _ (ε * t))
    (sq_pos_of_pos he)
  set R := max (r₁ + 1) R₀
  have hR : r₁ + 1 ≤ R := le_max_left _ _
  have hrR : r + 2 ≤ R := by linarith [le_max_left (r + 1) R₁]
  have hv (t : ℝ) (ht : R ≤ ε * t) (x : N) : ‖S.gradient (A t) x‖ ≤ C * e := by
    refine hslow A t e (h.mono fun s hs => ?_) he.le (min_le_left _ _) ?_ t (by simp) x
    · exact show r < ε * s by linarith [hnear hs]
    · refine le_of_eq_of_le ?_ (hR₀ (ε * t) ((le_max_right _ _).trans ht))
      rw [← hpre, hmp.setIntegral_preimage_emb hem (F.sliceEnergy (pathForm A))]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs => (hE (by linarith [hnear hs])).symm
  set M := √(T.volume.real univ) * (C * e)
  have hM (t : ℝ) (ht : R ≤ ε * t) : ‖h.velocityPath t‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (SmoothSection.norm_le _ (by positivity) fun x => by
      rw [h.norm_velocityPath_apply, h.velocity_eq (by exact show r < ε * t by linarith), norm_neg]
      exact hv t ht x) 2
  -- the decay in the mean
  have hKm : 2 * (K * (C * e)) ≤ 3 * c ^ 2 := by
    have h1 : e * (2 * (K * C)) ≤ 3 * c ^ 2 :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  have hgap' (t : ℝ) (ht : R ≤ ε * t) (u : SmoothSection F.imaginaryPairs) :
      c * ‖u‖ ≤ ‖S.hessian (h.isConnectionPath.isConnection t) u‖ :=
    hgap _ _ (hR₁ t ((le_max_right (r + 1) R₁).trans (by linarith))) u
  have hdecay (t : ℝ) (ht : R ≤ ε * t) :
      ‖h.velocityPath t‖ ^ 2 ≤ M ^ 2 * Real.exp (-c * (ε * t - R)) := by
    have h1 (b : ℝ) (hb : ε * t ≤ b) : ‖h.velocityPath t‖ ^ 2 ≤
        M ^ 2 * Real.exp (-c * (ε * t - R)) + M ^ 2 * Real.exp (-c * (b - ε * t)) := by
      have h2 := mul_le_mul_of_nonneg_right (hM (ε * R) (hεε R).ge)
        (Real.exp_pos (-c * (ε * t - R))).le
      have h3 := mul_le_mul_of_nonneg_right (hM (ε * b) ((ht.trans hb).trans_eq (hεε b).symm))
        (Real.exp_pos (-c * (b - ε * t))).le
      rcases mul_self_eq_one_iff.1 hε with rfl | rfl
      · simp only [one_mul] at *
        exact (h.sq_norm_velocityPath_le hc hKm (fun s hs => show r < 1 * s by linarith [hs.1]) hK
          (fun s hs x => hv s hs.1.le x) (fun s hs => hgap' s hs.1.le) ⟨ht, hb⟩).trans
            (add_le_add h2 h3)
      · simp only [neg_one_mul] at *
        refine (h.sq_norm_velocityPath_le (a := -b) (b := -R) hc hKm
          (fun s hs => show r < -1 * s by linarith [hs.2]) hK
          (fun s hs x => hv s (by linarith [hs.2]) x)
          (fun s hs => hgap' s (by linarith [hs.2])) ⟨by linarith, by linarith⟩).trans ?_
        rw [add_comm]
        refine (add_le_add (le_of_eq_of_le ?_ h2) (le_of_eq_of_le ?_ h3)) <;> ring_nf
    refine ge_of_tendsto ?_ ((eventually_ge_atTop (ε * t)).mono h1)
    have h2 : Tendsto (fun b => -c * (b - ε * t)) atTop atBot :=
      (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop_of_neg (neg_neg_of_pos hc)
    simpa using ((Real.tendsto_exp_atBot.comp h2).const_mul (M ^ 2)).const_add _
  -- the decay at each point
  set D := 2 * M * Real.exp (c / 2 * (R + 1))
  have hD (t : ℝ) : (D * Real.exp (-(c / 2) * (ε * t))) ^ 2 =
      4 * M ^ 2 * Real.exp (-c * (ε * t - 1 - R)) := by
    have h2 : Real.exp (-c * (ε * t - 1 - R)) =
        (Real.exp (c / 2 * (R + 1)) * Real.exp (-(c / 2) * (ε * t))) ^ 2 := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h2]
    ring
  have h2 : Tendsto (fun s => D * Real.exp (-(c / 2) * s)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -(c / 2) < 0))).const_mul D
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 (h2.eventually_le_const hη)
  refine ⟨c / 2, half_pos hc, max R₂ (R + 1), C * D, fun t ht x => ?_⟩
  have ht' : R + 1 ≤ ε * t := (le_max_right _ _).trans ht
  rw [h.velocity_eq (show r < ε * t by linarith), norm_neg, mul_assoc]
  refine hslow A t _ (h.mono fun s hs => ?_) (by positivity) (hR₂ _ ((le_max_left _ _).trans ht))
    ?_ t (by simp) x
  · exact show r < ε * s by linarith [hnear hs]
  rw [hD]
  have h3 (s : ℝ) (hs : s ∈ Ioo (t - 1) (t + 1)) :
      ‖∫ x, ‖S.gradient (A s) x‖ ^ 2 ∂T.volume‖ ≤ M ^ 2 * Real.exp (-c * (ε * t - 1 - R)) := by
    have h4 := hnear hs
    rw [Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg _),
      h.integral_sq_gradient_eq (show r < ε * s by linarith)]
    refine (hdecay s (by linarith)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (sq_nonneg M))
    linarith [mul_pos hc (sub_pos.2 h4)]
  refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top
    h3).trans ?_)
  rw [Real.volume_real_Ioo_of_le (by linarith)]
  have h4 : 0 ≤ M ^ 2 * Real.exp (-c * (ε * t - 1 - R)) := by positivity
  linarith

/-- **Gradient lines with a non-degenerate limit** approach it exponentially, with all their
derivatives. -/
theorem expDecays_sub (hE : finrank ℝ E = 3) (h : S.IsFlowLine {t | r < ε * t} A) (hε : ε * ε = 1)
    (hX : F.IsConnection X) (h0 : ∀ u, S.hessian hX u = 0 → u = 0)
    (hAX : ∀ η > 0, ∃ R, ∀ t, R ≤ ε * t → ∀ x, ‖A t x - X x‖ ≤ η) :
    ∃ δ > 0, ∀ m, ExpDecays δ fun s => ⨆ x, F.forms.cylinder.orderSize m
      (fun p => A p.1 p.2 - X p.2) (ε * s, x) := by
  have hεε (t : ℝ) : ε * (ε * t) = t := by rw [← mul_assoc, hε, one_mul]
  obtain ⟨δ, hδ, R, C, hC⟩ := h.exists_velocity_le_exp hε hX h0 hAX
  obtain ⟨X', -, hd⟩ := (h.mono fun t (ht : max r R < ε * t) =>
    (le_max_left r R).trans_lt ht).exists_isCritical_expDecays hE hδ
      (by rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp)
      fun t ht => hC t ((le_max_right r R).trans ht.le)
  obtain rfl : X' = X := funext fun x => by
    obtain ⟨D, -, hD⟩ := (hd 0).exists_norm_le (z := fun s x => A (ε * s) x - X' x)
      (Eventually.of_forall fun s x => le_iSup
        (fun x => F.forms.cylinder.orderSize 0 (fun p => A p.1 p.2 - X' p.2) (ε * s, x)) x)
    refine tendsto_nhds_unique (f := fun s => A (ε * s) x) (l := atTop)
      (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (hD.mono fun s hs => hs x)
        (tendsto_mul_exp hδ D))) (Metric.tendsto_atTop'.2 fun η hη => ?_)
    obtain ⟨R', hR'⟩ := hAX (η / 2) (half_pos hη)
    refine ⟨R', fun s hs => ?_⟩
    rw [dist_eq_norm]
    exact (hR' (ε * s) (hs.le.trans_eq (hεε s).symm) x).trans_lt (half_lt_self hη)
  exact ⟨δ, hδ, hd⟩

end IsFlowLine

end SliceTerm

end FurtherProofs.Orbifold
