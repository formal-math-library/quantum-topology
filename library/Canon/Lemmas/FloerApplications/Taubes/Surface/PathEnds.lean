/-
Operators on a punctured surface are bounded below far out, uniformly along paths of loops.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.EndFunctions
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareEnds

/-!
# The ends of a punctured surface along paths of loops

On a function with support far out the operator `f ↦ df(X) + i df(iX) + T f` is bounded below in
`L²`, if its limits at the punctures are nondegenerate.  If the limits lie on a path of
nondegenerate loops, there is one bound for all.

## Main results

* `FarFloer.Taubes.exists_forall_norm_jetSmul_le`: the bound.
-/

universe u

open Complex EmbeddedContact Filter Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

/-- Loops of a path are near each other. -/
private theorem eventually_forall_norm_sub_le {S : ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hS : Continuous fun x : ℝ × ℝ => S x.1 x.2) (s₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝 s₀, ∀ t ∈ Icc (0 : ℝ) 1, ‖S s t - S s₀ t‖ ≤ δ :=
  isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => by
    have h1 : Continuous fun x : ℝ × ℝ => ‖S x.1 x.2 - S s₀ x.2‖ :=
      (hS.sub (hS.comp (continuous_const.prodMk continuous_snd))).norm
    exact h1.continuousAt.eventually_le_const (by simpa using hδ)

variable {M : Type u} {v : Parametrisation M} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {X : v.Domain → ℂ}
  (hX : IsSurfaceField v σ l X) {T T₀ : v.Domain → ℂ →L[ℝ] ℂ} {A A₀ : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {N : v.Domain → ℝ}

/-- The bound holds for potentials whose limits are near. -/
private theorem exists_norm_jetValue_le_of_near (hT₀ : IsSurfacePotential v σ l T₀ A₀)
    (hN : IsHeight v σ (fun p => (σ p : ℤ)) N) {C R₀ : ℝ} (hC : 0 < C)
    (h : ∀ (J : SobolevField hX) (u : surface v → ℂ),
      (MetricBundle.trivial (surfaceMetric hX) ℂ).IsJet J.1 u → HasCompactSupport u →
        tsupport u ⊆ {z | R₀ < N z} → ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue J‖ ≤
          C * ‖surfaceMap hX (hT₀.memLp hX) J‖)
    (hT : IsSurfacePotential v σ l T A)
    (hA : ∀ p ∈ v.punctures, ∀ t, ‖A p t - A₀ p t‖ ≤ 1 / (6 * C)) :
    ∃ R, ∀ (J : SobolevField hX) (u : surface v → ℂ),
      (MetricBundle.trivial (surfaceMetric hX) ℂ).IsJet J.1 u → HasCompactSupport u →
        tsupport u ⊆ {z | R < N z} → ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue J‖ ≤
          2 * C * ‖surfaceMap hX (hT.memLp hX) J‖ := by
  obtain ⟨R, hR⟩ := hN.exists_forall_lt (P := fun z => ‖T₀ z - T z‖ ≤ 1 / (2 * C)) fun p hp => by
    have h1 : (0 : ℝ) < 1 / (6 * C) := by positivity
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 (hT.tendsto p hp)).eventually_le_const h1,
      (tendsto_zero_iff_norm_tendsto_zero.1 (hT₀.tendsto p hp)).eventually_le_const h1] with z h2 h3
    have h4 := hA p hp (endCoordinate v p (σ p) z).im
    have h5 : endTurn v p (σ p) (l p) z • (T₀ z - T z) =
        (endTurn v p (σ p) (l p) z • T₀ z - A₀ p (endCoordinate v p (σ p) z).im) -
          (endTurn v p (σ p) (l p) z • T z - A p (endCoordinate v p (σ p) z).im) -
            (A p (endCoordinate v p (σ p) z).im - A₀ p (endCoordinate v p (σ p) z).im) := by
      rw [smul_sub]
      abel
    have h6 := congrArg (‖·‖) h5
    simp only [norm_smul, norm_endTurn, one_mul] at h6
    rw [h6]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    have h7 : 1 / (2 * C) = 1 / (6 * C) + 1 / (6 * C) + 1 / (6 * C) := by
      field_simp
      norm_num
    linarith
  refine ⟨max R₀ R, fun J u hJ hu hs => ?_⟩
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  have h1 := h J u hJ hu fun z hz => (le_max_left R₀ R).trans_lt (hs hz : max R₀ R < N z)
  have h2 : surfaceMap hX (hT₀.memLp hX) J = surfaceMap hX (hT.memLp hX) J +
      fieldMulL _ (fun z : surface v => T₀ z - T z) ((hT₀.memLp hX).sub (hT.memLp hX))
        (F.jetValue J) := by
    have h3 : surfaceMap hX (hT₀.memLp hX) J = _ := F.diracOperator_eq_add J
    have h4 : surfaceMap hX (hT.memLp hX) J = _ := F.diracOperator_eq_add J
    rw [h3, h4, add_assoc]
    congr 1
    refine Lp.ext ?_
    filter_upwards [coeFn_fieldMulL (hT₀.memLp hX) (F.jetValue J),
      coeFn_fieldMulL (hT.memLp hX) (F.jetValue J),
      coeFn_fieldMulL ((hT₀.memLp hX).sub (hT.memLp hX)) (F.jetValue J),
      Lp.coeFn_add (fieldMulL _ (fun z : surface v => T z) (hT.memLp hX) (F.jetValue J))
        (fieldMulL _ (fun z : surface v => T₀ z - T z) ((hT₀.memLp hX).sub (hT.memLp hX))
          (F.jetValue J))] with z k1 k2 k3 k4
    rw [k4, Pi.add_apply, k1, k2]
    refine Eq.trans ?_ (congrArg (_ + ·) k3.symm)
    simp
  have h3 := norm_fieldMulL_apply_le ((hT₀.memLp hX).sub (hT.memLp hX)) (F.jetValue J)
    (C := 1 / (2 * C)) <| by
      filter_upwards [hJ.fst_ae_eq] with z hz hz0
      refine hR z z.2 ((le_max_right _ _).trans_lt (hs (subset_tsupport u ?_)))
      exact fun h => hz0 (hz.trans h)
  rw [h2] at h1
  have h4 := h1.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add le_rfl h3)) hC.le)
  have h5 : C * (1 / (2 * C) * ‖F.jetValue J‖) = ‖F.jetValue J‖ / 2 := by field_simp
  rw [mul_add, h5] at h4
  linarith

/-- The bound far out is uniform along paths of loops. -/
private theorem exists_forall_norm_jetValue_le {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hS : ∀ p ∈ v.punctures, Continuous (fun x : ℝ × ℝ => S p x.1 x.2) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      Ends.IsSymmetricLoop (S p s) ∧ IsNondegeneratePotential (S p s))
    (hN : IsHeight v σ (fun p => (σ p : ℤ)) N) :
    ∃ C > 0, ∀ (s : v.Domain → ℝ) (T : v.Domain → ℂ →L[ℝ] ℂ)
      (hT : IsSurfacePotential v σ l T fun p => S p (s p)),
        (∀ p ∈ v.punctures, s p ∈ Icc (0 : ℝ) 1) → ∃ R, ∀ (J : SobolevField hX)
          (u : surface v → ℂ), (MetricBundle.trivial (surfaceMetric hX) ℂ).IsJet J.1 u →
            HasCompactSupport u → tsupport u ⊆ {z | R < N z} →
              ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue J‖ ≤
                C * ‖surfaceMap hX (hT.memLp hX) J‖ := by
  classical
  have key := (isCompact_univ_pi fun _ : v.punctures => isCompact_Icc (a := (0 : ℝ))
    (b := 1)).induction_on (p := fun U => ∃ C > 0, ∀ (s : v.Domain → ℝ) (T : v.Domain → ℂ →L[ℝ] ℂ)
      (hT : IsSurfacePotential v σ l T fun p => S p (s p)),
        (∀ p ∈ v.punctures, s p ∈ Icc (0 : ℝ) 1) → (fun p : v.punctures => s p) ∈ U → ∃ R,
          ∀ (J : SobolevField hX) (u : surface v → ℂ),
            (MetricBundle.trivial (surfaceMetric hX) ℂ).IsJet J.1 u → HasCompactSupport u →
              tsupport u ⊆ {z | R < N z} →
                ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue J‖ ≤
                  C * ‖surfaceMap hX (hT.memLp hX) J‖)
    ⟨1, one_pos, by simp⟩ ?_ ?_ fun s₀ hs₀ => ?_
  · obtain ⟨C, hC, h⟩ := key
    exact ⟨C, hC, fun s T hT hs => h s T hT hs fun p _ => hs p p.2⟩
  · rintro U V hUV ⟨C, hC, h⟩
    exact ⟨C, hC, fun s T hT hs hsU => h s T hT hs (hUV hsU)⟩
  · rintro U V ⟨C, hC, h⟩ ⟨C', hC', h'⟩
    refine ⟨max C C', lt_max_of_lt_left hC, fun s T hT hs hsU => ?_⟩
    obtain hsU | hsU := hsU
    · obtain ⟨R, hR⟩ := h s T hT hs hsU
      exact ⟨R, fun J u hJ hu hsu => (hR J u hJ hu hsu).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
    · obtain ⟨R, hR⟩ := h' s T hT hs hsU
      exact ⟨R, fun J u hJ hu hsu => (hR J u hJ hu hsu).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  · obtain ⟨s₁, hs₁⟩ : ∃ s₁ : v.Domain → ℝ, ∀ p : v.punctures, s₁ p = s₀ p :=
      ⟨fun z => if h : z ∈ v.punctures then s₀ ⟨z, h⟩ else 0, fun p => by simp⟩
    have hs₁' (p : v.Domain) (hp : p ∈ v.punctures) : s₁ p ∈ Icc (0 : ℝ) 1 :=
      hs₁ ⟨p, hp⟩ ▸ hs₀ ⟨p, hp⟩ (mem_univ _)
    obtain ⟨T₀, hT₀, -⟩ := exists_isSurfacePotential σ l (A := fun p => S p (s₁ p))
      fun p hp => ((hS p hp).2 _ (hs₁' p hp)).1
    obtain ⟨C, R₀, h⟩ := hT₀.exists_norm_jetValue_le hX
      (fun p hp => ((hS p hp).2 _ (hs₁' p hp)).2) hN
    have hC : 0 < max C 1 := lt_max_of_lt_right one_pos
    have h1 : ∀ᶠ s : v.punctures → ℝ in 𝓝 s₀, ∀ p : v.punctures, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖S p (s p) t - S p (s₀ p) t‖ ≤ 1 / (6 * max C 1) := eventually_all.2 fun p =>
      (continuous_apply p).continuousAt.eventually
        (eventually_forall_norm_sub_le (hS p p.2).1 (s₀ p) (by positivity))
    refine ⟨_, nhdsWithin_le_nhds h1, 2 * max C 1, by positivity, fun s T hT hs hsU => ?_⟩
    have h2 (p : v.Domain) (hp : p ∈ v.punctures) (t : ℝ) :
        ‖S p (s p) t - S p (s₁ p) t‖ ≤ 1 / (6 * max C 1) := by
      have h2 := hsU ⟨p, hp⟩ (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      have h3 (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : S p r (Int.fract t) = S p r t := by
        have h3 := (((hS p hp).2 r hr).1.periodic).sub_int_mul_eq ⌊t⌋ (x := t)
        rwa [mul_one] at h3
      rw [← hs₁ ⟨p, hp⟩] at h2
      rwa [h3 _ (hs p hp), h3 _ (hs₁' p hp)] at h2
    have h3 (J : SobolevField hX) (u : surface v → ℂ)
        (hJ : (MetricBundle.trivial (surfaceMetric hX) ℂ).IsJet J.1 u) (hu : HasCompactSupport u)
        (hsu : tsupport u ⊆ {z | R₀ < N z}) := (h J u hJ hu hsu).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _))
    exact exists_norm_jetValue_le_of_near hX hT₀ hN hC h3 hT h2

omit [CompactSpace v.Domain] in
/-- The norm of a function of class `L²_1`. -/
theorem norm_le_jetValue_add (K : SobolevField hX) :
    ‖K‖ ≤ ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue K‖ +
      ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).jetGradient K‖ := by
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  refine (abs_le_of_sq_le_sq' (?_ : ‖K.1‖ ^ 2 ≤ _) (by positivity)).2
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have h1 := norm_nonneg (F.jetValue K)
  have h2 := norm_nonneg (F.jetGradient K)
  change ‖F.jetValue K‖ ^ 2 + ‖F.jetGradient K‖ ^ 2 ≤ _
  nlinarith

/-- The loops of a path are bounded. -/
private theorem exists_norm_le_of_path {S : ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hS : Continuous fun x : ℝ × ℝ => S x.1 x.2) (hp : ∀ s ∈ Icc (0 : ℝ) 1, (S s).Periodic 1) :
    ∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ‖S s t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) hS.continuousOn
  refine ⟨C, fun s hs t => ?_⟩
  have h1 := hC (s, Int.fract t) ⟨hs, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h2 := (hp s hs).sub_int_mul_eq ⌊t⌋ (x := t)
  rw [mul_one] at h2
  rwa [show S s (Int.fract t) = S s t from h2] at h1

/-- **The operator is bounded below on functions with support far out**, uniformly along paths of
loops. -/
theorem exists_forall_norm_jetSmul_le {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hS : ∀ p ∈ v.punctures, Continuous (fun x : ℝ × ℝ => S p x.1 x.2) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      Ends.IsSymmetricLoop (S p s) ∧ IsNondegeneratePotential (S p s))
    (hN : IsHeight v σ (fun p => (σ p : ℤ)) N) :
    ∃ C ≥ 1, ∀ (s : v.Domain → ℝ) (T : v.Domain → ℂ →L[ℝ] ℂ)
      (hT : IsSurfacePotential v σ l T fun p => S p (s p)),
        (∀ p ∈ v.punctures, s p ∈ Icc (0 : ℝ) 1) → ∃ R, ∀ (φ : surface v → ℝ)
          (hφ : IsBoundedCutoff (surfaceMetric hX).frame φ),
            (∀ z : surface v, N z ≤ R → φ z = 0) → ∀ J,
              ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).jetSmul hφ J‖ ≤ C *
                ‖surfaceMap hX (hT.memLp hX)
                  ((MetricBundle.trivial (surfaceMetric hX) ℂ).jetSmul hφ J)‖ := by
  obtain ⟨C, hC, h⟩ := exists_forall_norm_jetValue_le hX hS hN
  choose! C' hC' using fun p hp => exists_norm_le_of_path (hS p hp).1 fun s hs =>
    ((hS p hp).2 s hs).1.periodic
  obtain ⟨B, hB⟩ := (v.punctures.image C').exists_le
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  have hB0 : 0 ≤ max B 0 + 1 := by positivity
  refine ⟨1 + C * (1 + (max B 0 + 1)), le_add_of_nonneg_right (by positivity),
    fun s T hT hs => ?_⟩
  obtain ⟨R, hR⟩ := h s T hT hs
  obtain ⟨R', hR'⟩ := hN.exists_forall_lt (P := fun z => ‖T z‖ ≤ max B 0 + 1) fun p hp => by
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 (hT.tendsto p hp)).eventually_le_const
      one_pos] with z hz
    have h1 := norm_le_norm_sub_add (endTurn v p (σ p) (l p) z • T z)
      (S p (s p) (endCoordinate v p (σ p) z).im)
    rw [norm_smul, norm_endTurn, one_mul] at h1
    have h2 := (hC' p hp _ (hs p hp) (endCoordinate v p (σ p) z).im).trans
      ((hB _ (Finset.mem_image_of_mem _ hp)).trans (le_max_left B 0))
    linarith
  refine ⟨max R R' + 1, fun φ hφ hφ0 J => ?_⟩
  have h1 (J : SobolevField hX) : ‖F.jetValue (F.jetSmul hφ J)‖ ≤
      C * ‖surfaceMap hX (hT.memLp hX) (F.jetSmul hφ J)‖ := by
    refine MetricBundle.jets_induction (isClosed_le
      (F.jetValue.continuous.comp (F.jetSmul hφ).continuous).norm (continuous_const.mul
        ((surfaceMap hX (hT.memLp hX)).continuous.comp (F.jetSmul hφ).continuous).norm))
          (fun J u hc hJ => ?_) J
    refine hR _ _ (hJ.smulJet hφ) hc.smul_left ((closure_minimal (fun z hz => ?_)
      (isClosed_le continuous_const (hN.isExhaustion hX).contMDiff.continuous) :
        _ ⊆ {z : surface v | max R R' + 1 ≤ N z}).trans fun z (hz : max R R' + 1 ≤ N z) => ?_)
    · by_contra h1
      exact hz (smul_eq_zero_of_left (hφ0 z (le_of_not_ge h1)) (u z))
    · exact (le_max_left R R').trans_lt ((lt_add_one _).trans_le hz)
  have h2 : surfaceMap hX (hT.memLp hX) (F.jetSmul hφ J) = _ := F.diracOperator_eq_add _
  have h3 := norm_fieldMulL_apply_le (hT.memLp hX) (F.jetValue (F.jetSmul hφ J))
    (C := max B 0 + 1) <| by
      filter_upwards [MetricBundle.coeFn_jetValue_jetSmul hφ J] with z hz hz0
      refine hR' z z.2 ((le_max_right R R').trans_lt ((lt_add_one _).trans (not_le.1 fun h3 => ?_)))
      exact hz0 (hz.trans (smul_eq_zero_of_left (hφ0 z h3) _))
  have h4 := norm_jetGradient hX (F.jetSmul hφ J)
  have h5 := norm_sub_le (surfaceMap hX (hT.memLp hX) (F.jetSmul hφ J))
    (fieldMulL _ (fun z : surface v => T z) (hT.memLp hX) (F.jetValue (F.jetSmul hφ J)))
  have h6 : surfaceMap hX (hT.memLp hX) (F.jetSmul hφ J) -
      fieldMulL _ (fun z : surface v => T z) (hT.memLp hX) (F.jetValue (F.jetSmul hφ J)) =
        F.diracOperator ![.id ℝ ℂ, mulI] 0 (F.jetSmul hφ J) := sub_eq_iff_eq_add.2 h2
  rw [h6, ← h4] at h5
  have h7 := norm_le_jetValue_add hX (F.jetSmul hφ J)
  have h8 := mul_le_mul_of_nonneg_left (h1 J) hB0
  have h9 := h1 J
  linarith

end FarFloer.Taubes
