/-
Solutions of evolution equations with terms that are not local are bounded.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EigenvectorBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ModeDecay
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.SliceTerm

/-!
# Bounds for solutions

Let `T` be a symmetric operator of Dirac type on a closed framed three-manifold and let
`x' = T x - K(t) x + f`, where the maps `K(t)` are bounded in square mean with one derivative, but
need not be bounded for the largest value.  Then the values of `x` are bounded by its square means
and the values of `f`.

## Main results

* `FurtherProofs.InstantonKnot.exists_norm_middle_le`: equations without `K`.
* `FurtherProofs.InstantonKnot.exists_norm_le_of_norm_sub_modes_le`: fields with small high modes.
* `FurtherProofs.InstantonKnot.exists_norm_le_of_solvesPath`: the bound.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold Module MeasureTheory Filter UniformSpace
open FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open FurtherProofs.MonopoleKnot (IsJetScale isJetScale_of_diracType hasSmoothCore_of_diracType
  cylinderIntegral eLpNorm_eq_cylinderIntegral)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {P : Type} [NormedAddCommGroup P]
  [InnerProductSpace ℝ P]

/-- Bounded fields are bounded in square mean. -/
theorem norm_le_of_forall_norm_le {v : FrameFields e.isFrame P} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ y, ‖v y‖ ≤ a) : ‖v‖ ≤ √((frameVolume e.toFun).real univ) * a := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have h1 : ‖∫ y, ‖v y‖ ^ 2 ∂frameVolume e.toFun‖ ≤ a ^ 2 * (frameVolume e.toFun).real univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (h y) 2)
  rw [mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← real_inner_self_eq_norm_sq,
    FrameFields.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  exact (le_abs_self _).trans h1

/-- The derivative of a solution at a point. -/
theorem SolvesPath.hasDerivAt_apply [FiniteDimensional ℝ P] {T : End ℝ (FrameFields e.isFrame P)}
    {hT : SolvableOperator T} (hJ : IsJetScale hT)
    {K : ℝ → End ℝ (FrameFields e.isFrame P)} {f p : ℝ → FrameFields e.isFrame P}
    (h : SolvesPath T K f p) (hp : IsSmoothFamily fun s => ⇑(p s)) (t : ℝ) (y : Y) :
    HasDerivAt (fun s => p s y) ((f t + T (p t) - K t (p t)) y) t := by
  have h1 := hJ.hasDerivAt_embed hp
    (v := .mk e.isFrame _ (contMDiff_slice (contMDiff_timeDeriv hp) t)) (t := t)
    (fun y => hasDerivAt_timePartial hp t y) 0
  simp only [hT.embed_zero] at h1
  rw [← Completion.coe_injective _ (h1.unique (h t))]
  exact hasDerivAt_timePartial hp t y

variable [T2Space Y] [FiniteDimensional ℝ P] {σ : Fin 3 → P →L[ℝ] P} (hσ : IsCliffordSystem σ)
  {A : Y → P →L[ℝ] P} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ A)
  {T : End ℝ (FrameFields e.isFrame P)} (hD : ∀ v, ⇑(T v) = systemApply σ A e.toFun ⇑v)

include hσ hA hD

/-- **Local equations.**  Solutions in an interval are bounded in its middle by their square means
and the right hand side. -/
theorem exists_norm_middle_le {B : ℝ} (hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {u : ℝ → FrameFields e.isFrame P} {m : ℝ}, IsSmoothFamily (fun s => ⇑(u s)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ‖u s‖ ≤ m ∧
        ∀ y, ‖deriv (fun r => u r y) s - T (u s) y‖ ≤ B * ‖u s y‖ + m) →
        ∀ y, ‖u (1 / 2) y‖ ≤ C * m := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  obtain ⟨a, ha⟩ :=
    (isCompact_univ (X := Y)).exists_bound_of_continuousOn hA.continuous.continuousOn
  obtain ⟨C, hC⟩ := (isDiracSymbol_cylinderSymbol (β := fun k => -σ k)
    (fun i p q => by simp only [neg_apply, inner_neg_left, inner_neg_right, hσ.skew i p q])
    fun i j p => by
      simp only [neg_apply, map_neg, neg_neg, hσ.clifford i j p]).exists_enorm_le_eLpNorm
    (InstantonFloer.isLocalFrameOn_cylinderFrame e.isFrame) (K := {1 / 2} ×ˢ univ)
    (O := Ioo 0 1 ×ˢ univ) (isCompact_singleton.prod isCompact_univ) (isOpen_Ioo.prod isOpen_univ)
    (prod_mono (singleton_subset_iff.2 ⟨by norm_num, by norm_num⟩) subset_rfl)
    (B := B + |a|) (by positivity) (q := 2) one_le_two ENNReal.ofNat_ne_top
  refine ⟨2 * C, by positivity, fun {u m} hu hm y => ?_⟩
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 ⟨le_rfl, zero_le_one⟩).1
  set v : ℝ × Y → P := fun p => u p.1 p.2
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, P) ∞ v := hu
  have h1 := hC v (hv.of_le (by simp)).contMDiffOn (.mk m hm0) (fun p hp => ?_) (1 / 2, y)
    ⟨rfl, mem_univ _⟩
  · have h2 : eLpNorm v 2 ((frameVolume (InstantonFloer.cylinderFrame e.toFun)).restrict
        (Ioo 0 1 ×ˢ univ)) ≤ ENNReal.ofReal m := by
      refine (eLpNorm_mono_measure _ (Measure.restrict_mono (prod_mono Ioo_subset_Icc_self
        subset_rfl) le_rfl)).trans ?_
      rw [eLpNorm_eq_cylinderIntegral e.isFrame hv.continuous]
      refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left hm0).2 ?_)
      have h3 : cylinderIntegral e.toFun (fun p => ‖v p‖ ^ 2) = ∫ t in Icc (0 : ℝ) 1, ‖u t‖ ^ 2 :=
        integral_congr_ae (.of_forall fun t => by
          show ∫ y, ‖u t y‖ ^ 2 ∂frameVolume e.toFun = ‖u t‖ ^ 2
          simp only [← real_inner_self_eq_norm_sq, FrameFields.inner_def])
      rw [h3]
      have h4 : ‖∫ t in Icc (0 : ℝ) 1, ‖u t‖ ^ 2‖ ≤ m ^ 2 * volume.real (Icc (0 : ℝ) 1) :=
        norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun t ht => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hm t ht).1 2
      simpa using (le_abs_self _).trans h4
    have h4 : ‖v (1 / 2, y)‖ₑ ≤ ENNReal.ofReal (2 * C * m) := by
      refine h1.trans ((mul_le_mul_right (add_le_add_right h2 _) _).trans_eq ?_)
      rw [← ENNReal.ofReal_eq_coe_nnreal hm0, ← two_mul, mul_assoc, ENNReal.ofReal_mul two_pos.le,
        ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, mul_left_comm]
      simp
    rw [← ofReal_norm] at h4
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  · have hp' : p.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp.1
    have h2 := (hm p.1 hp').2 p.2
    have h3 : ∑ i, cylinderSymbol (fun k => -σ k) i
        (frameDeriv (InstantonFloer.cylinderFrame e.toFun) i v p) =
          (deriv (fun r => u r p.2) p.1 - T (u p.1) p.2) + A p.2 (u p.1 p.2) := by
      have h4 := hv.mdifferentiableAt (x := p) (by simp)
      rw [Fin.sum_univ_succ, PropertyP.frameDeriv_cylinderFrame_zero h4, hD, systemApply]
      simp only [PropertyP.frameDeriv_cylinderFrame_succ h4, cylinderSymbol_zero,
        cylinderSymbol_succ, neg_apply, Finset.sum_neg_distrib, ContinuousLinearMap.id_apply, v]
      abel
    rw [h3]
    refine (norm_add_le _ _).trans ((add_le_add h2 (((A p.2).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((ha _ (mem_univ _)).trans (le_abs_self a))
        (norm_nonneg _)))).trans_eq ?_)
    show _ = (B + |a|) * ‖u p.1 p.2‖ + m
    ring

variable (hT : SolvableOperator T)

include hT

/-- Bounds in the orders zero and one in terms of the operator. -/
theorem exists_norm_apply_le_of_jetNorm_le (M : ℝ) : ∃ M' : ℝ, 0 ≤ M' ∧
    ∀ {K : End ℝ (FrameFields e.isFrame P)},
      (∀ v, ‖K v‖ ≤ M * ‖v‖ ∧ jetNorm e.toFun 1 ⇑(K v) ≤ M * jetNorm e.toFun 1 ⇑v) →
        ∀ v, ‖K v‖ ≤ M' * ‖v‖ ∧ ‖T (K v)‖ ≤ M' * (‖v‖ + ‖T v‖) := by
  have h := isJetScale_of_diracType hσ hA hD hT
  obtain ⟨C, hC⟩ := h.exists_norm_embed_le 1
  obtain ⟨D, hD'⟩ := h.exists_jetNorm_le 1
  set c := hT.shiftConst
  have hemb (v : FrameFields e.isFrame P) : ‖hT.embed 1 v‖ = ‖T v - c • v‖ := by
    rw [hT.norm_embed, pow_one, hT.shiftEquiv_apply]
  refine ⟨|M| + |C| * |M| * |D| * (1 + |c|) + |c| * |M|, by positivity, fun {K} hK v => ⟨?_, ?_⟩⟩
  · refine (hK v).1.trans (mul_le_mul_of_nonneg_right ((le_abs_self M).trans ?_) (norm_nonneg v))
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  · have h1 : ‖T (K v)‖ ≤ ‖hT.embed 1 (K v)‖ + |c| * ‖K v‖ := by
      rw [hemb, ← Real.norm_eq_abs, ← norm_smul]
      exact norm_le_norm_sub_add _ _
    have h2 : ‖hT.embed 1 v‖ ≤ (1 + |c|) * (‖v‖ + ‖T v‖) := by
      rw [hemb]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [norm_nonneg v, norm_nonneg (T v), mul_nonneg (abs_nonneg c) (norm_nonneg (T v))]
    have h3 : ‖hT.embed 1 (K v)‖ ≤ |C| * (|M| * (|D| * ‖hT.embed 1 v‖)) :=
      (hC _).trans (mul_le_mul (le_abs_self C) ((hK v).2.trans (mul_le_mul (le_abs_self M)
        ((hD' v).trans (mul_le_mul_of_nonneg_right (le_abs_self D) (norm_nonneg _)))
          (jetNorm_nonneg _ _) (abs_nonneg M))) (jetNorm_nonneg _ _) (abs_nonneg C))
    have h4 : ‖K v‖ ≤ |M| * (‖v‖ + ‖T v‖) := (hK v).1.trans (mul_le_mul (le_abs_self M)
      (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg v) (abs_nonneg M))
    calc ‖T (K v)‖ ≤ |C| * (|M| * (|D| * ((1 + |c|) * (‖v‖ + ‖T v‖)))) +
          |c| * (|M| * (‖v‖ + ‖T v‖)) := h1.trans (add_le_add (h3.trans (by gcongr)) (by gcongr))
      _ ≤ (|M| + |C| * |M| * |D| * (1 + |c|) + |c| * |M|) * (‖v‖ + ‖T v‖) := by
        linarith [mul_nonneg (abs_nonneg M) (add_nonneg (norm_nonneg v) (norm_nonneg (T v)))]

variable [ConnectedSpace Y]

/-- **The sum of the octaves.**  A field whose high modes are small is bounded. -/
theorem exists_norm_le_of_norm_sub_modes_le {ι : Type}
    {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame P))} {ev : ι → FrameFields e.isFrame P}
    {lam : ι → ℝ} (hb : ∀ k, (ev k : Completion (FrameFields e.isFrame P)) = b k)
    (heig : ∀ k, T (ev k) = lam k • ev k) {F : ℕ → Finset ι}
    (hF : ∀ j k, k ∈ F j ↔ |lam k| < 2 ^ j) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ {w : FrameFields e.isFrame P} {a : ℝ}, ‖w‖ ≤ a →
        (∀ j : ℕ, ‖w - modes ev (F j) w‖ ≤ a * (j + 1) / 4 ^ j) → ∀ y, ‖w y‖ ≤ C * a := by
  obtain ⟨C, hC⟩ := exists_norm_sum_eigenvectors_le hσ hA hD hT
  set q : ℝ := 2 ^ (3 / 2 : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hq4 : q / 4 < 1 := by
    rw [div_lt_one four_pos, hq, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  have hsum : Summable fun j : ℕ => ((j : ℝ) + 1) * (q / 4) ^ j := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := q / 4)
      (by rwa [Real.norm_of_nonneg (by positivity)])
    have h2 := summable_geometric_of_lt_one (by positivity) hq4
    simpa [add_mul] using h1.add h2
  set s := ∑' j : ℕ, ((j : ℝ) + 1) * (q / 4) ^ j
  have hs : 0 ≤ s := tsum_nonneg fun j => by positivity
  refine ⟨|C| * (1 + q * s), by positivity, fun {w a} hw hj y => ?_⟩
  have ha : 0 ≤ a := (norm_nonneg w).trans hw
  -- finite sums of modes
  have hmode {G : Finset ι} {Λ : ℝ} (hΛ : 1 ≤ Λ) (hG : ∀ k ∈ G, |lam k| ≤ Λ)
      (v : FrameFields e.isFrame P) : ‖(modes ev G v) y‖ ≤ |C| * Λ ^ (3 / 2 : ℝ) * ‖v‖ := by
    refine (hC Λ ι G (fun k => ⟪ev k, v⟫ • ev k) lam hΛ (fun k hk => ⟨?_, hG k hk⟩) y).trans ?_
    · rw [map_smul, heig, smul_comm]
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
        (norm_modes_le hb G v) (norm_nonneg _) (by positivity)
  have hlow (J : ℕ) : ‖(modes ev (F J) w) y‖ ≤
      |C| * a * (1 + q * ∑ j ∈ Finset.range J, ((j : ℝ) + 1) * (q / 4) ^ j) := by
    induction J with
    | zero =>
      refine (hmode le_rfl (fun k hk => ((hF 0 k).1 hk).le.trans_eq (pow_zero 2)) w).trans ?_
      simpa using mul_le_mul_of_nonneg_left hw (abs_nonneg C)
    | succ J ih =>
      obtain ⟨G, hG, hGw⟩ := exists_modes_succ_sub hb hF J w
      have h1 := hmode (one_le_pow₀ one_le_two) hG (w - modes ev (F J) w)
      rw [← hGw] at h1
      have h2 : (modes ev (F (J + 1)) w) y = (modes ev (F (J + 1)) w - modes ev (F J) w) y +
          (modes ev (F J) w) y := by simp
      rw [h2, Finset.sum_range_succ]
      refine (norm_add_le _ _).trans ((add_le_add (h1.trans
        (mul_le_mul_of_nonneg_left (hj J) (by positivity))) ih).trans_eq ?_)
      have h3 : ((2 : ℝ) ^ (J + 1)) ^ (3 / 2 : ℝ) = q ^ (J + 1) :=
        (Real.rpow_pow_comm two_pos.le _ _).symm
      rw [h3, div_pow, pow_succ]
      ring
  -- the limit
  obtain ⟨n, D, hD'⟩ := (isJetScale_of_diracType hσ hA hD hT).exists_evaluation []
  obtain ⟨L, hL, hLD⟩ := hD' y
  have hlim : Tendsto (fun J : ℕ =>
      |C| * (1 + q * s) * a + |D| * ‖T ((hT.shiftEquiv ^ n) w)‖ / 2 ^ J) atTop
      (𝓝 (|C| * (1 + q * s) * a + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  rw [← add_zero (|C| * (1 + q * s) * a)]
  refine ge_of_tendsto' hlim fun J => ?_
  have h1 : w y = (modes ev (F J) w) y + L (w - modes ev (F J) w) := by
    rw [hL]
    simp
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ((hlow J).trans ?_) ((hLD _).trans ?_))
  · rw [mul_right_comm]
    gcongr
    exact hsum.sum_le_tsum _ fun j _ => by positivity
  · rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self D) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_embed_sub_modes_le hb heig hT (by positivity)
        (fun k hk => not_lt.1 fun h => hk ((hF J k).2 h)) n w) (abs_nonneg D))

/-- The case of the time zero. -/
private theorem exists_norm_zero_le (M : ℝ) : ∃ C : ℝ,
    ∀ {K : ℝ → End ℝ (FrameFields e.isFrame P)} {x f : ℝ → FrameFields e.isFrame P} {m : ℝ},
      (∀ s v, ‖K s v‖ ≤ M * ‖v‖ ∧ jetNorm e.toFun 1 ⇑(K s v) ≤ M * jetNorm e.toFun 1 ⇑v) →
      IsSmoothFamily (fun s => ⇑(x s)) → IsSmoothFamily (fun s => ⇑(f s)) → SolvesPath T K f x →
      (∀ s, |s| ≤ 1 → ‖x s‖ ≤ m ∧ ∀ y, ‖f s y‖ ≤ m) → ∀ y, ‖x 0 y‖ ≤ C * m := by
  have hc := hasSmoothCore_of_diracType hσ hA hD hT
  have hJ := isJetScale_of_diracType hσ hA hD hT
  obtain ⟨ι, b, ev, lam, hb, heig, hfin, -⟩ := exists_scaleBasis hT
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Finset ι, ∀ j k, k ∈ F j ↔ |lam k| < 2 ^ j := by
    classical
    choose G hG using fun j : ℕ => hfin (2 ^ j)
    exact ⟨fun j => (G j).filter fun k => |lam k| < 2 ^ j, fun j k => by
      rw [Finset.mem_filter, and_iff_right_of_imp fun h => by_contra fun hk =>
        (hG j k hk).not_gt h]⟩
  set c := hT.shiftConst
  set V := √((frameVolume e.toFun).real univ)
  obtain ⟨M', hM', hK'⟩ := exists_norm_apply_le_of_jetNorm_le hσ hA hD hT M
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_sub_modes_le (hT := hT) hb heig hF hc hM'
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_middle_le hσ hA hD (abs_nonneg c)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_norm_le_of_norm_sub_modes_le hσ hA hD hT hb heig hF
  refine ⟨C₃ * (C₁ * (1 + V)) + C₂ * (1 + C₁ * (1 + V)), fun {K x f m} hK hx hf hs hm y => ?_⟩
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 (by simp)).1
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  obtain ⟨θ, u, hθ, hu, hup, hub, hu0, huj⟩ := h₁ (a := (1 + V) * m) (fun s => hK' (hK s))
    (hJ.contDiff_embed hx) (hJ.contDiff_embed hf) hs fun s hs' =>
      ⟨(hm s hs').1.trans (le_mul_of_one_le_left hm0 (le_add_of_nonneg_right hV)),
        (norm_le_of_forall_norm_le hm0 (hm s hs').2).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hm0)⟩
  have hus := (hJ.isSmoothFamily_iff hc).2 hu
  have h4 : ‖u (1 / 2 - 1 / 2) y‖ ≤ C₂ * ((1 + C₁ * (1 + V)) * m) := by
    refine h₂ (u := fun s => u (s - 1 / 2)) ?_ (fun s hs' => ⟨?_, fun y => ?_⟩) y
    · exact hus.comp ((contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd)
    · refine (hub _).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hm0
    · rw [((hup.hasDerivAt_apply hJ hus (s - 1 / 2) y).comp_sub_const s (1 / 2)).deriv]
      have hs₁ : |s - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      have h5 : (θ (s - 1 / 2) • f (s - 1 / 2) + T (u (s - 1 / 2)) -
          (c • LinearMap.id : End ℝ (FrameFields e.isFrame P)) (u (s - 1 / 2))) y -
            T (u (s - 1 / 2)) y =
          θ (s - 1 / 2) • f (s - 1 / 2) y - c • u (s - 1 / 2) y := by
        simp
        abel
      rw [h5]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs c, add_comm, Real.norm_of_nonneg (hθ _).1]
      refine add_le_add le_rfl ((mul_le_mul (hθ _).2 ((hm _ hs₁).2 y) (norm_nonneg _)
        zero_le_one).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hm0
  have h5 : x 0 y = (x 0 - u 0) y + u 0 y := by simp
  rw [sub_self] at h4
  rw [h5]
  refine (norm_add_le _ _).trans ((add_le_add (h₃ hu0 huj y) h4).trans_eq ?_)
  ring

/-- **Solutions are bounded by their square means and the right hand side**, for terms of order zero
which need not be local. -/
theorem exists_norm_le_of_solvesPath (M : ℝ) : ∃ C : ℝ,
    ∀ (K : ℝ → End ℝ (FrameFields e.isFrame P)) (x f : ℝ → FrameFields e.isFrame P) (t m : ℝ),
      (∀ s v, ‖K s v‖ ≤ M * ‖v‖ ∧ jetNorm e.toFun 1 ⇑(K s v) ≤ M * jetNorm e.toFun 1 ⇑v) →
      IsSmoothFamily (fun s => ⇑(x s)) → IsSmoothFamily (fun s => ⇑(f s)) → SolvesPath T K f x →
      (∀ s, |s - t| ≤ 1 → ‖x s‖ ≤ m ∧ ∀ y, ‖f s y‖ ≤ m) → ∀ y, ‖x t y‖ ≤ C * m := by
  obtain ⟨C, hC⟩ := exists_norm_zero_le hσ hA hD hT M
  refine ⟨C, fun K x f t m hK hx hf hs hm y => ?_⟩
  have htr {p : ℝ → FrameFields e.isFrame P} (hp : IsSmoothFamily fun s => ⇑(p s)) :
      IsSmoothFamily fun s => ⇑(p (s + t)) :=
    hp.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
  have h := hC (K := fun s => K (s + t)) (fun s => hK (s + t)) (htr hx) (htr hf)
    (fun s => (hs (s + t)).comp_add_const s t) (m := m) (fun s h => hm (s + t) (by simpa using h)) y
  rwa [zero_add] at h

end FurtherProofs.InstantonKnot
