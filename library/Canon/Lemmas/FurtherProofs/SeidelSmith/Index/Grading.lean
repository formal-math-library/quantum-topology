/-
The index of a strip between two graded subsets.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Framing
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Poles
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Representative

/-!
# The index by the gradings

Complex volume forms give the tangent spaces of two totally real subsets phases, and gradings are
real lifts of them.  The index of the operator of a strip between two common points is the
difference of their degrees.  Each pole of the volume forms along the strip adds twice its order.

## Main definitions and results

* `SeidelSmith.StripIndex.IsPhasedPair`: volume forms with gradings of two subsets.
* `SeidelSmith.StripIndex.IsPhasedPairOff`: volume forms with poles, with gradings of two subsets.
* `SeidelSmith.StripIndex.index_operator`: the index by the gradings.
* `SeidelSmith.StripIndex.IsPhasedPairOff.index_operator`: the index of strips through the poles.
* `SeidelSmith.StripIndex.exists_isFraming_operator_iff`: the index of strips that are cut out.
* `SeidelSmith.StripIndex.surjective_operator_of_independent`: strips with small kernel.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace SeidelSmith.StripIndex

variable {d : ℕ}

/-- A linear map multiplies complex volume forms by the determinant of the images of the standard
basis. -/
theorem volume_apply (ν : (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ) (M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ν (fun i => M (Pi.single i 1)) = (toMatrixC M).det * ν fun i => Pi.single i 1 := by
  rw [ν.eq_smul_basis_det (Pi.basisFun ℂ (Fin d)), AlternatingMap.smul_apply,
    AlternatingMap.smul_apply, Pi.basisFun_det_apply, Pi.basisFun_det_apply,
    show (Matrix.of fun i => (M (Pi.single i 1) : Fin d → ℂ)) = (toMatrixC M).transpose from rfl,
    Matrix.det_transpose, show (Matrix.of fun i => (Pi.single i 1 : Fin d → ℂ)) = 1 by
      ext i j; simp [Matrix.one_apply, Pi.single_apply, eq_comm], Matrix.det_one]
  simp [mul_comm]

/-- A volume form that is not zero is not zero on the images of the standard basis. -/
theorem volume_apply_ne_zero {ν : (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} (hν : ν ≠ 0)
    {M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hM : Commute M (Gauge.mulI d)) (hMu : IsUnit M) :
    ν (fun i => M (Pi.single i 1)) ≠ 0 := by
  rw [volume_apply ν]
  have h := (ν.map_basis_ne_zero_iff (Pi.basisFun ℂ (Fin d))).2 hν
  rw [show ⇑(Pi.basisFun ℂ (Fin d)) = fun i => Pi.single i 1 from
    funext (Pi.basisFun_apply ℂ (Fin d))] at h
  exact mul_ne_zero (det_toMatrixC_ne_zero hM hMu) h

/-- Rotating the standard basis multiplies by the product of the phases. -/
theorem volume_rotation (ν : (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ) {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : Commute B (Gauge.mulI d)) (θ : Fin d → ℝ) (s : ℝ) :
    ν (fun i => (B * TR.endRotation θ s) (Pi.single i 1)) =
      ν (fun i => B (Pi.single i 1)) * Complex.exp ((s * ∑ k, θ k : ℝ) * Complex.I) := by
  have hc : ∀ (c : ℂ) (v : Fin d → ℂ), B (c • v) = c • B v := fun c v => by
    have e : ∀ w : Fin d → ℂ, c • w = c.re • w + c.im • (Complex.I • w) := fun w => by
      conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
      rfl
    rw [e, e, map_add, map_smul, map_smul]
    exact congrArg (fun w => c.re • B v + c.im • w) (DFunLike.congr_fun hB.eq v)
  have h : ∀ i, (B * TR.endRotation θ s) (Pi.single i 1) =
      Complex.exp ((θ i : ℂ) * Complex.I * s) • B (Pi.single i 1) := fun i => by
    rw [← hc]
    refine congrArg B (funext fun k => ?_)
    by_cases hk : k = i
    · subst hk
      simp
    · simp [Pi.single_eq_of_ne hk]
  simp only [h]
  refine (ν.toMultilinearMap.map_smul_univ _ _).trans ?_
  rw [← Complex.exp_sum, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The volume forms `ν` in the chart at `z`, on vectors read there. -/
def volumeInChart (ν : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ) (z : X)
    (a : (Fin d → ℂ) × (Fin d → Fin d → ℂ)) : ℂ :=
  ν ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm a.1) fun i =>
    Ring.inverse (chartDeriv z ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm a.1)) (a.2 i)

/-- The volume forms `ν` are continuous at `z` in the chart there. -/
def IsContinuousVolumeAt (ν : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ) (z : X) : Prop :=
  ∀ v, ContinuousAt (volumeInChart ν z) (extChartAt 𝓘(ℝ, Fin d → ℂ) z z, v)

/-- The complex volume forms `ν` are continuous in the charts and vanish nowhere, and `gα`, `gβ` are
continuous lifts of their phases on the tangent spaces of the two subsets, in units of `π`. -/
structure IsPhasedPair (ν : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ) (Tα Tβ : Set X) (gα gβ : X → ℝ) :
    Prop where
  continuousOn : ∀ z : X,
    ContinuousOn (volumeInChart ν z) ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).target ×ˢ univ)
  ne_zero : ∀ z, ν z ≠ 0
  continuousOn_fst : ContinuousOn gα Tα
  continuousOn_snd : ContinuousOn gβ Tβ
  phase_fst : ∀ z ∈ Tα, ∀ v : Fin d → Fin d → ℂ, (∀ i, v i ∈ tangentVectors Tα z) →
    ∃ c : ℝ, ν z v = c * Complex.exp ((Real.pi * gα z : ℝ) * Complex.I)
  phase_snd : ∀ z ∈ Tβ, ∀ v : Fin d → Fin d → ℂ, (∀ i, v i ∈ tangentVectors Tβ z) →
    ∃ c : ℝ, ν z v = c * Complex.exp ((Real.pi * gβ z : ℝ) * Complex.I)

/-- The complex volume forms `ν` are continuous and vanish nowhere off the subset `D`, which does
not meet `Tα` and `Tβ`, and `gα`, `gβ` are continuous lifts of their phases as in `IsPhasedPair`. -/
structure IsPhasedPairOff (D : Set X) (ν : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ) (Tα Tβ : Set X)
    (gα gβ : X → ℝ) : Prop where
  continuousAt : ∀ z ∉ D, IsContinuousVolumeAt ν z
  ne_zero : ∀ z ∉ D, ν z ≠ 0
  notMem_fst : ∀ z ∈ Tα, z ∉ D
  notMem_snd : ∀ z ∈ Tβ, z ∉ D
  continuousOn_fst : ContinuousOn gα Tα
  continuousOn_snd : ContinuousOn gβ Tβ
  phase_fst : ∀ z ∈ Tα, ∀ v : Fin d → Fin d → ℂ, (∀ i, v i ∈ tangentVectors Tα z) →
    ∃ c : ℝ, ν z v = c * Complex.exp ((Real.pi * gα z : ℝ) * Complex.I)
  phase_snd : ∀ z ∈ Tβ, ∀ v : Fin d → Fin d → ℂ, (∀ i, v i ∈ tangentVectors Tβ z) →
    ∃ c : ℝ, ν z v = c * Complex.exp ((Real.pi * gβ z : ℝ) * Complex.I)

/-- The map `u` of the strip meets `D` at most at the inner points `P`, where the volume forms `ν`
have poles along it; each point is repeated as often as the order of the pole. -/
structure HasPoles (D : Set X) (ν : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ) (u : ℝ × ℝ → X)
    (P : Multiset (ℝ × ℝ)) : Prop where
  mem_Ioo : ∀ p ∈ P, p.1 ∈ Ioo (0 : ℝ) 1
  mem_of_mem : ∀ q ∈ strip, u q ∈ D → q ∈ P
  exists_tendsto : ∀ p ∈ P, ∃ (ν' : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ) (f : ℝ × ℝ → ℂ) (l : ℂ),
    IsContinuousVolumeAt ν' (u p) ∧ ν' (u p) ≠ 0 ∧ l ≠ 0 ∧ Tendsto f (𝓝[≠] p) (𝓝 l) ∧
      ∀ᶠ q in 𝓝[≠] p, ((q.1 + q.2 * Complex.I) - (p.1 + p.2 * Complex.I) : ℂ) ^ P.count p •
        ν (u q) = f q • ν' (u q)

/-- Volume forms without poles. -/
theorem IsPhasedPair.isPhasedPairOff {ν : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {Tα Tβ : Set X}
    {gα gβ : X → ℝ} (h : IsPhasedPair ν Tα Tβ gα gβ) :
    IsPhasedPairOff ∅ ν Tα Tβ gα gβ :=
  ⟨fun z _ _ => (h.continuousOn z).continuousAt (((isOpen_extChartAt_target z).prod
    isOpen_univ).mem_nhds ⟨mem_extChartAt_target z, mem_univ _⟩), fun z _ => h.ne_zero z,
    fun _ _ => notMem_empty _, fun _ _ => notMem_empty _, h.continuousOn_fst, h.continuousOn_snd,
    h.phase_fst, h.phase_snd⟩

theorem hasPoles_empty (ν : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ) (u : ℝ × ℝ → X) :
    HasPoles ∅ ν u 0 := by
  constructor <;> simp

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {r : StripRep d X}
  {φ : WhitneyClass Tα Tβ x y} {ν : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {gα gβ : X → ℝ}
  {Bm Bp : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θm θp : Fin d → ℝ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The volume form of the frame and the gauge, in a chart. -/
theorem volume_frame {z : X} {q : ℝ × ℝ} (hq : r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ν (r.map q) (fun i => (r.frame q * G q) (Pi.single i 1)) = volumeInChart ν z
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q),
        fun i => (r.frameInChart z q * G q) (Pi.single i 1)) := by
  rw [volumeInChart]
  simp only
  rw [(extChartAt 𝓘(ℝ, Fin d → ℂ) z).left_inv hq]
  exact congrArg _ (funext fun i => (DFunLike.congr_fun (Ring.inverse_mul_cancel _
    (isUnit_chartDeriv (d := d) hq)) (r.frame q (G q (Pi.single i 1)))).symm)

/-- The volume form of the frame and the gauge is continuous. -/
theorem continuousWithinAt_volume_frame {q₀ : ℝ × ℝ} (h : IsContinuousVolumeAt ν (r.map q₀))
    (hr : r.IsOver φ) (hq₀ : q₀ ∈ strip) (hG : ContinuousWithinAt G strip q₀) :
    ContinuousWithinAt (fun q => ν (r.map q) fun i => (r.frame q * G q) (Pi.single i 1)) strip
      q₀ := by
  set z := r.map q₀ with hz
  obtain ⟨hf, hsrc⟩ := contDiffWithinAt_frameInChart hr (z := z) hq₀ (mem_extChartAt_source z)
  set F : ℝ × ℝ → (Fin d → ℂ) × (Fin d → Fin d → ℂ) := fun q =>
    (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q),
      fun i => (r.frameInChart z q * G q) (Pi.single i 1)) with hF
  have h1 : ContinuousWithinAt F strip q₀ :=
    (contDiffWithinAt_chart_map hr hq₀ (mem_extChartAt_source z)).continuousWithinAt.prodMk
      (continuousWithinAt_pi.2 fun i => (hf.continuousWithinAt.mul hG).clm_apply
        continuousWithinAt_const)
  exact ((h _).comp_continuousWithinAt (f := F) h1).congr_of_eventuallyEq
    (hsrc.mono fun q hq => volume_frame hq) (volume_frame (mem_extChartAt_source z))

/-- At an end the volume form of the frame and the gauge turns with the sum of the speeds. -/
theorem exists_norm_volume_sub_le {z : X} (h : IsContinuousVolumeAt ν z) {σ : ℤˣ}
    (hmap : EndLimit (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ)
    (hsrc : ∃ R, ∀ q ∈ strip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ : Fin d → ℝ} (hB : Commute B (Gauge.mulI d))
    (hG : EndLimit (fun q => r.frameInChart z q * G q) (fun s => B * TR.endRotation θ s) σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ q ∈ strip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      ‖ν (r.map q) (fun i => (r.frame q * G q) (Pi.single i 1)) -
        ν z (fun i => B (Pi.single i 1)) * Complex.exp ((q.1 * ∑ k, θ k : ℝ) * Complex.I)‖ ≤ ε := by
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z with he
  set V : ℝ → Fin d → Fin d → ℂ := fun s i => (B * TR.endRotation θ s) (Pi.single i 1) with hV
  have hVc : Continuous V := continuous_pi fun i =>
    (continuous_const.mul (TR.contDiff_endRotation θ (n := 0)).continuous).clm_apply
      continuous_const
  have hK : IsCompact ((fun s => (e z, V s)) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image (continuous_const.prodMk hVc)
  have hcont : ∀ a ∈ (fun s => (e z, V s)) '' Icc (0 : ℝ) 1,
      ContinuousAt (volumeInChart ν z) a := by
    rintro _ ⟨s, -, rfl⟩
    exact h _
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt _ hcont (Metric.dist_mem_uniformity hε))
  obtain ⟨R₀, hR₀⟩ := hsrc
  obtain ⟨R₁, hR₁⟩ := hmap.exists_norm_sub_le (half_pos hδ)
  obtain ⟨R₂, hR₂⟩ := hG.exists_norm_sub_le (half_pos hδ)
  refine ⟨max R₀ (max R₁ R₂), fun q hq hqR => ?_⟩
  have hq₀ := hR₀ q hq ((le_max_left _ _).trans hqR)
  have hq₁ := hR₁ q hq (((le_max_left _ _).trans (le_max_right _ _)).trans hqR)
  have hq₂ := hR₂ q hq (((le_max_right _ _).trans (le_max_right _ _)).trans hqR)
  have hz : volumeInChart ν z (e z, V q.1) =
      ν z (fun i => B (Pi.single i 1)) * Complex.exp ((q.1 * ∑ k, θ k : ℝ) * Complex.I) := by
    rw [← volume_rotation (ν z) hB θ q.1, volumeInChart]
    simp only [he]
    rw [extChartAt_to_inv, show chartDeriv z z = (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) from
      mfderiv_extChartAt_self, Ring.inverse_one]
    rfl
  rw [volume_frame hq₀, ← hz, ← dist_eq_norm, dist_comm]
  refine (hδK (lt_of_le_of_lt ?_ (half_lt_self hδ)) ⟨q.1, hq.1, rfl⟩).le
  rw [Prod.dist_eq, max_le_iff, dist_comm, dist_eq_norm, dist_comm, dist_pi_le_iff (half_pos hδ).le]
  refine ⟨hq₁, fun i => ?_⟩
  rw [dist_eq_norm, ← sub_apply]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hq₂ (?_ : _ ≤ (1 : ℝ))
    (norm_nonneg _) (half_pos hδ).le)).trans (mul_one _).le
  rw [Pi.norm_single, norm_one]

/-- **The speeds of a gauge** change by the change of the gradings along the edges and by one turn
at each pole. -/
theorem IsPhasedPairOff.sum_sub_sum {D : Set X} (h : IsPhasedPairOff D ν Tα Tβ gα gβ)
    {P : Multiset (ℝ × ℝ)} (hP : HasPoles D ν r.map P) (hr : r.IsOver φ)
    (hG : IsStripGauge r x y Bm Bp θm θp G) (hx : IsEndBasis Tα Tβ x Bm θm)
    (hy : IsEndBasis Tα Tβ y Bp θp) :
    ∑ k, θp k - ∑ k, θm k =
      Real.pi * gα y - Real.pi * gα x - (Real.pi * gβ y - Real.pi * gβ x) +
        P.card * (2 * Real.pi) := by
  obtain ⟨Rm, lm, hsrcm, -, hmapm, -, -⟩ := exists_rep_end hr hr.2.2.2.2.2.1
  obtain ⟨Rp, lp, hsrcp, -, hmapp, -, -⟩ := exists_rep_end hr hr.2.2.2.2.2.2
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  have hedge : ∀ {T : Set X} {g : X → ℝ} {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → (∀ t, r.map (c, t) ∈ T) →
      ContinuousOn g T → Continuous fun t => Real.pi * g (r.map (c, t)) := fun hc hT hg =>
    continuous_const.mul (hg.comp_continuous ((continuousOn_map hr).comp_continuous
      (continuous_const.prodMk continuous_id) fun t => ⟨hc, mem_univ _⟩) hT)
  have hbot : ∀ {T : Set X} {g : X → ℝ} {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → (∀ t, r.map (c, t) ∈ T) →
      ContinuousOn g T → x ∈ T →
      Tendsto (fun t => Real.pi * g (r.map (c, t))) atBot (𝓝 (Real.pi * g x)) :=
    fun {T g c} hc hT hg hxT => by
      have h1 := (tendsto_map hc hmapm ⟨Rm, hsrcm⟩).1.comp tendsto_neg_atBot_atTop
      have h2 := tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall fun t => hT _⟩
      simpa using ((hg x hxT).tendsto.comp h2).const_mul Real.pi
  have htop : ∀ {T : Set X} {g : X → ℝ} {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → (∀ t, r.map (c, t) ∈ T) →
      ContinuousOn g T → y ∈ T →
      Tendsto (fun t => Real.pi * g (r.map (c, t))) atTop (𝓝 (Real.pi * g y)) :=
    fun {T g c} hc hT hg hyT => by
      have h2 := tendsto_nhdsWithin_iff.2 ⟨(tendsto_map hc hmapp ⟨Rp, hsrcp⟩).1,
        .of_forall fun t => hT _⟩
      simpa using ((hg y hyT).tendsto.comp h2).const_mul Real.pi
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hβ : ∀ t, r.map (0, t) ∈ Tβ := fun t => (map_edge_mem hr t).2
  have hα : ∀ t, r.map (1, t) ∈ Tα := fun t => (map_edge_mem hr t).1
  have hsingle : ∀ i : Fin d, (Pi.single i 1 : Fin d → ℂ) ∈ realVectors d := fun i k => by
    by_cases hk : k = i
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  have hxD := h.notMem_fst x hxI.1
  have hyD := h.notMem_fst y hyI.1
  refine speed_sub_speed_of_poles hP.mem_Ioo (fun q hq => ?_)
    (fun q hq hqP => volume_apply_ne_zero (h.ne_zero _ fun hD => hqP (hP.mem_of_mem q hq hD))
      (hG.commute q hq) ((isUnit_frame hr hq).mul (hG.isUnit q hq))) (fun p hp => ?_)
    (hedge h0 hβ h.continuousOn_snd) (hedge h1 hα h.continuousOn_fst)
    (fun t => h.phase_snd _ (hβ t) _ fun i => ?_) (fun t => h.phase_fst _ (hα t) _ fun i => ?_)
    (hbot h0 hβ h.continuousOn_snd hxI.2) (htop h0 hβ h.continuousOn_snd hyI.2)
    (hbot h1 hα h.continuousOn_fst hxI.1) (htop h1 hα h.continuousOn_fst hyI.1)
    (volume_apply_ne_zero (h.ne_zero x hxD) hx.commute hx.isUnit)
    (volume_apply_ne_zero (h.ne_zero y hyD) hy.commute hy.isUnit) (fun ε hε => ?_) (fun ε hε => ?_)
  · exact (continuousWithinAt_volume_frame (h.continuousAt _ fun hD =>
      hq.2 (hP.mem_of_mem q hq.1 hD)) hr hq.1 (hG.contDiffOn.continuousOn q hq.1)).mono sdiff_subset
  · obtain ⟨ν', f, l, hν', hne, hl, hf, heq⟩ := hP.exists_tendsto p hp
    have hps : p ∈ strip := ⟨Ioo_subset_Icc_self (hP.mem_Ioo p hp), mem_univ _⟩
    have hpn : strip ∈ 𝓝 p := prod_mem_nhds (Icc_mem_nhds (hP.mem_Ioo p hp).1 (hP.mem_Ioo p hp).2)
      univ_mem
    have hc := (continuousWithinAt_volume_frame hν' hr hps
      (hG.contDiffOn.continuousOn p hps)).continuousAt hpn
    refine ⟨_, mul_ne_zero hl (volume_apply_ne_zero hne (hG.commute p hps)
      ((isUnit_frame hr hps).mul (hG.isUnit p hps))),
      (hf.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_⟩
    filter_upwards [heq] with q hq
    exact (DFunLike.congr_fun hq _).symm
  · rw [← (hr.2.2.2.2.1 t).2]
    exact mem_image_of_mem _ ((hG.edge (0, t) ⟨h0, mem_univ _⟩ (Or.inl rfl) _).2 (hsingle i))
  · rw [← (hr.2.2.2.2.1 t).1]
    exact mem_image_of_mem _ ((hG.edge (1, t) ⟨h1, mem_univ _⟩ (Or.inr rfl) _).2 (hsingle i))
  · obtain ⟨R, hR⟩ := exists_norm_volume_sub_le (h.continuousAt x hxD) hmapm ⟨Rm, hsrcm⟩
      hx.commute hG.left hε
    filter_upwards [eventually_le_atBot (-R)] with t ht s hs
    exact hR (s, t) ⟨hs, mem_univ _⟩ (by simpa using le_neg.1 ht)
  · obtain ⟨R, hR⟩ := exists_norm_volume_sub_le (h.continuousAt y hyD) hmapp ⟨Rp, hsrcp⟩
      hy.commute hG.right hε
    filter_upwards [eventually_ge_atTop R] with t ht s hs
    exact hR (s, t) ⟨hs, mem_univ _⟩ (by simpa using ht)

/-- The speeds of a gauge change by the change of the gradings along the edges. -/
theorem IsPhasedPair.sum_sub_sum (h : IsPhasedPair ν Tα Tβ gα gβ) (hr : r.IsOver φ)
    (hG : IsStripGauge r x y Bm Bp θm θp G) (hx : IsEndBasis Tα Tβ x Bm θm)
    (hy : IsEndBasis Tα Tβ y Bp θp) :
    ∑ k, θp k - ∑ k, θm k =
      Real.pi * gα y - Real.pi * gα x - (Real.pi * gβ y - Real.pi * gβ x) := by
  simpa using h.isPhasedPairOff.sum_sub_sum (hasPoles_empty ν r.map) hr hG hx hy

/-- The degree of a common point by two gradings and the angles of a complex basis there. -/
def degree (gα gβ : X → ℝ) (θ : Fin d → ℝ) (z : X) : ℝ :=
  gβ z - gα z + ∑ k, Int.fract (θ k / Real.pi)

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **The index by the gradings.** The operator of a strip between two common points is realised by
a Fredholm operator, whose index is the difference of their degrees and two for each pole. -/
theorem IsPhasedPairOff.index_operator {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hflatα : GLUB.IsFlattened (d := d) Tα) (hflatβ : GLUB.IsFlattened (d := d) Tβ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J) {D : Set X} (h : IsPhasedPairOff D ν Tα Tβ gα gβ)
    {P : Multiset (ℝ × ℝ)} (hP : HasPoles D ν r.map P) (hr : r.IsOver φ)
    (hx : IsEndBasis Tα Tβ x Bm θm) (hy : IsEndBasis Tα Tβ y Bp θp) :
    (stripRealisation (d := d) hp hp').Realises (r.operator J)
        (TR.linOperator (lead r J) r.potential) ∧
      (TR.linOperator (lead r J) r.potential : TR.StripSections d p →L[ℝ]
        Lp (Fin d → ℂ) p stripVolume).IsFredholm ∧
      ((TR.linOperator (lead r J) r.potential : TR.StripSections d p →L[ℝ]
        Lp (Fin d → ℂ) p stripVolume).toLinearMap.index : ℝ) =
        degree gα gβ θm x - degree gα gβ θp y + 2 * P.card := by
  have hI' : IsTamedPath Tα Tβ (complexStructurePath (d := d) X) := ⟨hI, fun z => by
    obtain ⟨β, hβ, -, hα, hβ'⟩ := hJ.2 z
    exact ⟨β, hβ, fun s _ v hv => hβ.pos v hv, hα, hβ'⟩⟩
  obtain ⟨G, B, θ, hG, hB, hθ⟩ := exists_stripGauge hflatα hflatβ hI' hr hx hy
  obtain ⟨hF, hind⟩ := hG.isFredholm_index hp hp' hI hJ hr hx hB
  refine ⟨hG.realises hp hp' hI hJ hr hx hB, hF, ?_⟩
  have hsum := h.sum_sub_sum hP hr hG hx hB
  have hfract : ∀ k, Int.fract (θ k / Real.pi) = Int.fract (θp k / Real.pi) := fun k => by
    obtain ⟨n, hn⟩ := hθ k
    rw [hn, add_div, mul_div_assoc, div_self Real.pi_ne_zero, mul_one, Int.fract_add_intCast]
  have hfloor : ∀ ψ : Fin d → ℝ, ((∑ k, ⌊ψ k / Real.pi⌋ : ℤ) : ℝ) =
      (∑ k, ψ k) / Real.pi - ∑ k, Int.fract (ψ k / Real.pi) := fun ψ => by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib, Int.cast_sum]
    exact Finset.sum_congr rfl fun k _ => (Int.self_sub_fract _).symm
  rw [hind, Int.cast_sub, hfloor, hfloor, degree, degree]
  simp only [hfract]
  have hpi := Real.pi_ne_zero
  have : (∑ k, θ k) / Real.pi - (∑ k, θm k) / Real.pi =
      gα y - gα x - (gβ y - gβ x) + 2 * P.card := by
    rw [← sub_div, hsum]
    field_simp
  linarith

/-- The index of strips without poles. -/
theorem index_operator {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hflatα : GLUB.IsFlattened (d := d) Tα) (hflatβ : GLUB.IsFlattened (d := d) Tβ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J) (h : IsPhasedPair ν Tα Tβ gα gβ) (hr : r.IsOver φ)
    (hx : IsEndBasis Tα Tβ x Bm θm) (hy : IsEndBasis Tα Tβ y Bp θp) :
    (stripRealisation (d := d) hp hp').Realises (r.operator J)
        (TR.linOperator (lead r J) r.potential) ∧
      (TR.linOperator (lead r J) r.potential : TR.StripSections d p →L[ℝ]
        Lp (Fin d → ℂ) p stripVolume).IsFredholm ∧
      ((TR.linOperator (lead r J) r.potential : TR.StripSections d p →L[ℝ]
        Lp (Fin d → ℂ) p stripVolume).toLinearMap.index : ℝ) =
        degree gα gβ θm x - degree gα gβ θp y := by
  simpa using h.isPhasedPairOff.index_operator hp hp' hflatα hflatβ hI hJ (hasPoles_empty ν r.map)
    hr hx hy

/-- **The index of strips that are cut out.** The operator has a framing with no unknown and `n`
equations exactly when it is onto and `n` is the difference of the degrees and two for each pole. -/
theorem IsPhasedPairOff.exists_isFraming_operator_iff (hflatα : GLUB.IsFlattened (d := d) Tα)
    (hflatβ : GLUB.IsFlattened (d := d) Tβ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J) {D : Set X} (h : IsPhasedPairOff D ν Tα Tβ gα gβ)
    {P : Multiset (ℝ × ℝ)} (hP : HasPoles D ν r.map P) (hr : r.IsOver φ)
    (hx : IsEndBasis Tα Tβ x Bm θm) (hy : IsEndBasis Tα Tβ y Bp θp) (n : ℕ) :
    (∃ b : StripBorder d, b.m = 0 ∧ b.n = n ∧
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) ↔
    (∀ f ∈ stripTargets d, ∃ u ∈ stripSections d, r.operator J u = f) ∧
      (n : ℝ) = degree gα gβ θm x - degree gα gβ θp y + 2 * P.card := by
  obtain ⟨hR, hF, hi⟩ := h.index_operator two_lt_four four_ne_top hflatα hflatβ hI hJ hP hr hx hy
  refine (exists_isFraming_iff _ hR hF n).trans ?_
  rw [surjective_iff _ hR hF, ← hi]
  refine and_congr_right fun hs => ?_
  rw [LinearMap.index_of_surjective ((surjective_iff _ hR hF).2 hs), Int.cast_natCast,
    Nat.cast_inj, eq_comm]

section CutOut

variable (hflatα : GLUB.IsFlattened (d := d) Tα) (hflatβ : GLUB.IsFlattened (d := d) Tβ)
  (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
  (hJ : IsTamedPath Tα Tβ J) (h : IsPhasedPair ν Tα Tβ gα gβ) (hr : r.IsOver φ)
  (hx : IsEndBasis Tα Tβ x Bm θm) (hy : IsEndBasis Tα Tβ y Bp θp)

include hflatα hflatβ hI hJ h hr hx hy

/-- The index of strips without poles that are cut out. -/
theorem exists_isFraming_operator_iff (n : ℕ) :
    (∃ b : StripBorder d, b.m = 0 ∧ b.n = n ∧
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) ↔
    (∀ f ∈ stripTargets d, ∃ u ∈ stripSections d, r.operator J u = f) ∧
      (n : ℝ) = degree gα gβ θm x - degree gα gβ θp y := by
  simpa using h.isPhasedPairOff.exists_isFraming_operator_iff hflatα hflatβ hI hJ
    (hasPoles_empty ν r.map) hr hx hy n

/-- **Strips with small kernel.** If the operator does not kill more independent sections than the
difference of the degrees, it is onto. -/
theorem surjective_operator_of_independent {N : ℕ}
    (hN : (N : ℝ) = degree gα gβ θm x - degree gα gβ θp y)
    (hker : ∀ ξ : Fin (N + 1) → ℝ × ℝ → Fin d → ℂ,
      (∀ i, ξ i ∈ stripSections d ∧ r.operator J (ξ i) = 0) → ¬ LinearIndependent ℝ ξ) :
    ∀ f ∈ stripTargets d, ∃ u ∈ stripSections d, r.operator J u = f := by
  obtain ⟨hR, hF, hi⟩ := index_operator two_lt_four four_ne_top hflatα hflatβ hI hJ h hr hx hy
  refine (surjective_iff _ hR hF).1 (surjective_of_independent _ hR hF (N := N) ?_ hker)
  rw [← hN] at hi
  exact_mod_cast hi

end CutOut

end SeidelSmith.StripIndex
