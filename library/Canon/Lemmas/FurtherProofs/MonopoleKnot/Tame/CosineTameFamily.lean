/-
Families of tame perturbations whose parameters are absolutely summable sequences.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.TameFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineTame

/-!
# Families of tame perturbations from integrals of cosines

Let `f p` be gauge invariant integrals of cosines, depending on a parameter `p` in a compact set.
The series with the values `f (p j)` and absolutely summable coefficients is again an integral of
cosines, for a measure which is a series of copies of the given one.  So the gradients of these
series are a family of tame perturbations with parameters in `ℓ¹`.

## Main definition

* `FurtherProofs.MonopoleKnot.seriesMeasure m p ε`: the series of copies of the measure `m`.

## Main result

* `FurtherProofs.MonopoleKnot.IsCosineFamily.exists_tameFamily`: the family.
-/

open scoped Manifold ContDiff Real
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Measure

variable {L V V' : Type*} [MeasurableSpace L] [MeasurableSpace V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {m : Measure V} {p : ℕ → L} {ε : ℕ → ℝ}

/-- The sum of the copies of `m` at the points `p j` with the weights `|ε j|`, marked by a phase for
the sign of `ε j`. -/
def seriesMeasure (m : Measure V) (p : ℕ → L) (ε : ℕ → ℝ) : Measure ((L × ℝ) × V) :=
  .sum fun j => ENNReal.ofReal |ε j| • m.map (Prod.mk (p j, if 0 ≤ ε j then 0 else π))

/-- The total mass of a series of copies. -/
theorem seriesMeasure_univ :
    seriesMeasure m p ε univ = (∑' j, ENNReal.ofReal |ε j|) * m univ := by
  simp only [seriesMeasure, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ,
    ENNReal.tsum_mul_right]

variable [TopologicalSpace L] [OpensMeasurableSpace L] [T2Space L] [SecondCountableTopology L]
  [TopologicalSpace V] [OpensMeasurableSpace V] [T2Space V] [SecondCountableTopology V]
  {K : Set L} (hK : IsCompact K) (hp : ∀ j, p j ∈ K) {K' : Set V} (hK' : IsCompact K')
  [IsFiniteMeasure (seriesMeasure (m.restrict K') p ε)]
include hK hp hK'

/-- Integrals over a series of copies. -/
theorem hasSum_setIntegral_seriesMeasure {F : (L × ℝ) × V → V'} (hF : Continuous F) :
    HasSum (fun j => |ε j| • ∫ s in K', F ((p j, if 0 ≤ ε j then 0 else π), s) ∂m)
      (∫ s in (K ×ˢ Icc 0 π) ×ˢ K', F s ∂seriesMeasure (m.restrict K') p ε) := by
  have hK₁ : IsCompact ((K ×ˢ Icc (0 : ℝ) π) ×ˢ K') := (hK.prod isCompact_Icc).prod hK'
  have h1 : (seriesMeasure (m.restrict K') p ε).restrict ((K ×ˢ Icc 0 π) ×ˢ K') =
      seriesMeasure (m.restrict K') p ε := by
    refine Measure.restrict_eq_self_of_ae_mem ((Measure.ae_sum_iff' hK₁.measurableSet).2 fun j =>
      Measure.ae_smul_measure ((ae_map_iff measurable_prodMk_left.aemeasurable
        hK₁.measurableSet).2 ?_) _)
    filter_upwards [ae_restrict_mem hK'.measurableSet] with s hs
    refine ⟨⟨hp j, ?_⟩, hs⟩
    dsimp only
    split_ifs
    exacts [⟨le_rfl, Real.pi_nonneg⟩, ⟨Real.pi_nonneg, le_rfl⟩]
  have h2 (x : L × ℝ) : ∫ s, F s ∂(m.restrict K').map (Prod.mk x) = ∫ s in K', F (x, s) ∂m :=
    (MeasurableEmbedding.id.prodMk_left x).integral_map F
  have h3 : IntegrableOn F ((K ×ˢ Icc 0 π) ×ˢ K') (seriesMeasure (m.restrict K') p ε) :=
    hF.continuousOn.integrableOn_compact hK₁
  rw [IntegrableOn, h1] at h3
  rw [h1]
  simpa only [seriesMeasure, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), h2]
    using hasSum_integral_measure h3

/-- The integral of the cosines of the marked phases. -/
theorem hasSum_setIntegral_cos {c : L × V → ℝ} (hc : Continuous c) :
    HasSum (fun j => ε j * ∫ s in K', Real.cos (c (p j, s)) ∂m)
      (∫ s in (K ×ˢ Icc 0 π) ×ˢ K', Real.cos (c (s.1.1, s.2) + s.1.2)
        ∂seriesMeasure (m.restrict K') p ε) := by
  have h (r t : ℝ) : |r| * Real.cos (t + if 0 ≤ r then 0 else π) = r * Real.cos t := by
    split_ifs with h
    · rw [abs_of_nonneg h, add_zero]
    · rw [abs_of_neg (not_le.1 h), Real.cos_add_pi, neg_mul_neg]
  simpa only [smul_eq_mul, ← integral_const_mul, h] using
    hasSum_setIntegral_seriesMeasure (m := m) (ε := ε) hK hp hK'
      (F := fun s => Real.cos (c (s.1.1, s.2) + s.1.2)) (by fun_prop)

/-- The integral of multiples of the sines of the marked phases. -/
theorem hasSum_setIntegral_sin {c : L × V → ℝ} (hc : Continuous c) {w : L × V → V'}
    (hw : Continuous w) :
    HasSum (fun j => ε j • ∫ s in K', -Real.sin (c (p j, s)) • w (p j, s) ∂m)
      (∫ s in (K ×ˢ Icc 0 π) ×ˢ K', -Real.sin (c (s.1.1, s.2) + s.1.2) • w (s.1.1, s.2)
        ∂seriesMeasure (m.restrict K') p ε) := by
  have h (r t : ℝ) : |r| * Real.sin (t + if 0 ≤ r then 0 else π) = r * Real.sin t := by
    split_ifs with h
    · rw [abs_of_nonneg h, add_zero]
    · rw [abs_of_neg (not_le.1 h), Real.sin_add_pi, neg_mul_neg]
  simpa only [← integral_smul, smul_smul, mul_neg, h] using
    hasSum_setIntegral_seriesMeasure (m := m) (ε := ε) hK hp hK'
      (F := fun s => -Real.sin (c (s.1.1, s.2) + s.1.2) • w (s.1.1, s.2)) (by fun_prop)

end Measure

section Family

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
include he

/-- **Families of tame perturbations** from integrals of cosines. -/
theorem IsCosineFamily.exists_tameFamily
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) {f : L → MonopoleFloer.Field Y → ℝ} (hf : IsCosineFamily e f) {K : Set L}
    (hK : IsCompact K) {p : ℕ → L} (hp : ∀ j, p j ∈ K)
    (hg : ∀ j, ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x →
      f (p j) (gaugeField he u g x) = f (p j) x) :
    ∃ Q : TameFamily he u (lp (fun _ : ℕ => ℝ) 1),
      ∀ ε, IsGradientOf e (fun x => ∑' j, ε j * f (p j) x) (Q.map ε) := by
  classical
  borelize L
  obtain ⟨n, m, K', c, G, hm, hK', hc, hf⟩ := hf
  -- the gradient may be changed to zero at pairs which are not smooth: then it is linear in `ε`
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : L × (Fin n → ℝ) → MonopoleFloer.Field Y → MonopoleFloer.Field Y,
    ∀ s x, G₀ s x = if IsSmoothField x then G s x else 0 := ⟨_, fun _ _ => rfl⟩
  replace hc : IsPhaseFunction e c G₀ := hc.congr fun s x hx => ⟨rfl, by rw [hG₀, if_pos hx]⟩
  have hc' : IsPhaseFunction e (fun (s : (L × ℝ) × (Fin n → ℝ)) x => c (s.1.1, s.2) x + s.1.2)
      fun s => G₀ (s.1.1, s.2) :=
    ((hc.comp_left (g := fun s : (L × ℝ) × (Fin n → ℝ) => (s.1.1, s.2)) (by fun_prop)).add
      (.const (r := fun s : (L × ℝ) × (Fin n → ℝ) => s.1.2) (by fun_prop))).congr
        fun s x _ => ⟨rfl, (add_zero _).symm⟩
  have hK₁ : IsCompact ((K ×ˢ Icc (0 : ℝ) π) ×ˢ K') := (hK.prod isCompact_Icc).prod hK'
  have hμ (ε : lp (fun _ : ℕ => ℝ) 1) :
      seriesMeasure (m.restrict K') p ε univ = ENNReal.ofReal ‖ε‖ * m K' := by
    have h1 : HasSum (fun j => |ε j|) ‖ε‖ := by simpa using lp.hasSum_norm (by simp) ε
    rw [seriesMeasure_univ, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) h1.summable,
      h1.tsum_eq, Measure.restrict_apply_univ]
  have hfin (ε : lp (fun _ : ℕ => ℝ) 1) : IsFiniteMeasure (seriesMeasure (m.restrict K') p ε) :=
    ⟨by rw [hμ]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK'.measure_lt_top⟩
  have hcx {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) : Continuous fun s => c s x :=
    (hc.contDiff he contDiff_id (isSmoothFamily_const hx)).continuous
  have hcos (ε : lp (fun _ : ℕ => ℝ) 1) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
      HasSum (fun j => ε j * f (p j) x) (∫ s in (K ×ˢ Icc 0 π) ×ˢ K',
        Real.cos (c (s.1.1, s.2) x + s.1.2) ∂seriesMeasure (m.restrict K') p ε) := by
    simpa only [hf _ x hx] using
      hasSum_setIntegral_cos (m := m) (ε := ε) hK hp hK' (hcx hx)
  obtain ⟨q, hq⟩ : ∃ q : lp (fun _ : ℕ => ℝ) 1 → MonopoleFloer.Field Y → MonopoleFloer.Field Y,
    ∀ ε, q ε = cosineGradient (seriesMeasure (m.restrict K') p ε) ((K ×ˢ Icc 0 π) ×ˢ K')
      (fun s x => c (s.1.1, s.2) x + s.1.2) fun s => G₀ (s.1.1, s.2) := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y, ∀ ε x y,
      HasSum (fun j => ε j • (A j x).1 y) ((q ε x).1 y) ∧
        HasSum (fun j => ε j • (A j x).2 y) ((q ε x).2 y) := by
    refine ⟨fun j => cosineGradient m K' (fun s => c (p j, s)) fun s => G₀ (p j, s),
      fun ε x y => ?_⟩
    by_cases hx : IsSmoothField x
    · have h3 : Continuous fun s => fieldFunction (G₀ s x) y := by
        simpa only [one_smul, Function.comp_def] using ((hc.isSmoothFunctionFamily_smul he
          (φ := fun _ => 1) contDiff_const (isSmoothFamily_const hx)).contDiff y).continuous.comp
            (.prodMk_right (0 : ℝ))
      have h4 := hasSum_setIntegral_sin (m := m) (ε := ε) hK hp hK' (hcx hx) h3.fst
      have h5 := hasSum_setIntegral_sin (m := m) (ε := ε) hK hp hK' (hcx hx) h3.snd
      simp only [hq, cosineGradient]
      exact ⟨h4, h5⟩
    · simp [hq, cosineGradient, hG₀, hx, hasSum_zero]
  refine ⟨⟨⟨⟨q, fun ε ε' => funext fun x => Prod.ext (funext fun y => ?_) (funext fun y => ?_)⟩,
    fun r ε => funext fun x => Prod.ext (funext fun y => ?_) (funext fun y => ?_)⟩,
    fun ε => ?_, fun k z hz => ?_⟩, fun ε => ?_⟩
  · exact (hA _ x y).1.unique (by simpa [add_smul] using (hA ε x y).1.add (hA ε' x y).1)
  · exact (hA _ x y).2.unique (by simpa [add_smul] using (hA ε x y).2.add (hA ε' x y).2)
  · exact (hA _ x y).1.unique (by simpa [mul_smul] using (hA ε x y).1.const_smul r)
  · exact (hA _ x y).2.unique (by simpa [mul_smul] using (hA ε x y).2.const_smul r)
  · have h1 := hc'.isTame he hu hK₁ (m := seriesMeasure (m.restrict K') p ε) fun g hg' x hx =>
      (hcos ε (isSmoothField_gaugeField (SeibergWitten.contMDiff_direction he u hu.1 hu.2)
        hg' hx)).unique (by simpa only [hg _ g hg' x hx] using hcos ε hx)
    rwa [← hq] at h1
  · obtain ⟨C, hC⟩ := hc'.exists_pathNormNat_le he hK₁ k hz
    refine ⟨|C| * m.real K', fun ε => ?_⟩
    have h1 : (seriesMeasure (m.restrict K') p ε).real ((K ×ˢ Icc 0 π) ×ˢ K') ≤
        ‖ε‖ * m.real K' := by
      refine (measureReal_mono (subset_univ _)).trans_eq ?_
      rw [measureReal_def, hμ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _),
        measureReal_def]
    have h2 := hC (seriesMeasure (m.restrict K') p ε)
    rw [← hq] at h2
    calc _ ≤ _ := h2
      _ ≤ |C| * (‖ε‖ * m.real K') := mul_le_mul (le_abs_self C) h1 measureReal_nonneg
          (abs_nonneg C)
      _ = _ := by ring
  · have h1 := hc'.isGradientOf_cosineGradient he hK₁ (m := seriesMeasure (m.restrict K') p ε)
    rw [← hq] at h1
    exact fun x h hx hh => (h1 x h hx hh).congr_of_eventuallyEq
      (.of_forall fun r => (hcos ε (isSmoothField_add_smul hx hh r)).tsum_eq)

end Family

end FurtherProofs.MonopoleKnot
