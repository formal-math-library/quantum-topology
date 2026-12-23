/-
Coulomb gauge for weak transforms of connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.CoulombPart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.GaugeVariation

/-!
# Coulomb gauge

Let the connection `A` bound a test section with each given covariant derivative, and let its
deformation operator satisfy a Sobolev estimate.  If a weak transform `A + b` of `A₀` is close to
`A` in `L²` and in `L⁴`, then there is one with `d_A^* b = 0`.  It is the nearest one in `L²` among
those with a bound in `L⁴`: the estimates show that this bound holds strictly for the part of `b`
which is orthogonal to the covariant derivatives, so a variation in the direction of the other part
is allowed, and it would decrease the norm.

The right side of the equation for `b` contains the difference of the self-dual curvatures of the
transform and of `A`.  It is small if both connections solve an equation with a small perturbation.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.curvatureDifference F Φ A u`: the difference of
  the self-dual curvatures.
* `FurtherProofs.InstantonKnot.QuaternionBundle.curvatureBracket F A η`: the bracket of the
  self-dual curvature and a section.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsWeakTransform.isWeakSolution_sub`: the equation.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isWeakTransform_isCoclosed`: Coulomb gauge.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (ConvergesLocally FormSpace formBracket memLp_half_formBracket_self
  norm_lie_le selfDualForm selfDualPart)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

/-- The arithmetic of the bound of the orthogonal part. -/
private theorem lt_of_small {K κ ε N ν C₁ δ X : ℝ≥0}
    (hX : X ≤ K * (κ + C₁ * ε + 2 * δ ^ 2 + (N * ε + ν * (δ + X)) + ε))
    (hsmall : K * (κ + (C₁ + N + 1) * ε + 2 * δ ^ 2 + 2 * ν * δ) < δ) : X < δ := by
  rw [← NNReal.coe_lt_coe] at hsmall ⊢
  rw [← NNReal.coe_le_coe] at hX
  push_cast at hX hsmall
  by_contra h
  rw [not_lt] at h
  have h0 : (0 : ℝ) ≤ K * (κ + (C₁ + N + 1) * ε + 2 * δ ^ 2) := by positivity
  have h1 : (K : ℝ) * ν < 1 := by
    by_contra h1
    nlinarith [δ.coe_nonneg]
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- The difference of the transform of the self-dual form `Φ` by `u` and the self-dual curvature of
`A`. -/
def curvatureDifference (F : QuaternionBundle T) (Φ A : M → FormSpace) (u : M → ℍ[ℝ]) (x : M) :
    FormSpace :=
  (WithLp.toLp 2 fun i => star (u x) * Φ x i * u x) - selfDualForm (F.selfDualCurvature A) x

/-- The bracket of the self-dual curvature of `A` and the section `η`. -/
def curvatureBracket (F : QuaternionBundle T) (A : M → FormSpace) (η : M → ℍ[ℝ]) : M → FormSpace :=
  selfDualForm fun i x => ⁅F.selfDualCurvature A i x, η x⁆

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {F : QuaternionBundle T} {A₀ A Φ b ζ : M → FormSpace} {u η : M → ℍ[ℝ]}

/-- The zero section is a covariant jet. -/
theorem isCovariantJet_zero (F : QuaternionBundle T) (A : M → FormSpace) :
    F.IsCovariantJet A 0 0 where
  re_eq_zero _ := rfl
  re_deriv_eq_zero _ _ := rfl
  exists_seq := by
    have h := covForm_smul A isTest_zero.isSmooth (F := F) 0
    rw [zero_smul, zero_smul] at h
    refine ⟨fun _ => 0, fun _ => isTest_zero, .const MemLp.zero, ?_⟩
    simp only [h]
    exact .const MemLp.zero

variable [BoundarylessManifold I M]

/-- The difference of the curvatures is measurable. -/
theorem IsWeakTransform.memLp_curvatureDifference [SigmaCompactSpace M] (hA : F.IsConnection A)
    (hΦ : F.HasSelfDualCurvature A₀ Φ) (hbu : F.IsWeakTransform A₀ A b u)
    (h : eLpNorm (F.curvatureDifference Φ A u) 2 T.volume < ⊤) :
    MemLp (F.curvatureDifference Φ A u) 2 T.volume := by
  obtain ⟨a, -, -, haΦ⟩ := hΦ
  have hu := hbu.isWeakGauge.aestronglyMeasurable
  have hΦm : AEStronglyMeasurable Φ T.volume :=
    PropertyP.aestronglyMeasurable_of_restrict fun K hK => (haΦ K hK).2.1.1
  refine ⟨(PropertyP.aestronglyMeasurable_form fun i => ?_).sub
    (F.isSmooth_selfDualCurvature hA.1).stronglyMeasurable.aestronglyMeasurable, h⟩
  exact ((PropertyP.conjugation.continuous.comp_aestronglyMeasurable hu).mul
    ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hΦm)).mul hu

/-- The bracket of a bounded curvature and a square integrable section. -/
theorem IsCovariantJet.memLp_curvatureBracket (hA : F.IsConnection A) {L : ℝ}
    (hL : ∀ i x, ‖F.selfDualCurvature A i x‖ ≤ L) (hη : F.IsCovariantJet A η ζ) :
    MemLp (F.curvatureBracket A η) 2 T.volume := by
  have hΦ := (F.isSmooth_selfDualCurvature hA.1).stronglyMeasurable.aestronglyMeasurable
    (μ := T.volume)
  have h : ∀ i, MemLp (fun x => F.curvatureBracket A η x i) 2 T.volume := fun i => by
    refine Fin.cases MemLp.zero (fun i => ?_) i
    have hc : AEStronglyMeasurable (F.selfDualCurvature A i) T.volume :=
      (PiLp.continuous_apply 2 _ i.succ).comp_aestronglyMeasurable hΦ
    refine hη.memLp.of_le_mul (c := 2 * L) ((hc.mul hη.memLp.1).sub (hη.memLp.1.mul hc))
      (ae_of_all _ fun x => ?_)
    exact (norm_lie_le _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hL i x) zero_le_two) (norm_nonneg _))
  exact (convergesInMean_piLp (a := fun _ => F.curvatureBracket A η) fun i => .const (h i)).2.1

variable [T2Space M] [SigmaCompactSpace M]

/-- **The equation for the orthogonal part** of the form of a transform. -/
theorem IsWeakTransform.isWeakSolution_sub (hA : F.IsConnection A)
    (hΦ : F.HasSelfDualCurvature A₀ Φ) (hbu : F.IsWeakTransform A₀ A b u)
    (hg : MemLp (fun x => F.curvatureDifference Φ A u x - (1 / 2 : ℝ) • formBracket (b x) (b x)) 2
      T.volume) (hη : F.IsCovariantJet A η ζ) (hE : MemLp (F.curvatureBracket A η) 2 T.volume)
    (horth : F.IsCoclosed A fun x => b x - ζ x) :
    F.values.IsWeakSolution (valueSymbol ℍ[ℝ]) (fun x => b x - ζ x) fun x =>
      F.curvatureDifference Φ A u x - (1 / 2 : ℝ) • formBracket (b x) (b x) -
        F.curvatureBracket A η x - formBracket (A x) (b x - ζ x) := by
  have hloc : ∀ {f : M → FormSpace}, (∀ K : Set M, IsCompact K → MemLp f 2 (T.volume.restrict K)) →
      ∀ K : Set M, IsCompact K → MemLp f 1 (T.volume.restrict K) := fun hf K hK => by
    have : IsFiniteMeasure (T.volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact (hf K hK).mono_exponent one_le_two
  have hlocA : ∀ {f g : M → FormSpace}, MemLp f 2 T.volume → MemLp g 2 T.volume → ∀ K : Set M,
      IsCompact K → MemLp (fun x => g x - selfDualPart (formBracket (A x) (f x))) 1
        (T.volume.restrict K) := fun hf hg => hloc fun K hK => (hg.restrict K).sub
    (selfDualPart.comp_memLp' (convergesInMean_top_bilin formBracket (hA.1.memLp_restrict ∞ hK)
      (.const (hf.restrict K))).2.1)
  have h1 := hbu.isWeakGauge.isWeakSolution hΦ hA hbu.re_eq_zero
  have h2 := F.isWeakSolution_covForm hA.1 (hη.isLocalJet fun K hK => hA.1.memLp_restrict ∞ hK)
  have h3 := h1.sub h2 (hloc fun K _ => hbu.memLp.restrict K)
    (hloc fun K _ => hη.memLp_deriv.restrict K) (hlocA hbu.memLp hg) (hlocA hη.memLp_deriv hE)
  refine horth.isWeakSolution hA (hbu.memLp.sub hη.memLp_deriv) (fun x i => ?_)
    (fun K _ => (hg.sub hE).restrict K) (h3.congr (ae_eq_refl _) (ae_of_all _ fun x => ?_))
  · simp [hbu.re_eq_zero x i, hη.re_deriv_eq_zero x i]
  · simp only [map_sub]
    rw [sub_sub_sub_comm]
    rfl

/-- **Coulomb gauge**: near `A` the transforms of `A₀` contain one in the slice through `A`. -/
theorem exists_isWeakTransform_isCoclosed (hA : F.IsConnection A) {C : ℝ≥0}
    (hC : F.HasPrimitives A C) {L : ℝ} (hL : ∀ i x, ‖F.selfDualCurvature A i x‖ ≤ L)
    (hΦ : F.HasSelfDualCurvature A₀ Φ) {K N ν κ C₁ δ ε : ℝ≥0}
    (hK : ∀ b g, MemLp b 2 T.volume → (∀ x i, (b x i).re = 0) → MemLp g 2 T.volume →
      F.values.IsWeakSolution (valueSymbol ℍ[ℝ]) b (fun x => g x - formBracket (A x) (b x)) →
        eLpNorm b 4 T.volume ≤ K * (eLpNorm g 2 T.volume + eLpNorm b 2 T.volume))
    (hN : ∀ η ζ, F.IsCovariantJet A η ζ → eLpNorm η 2 T.volume ≤ C * eLpNorm ζ 2 T.volume →
      eLpNorm (F.curvatureBracket A η) 2 T.volume ≤
        N * eLpNorm ζ 2 T.volume + ν * eLpNorm ζ 4 T.volume)
    (hκ : ∀ b u, F.IsWeakTransform A₀ A b u → eLpNorm b 2 T.volume ≤ ε →
      eLpNorm b 4 T.volume ≤ δ →
        eLpNorm (F.curvatureDifference Φ A u) 2 T.volume ≤ κ + C₁ * eLpNorm b 2 T.volume)
    (hsmall : K * (κ + (C₁ + N + 1) * ε + 2 * δ ^ 2 + 2 * ν * δ) < δ) {b₀ : M → FormSpace}
    {u₀ : M → ℍ[ℝ]} (h₀ : F.IsWeakTransform A₀ A b₀ u₀) (h2 : eLpNorm b₀ 2 T.volume ≤ ε)
    (h4 : eLpNorm b₀ 4 T.volume ≤ δ) :
    ∃ b u, F.IsWeakTransform A₀ A b u ∧ F.IsCoclosed A b ∧
      eLpNorm b 2 T.volume ≤ eLpNorm b₀ 2 T.volume ∧ eLpNorm b 4 T.volume < δ ∧
      MemLp (fun x => F.curvatureDifference Φ A u x - (1 / 2 : ℝ) • formBracket (b x) (b x)) 2
        T.volume ∧
      F.values.IsWeakSolution (valueSymbol ℍ[ℝ]) b fun x => F.curvatureDifference Φ A u x -
        (1 / 2 : ℝ) • formBracket (b x) (b x) - formBracket (A x) (b x) := by
  set μ := T.volume
  have hAt : ∀ K : Set M, IsCompact K → MemLp A ∞ (μ.restrict K) := fun K hK =>
    hA.1.memLp_restrict ∞ hK
  have hA₀ : ∀ K : Set M, IsCompact K → MemLp A₀ 2 (μ.restrict K) := fun K hK => by
    obtain ⟨a, ha, ha2, haF⟩ := hΦ
    exact (ha2 K hK).2.1
  obtain ⟨b, u, hbu, hb4, hmin⟩ := exists_isWeakTransform_le hA₀
    (fun K hK => hA.1.memLp_restrict 2 hK) h₀ h4
  obtain ⟨η, ζ, hη, hηζ, horth, hpyth⟩ := exists_covariantProjection hAt hC hbu.memLp
  have hb4' : MemLp b 4 μ := ⟨hbu.memLp.1, hb4.trans_lt ENNReal.coe_lt_top⟩
  have hb2 : eLpNorm b 2 μ ≤ eLpNorm b₀ 2 μ := hmin _ _ h₀ h4
  have hD := hκ b u hbu (hb2.trans h2) hb4
  have hD' := hbu.memLp_curvatureDifference hA hΦ (hD.trans_lt
    (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.mul_lt_top ENNReal.coe_lt_top hbu.memLp.2⟩))
  obtain ⟨hP, hP'⟩ := memLp_half_formBracket_self hb4'
  have hE : MemLp (F.curvatureBracket A η) 2 μ := hη.memLp_curvatureBracket hA hL
  have hle : ∀ {x y : ℝ≥0∞}, x ^ 2 ≤ y ^ 2 → x ≤ y := (ENNReal.pow_le_pow_left_iff two_ne_zero).1
  have hz2 : eLpNorm ζ 2 μ ≤ ε := (hle (hpyth ▸ le_add_self)).trans (hb2.trans h2)
  have hb'2 : eLpNorm (fun x => b x - ζ x) 2 μ ≤ ε :=
    (hle (hpyth ▸ le_self_add)).trans (hb2.trans h2)
  have hb' : MemLp (fun x => b x - ζ x) 2 μ := hbu.memLp.sub hη.memLp_deriv
  -- the orthogonal part is small
  have h5 := hK _ _ hb' (fun x i => by simp [hbu.re_eq_zero x i, hη.re_deriv_eq_zero x i])
    ((hD'.sub hP).sub hE) (hbu.isWeakSolution_sub hA hΦ (hD'.sub hP) hη hE horth)
  have hb'4 : MemLp (fun x => b x - ζ x) 4 μ := ⟨hb'.1, h5.trans_lt (ENNReal.mul_lt_top
    ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨((hD'.sub hP).sub hE).2, hb'.2⟩))⟩
  have hζ4 : eLpNorm ζ 4 μ ≤ δ + eLpNorm (fun x => b x - ζ x) 4 μ := by
    have h6 : ζ = b - fun x => b x - ζ x := funext fun x => by simp
    calc eLpNorm ζ 4 μ = eLpNorm (b - fun x => b x - ζ x) 4 μ := congrArg (eLpNorm · 4 μ) h6
      _ ≤ _ := (eLpNorm_sub_le hb4'.1 hb'4.1 (by norm_num)).trans (add_le_add_left hb4 _)
  have hX : eLpNorm (fun x => b x - ζ x) 4 μ < δ := by
    have h6 := h5.trans (mul_le_mul' le_rfl (add_le_add ((eLpNorm_sub_le (hD'.sub hP).1 hE.1
      one_le_two).trans (add_le_add ((eLpNorm_sub_le hD'.1 hP.1 one_le_two).trans (add_le_add
        (hD.trans (add_le_add le_rfl (mul_le_mul' le_rfl (hb2.trans h2))))
        (hP'.trans (mul_le_mul' le_rfl (pow_le_pow_left' hb4 2)))))
        ((hN η ζ hη hηζ).trans (add_le_add (mul_le_mul' le_rfl hz2)
          (mul_le_mul' le_rfl hζ4))))) hb'2))
    rw [← ENNReal.coe_toNNReal hb'4.2.ne] at h6 ⊢
    exact_mod_cast lt_of_small (by exact_mod_cast h6) hsmall
  -- otherwise a variation has smaller norm
  have hζ : ζ =ᵐ[μ] 0 := by
    rw [← eLpNorm_eq_zero_iff hη.memLp_deriv.1 two_ne_zero]
    by_contra hne
    have h6 : eLpNorm (fun x => b x - ζ x) 2 μ < eLpNorm b 2 μ := by
      rw [← ENNReal.pow_lt_pow_left_iff two_ne_zero, hpyth]
      exact ENNReal.lt_add_right (ENNReal.pow_ne_top hb'.2.ne) (pow_ne_zero 2 hne)
    have hζ4' : MemLp ζ 4 μ := ⟨hη.memLp_deriv.1, hζ4.trans_lt
      (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, hb'4.2⟩)⟩
    have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
    obtain ⟨n, hn2, hn4⟩ := ((PropertyP.eventually_eLpNorm_variedForm_lt ENNReal.ofNat_ne_top
      hη.memLp.1 hbu.memLp hη.memLp_deriv hbu.memLp.2.ne le_rfl h6).and
      (PropertyP.eventually_eLpNorm_variedForm_lt ENNReal.ofNat_ne_top hη.memLp.1 hb4' hζ4'
        ENNReal.coe_ne_top hb4 hX)).exists
    exact (hmin _ _ (hbu.variedForm hAt hη _ (hn2.trans hbu.memLp.2)) hn4.le).not_gt hn2
  have hbζ : (fun x => b x - ζ x) =ᵐ[μ] b := hζ.mono fun x hx => by
    simp only [hx, Pi.zero_apply, sub_zero]
  have hcc : F.IsCoclosed A b := fun f hf => by
    rw [← horth f hf]
    exact integral_congr_ae (hbζ.mono fun x hx => by simp only [hx])
  refine ⟨b, u, hbu, hcc, hb2, (eLpNorm_congr_ae hbζ).symm.trans_lt hX, hD'.sub hP, ?_⟩
  have h6 : F.curvatureBracket A 0 = 0 := funext fun x => by
    have h : (fun i x => ⁅F.selfDualCurvature A i x, (0 : M → ℍ[ℝ]) x⁆) = 0 := by
      funext i y
      simp [Ring.lie_def]
    rw [curvatureBracket, h]
    exact PropertyP.selfDualForm_zero x
  have h7 := hbu.isWeakSolution_sub hA hΦ (hD'.sub hP) (F.isCovariantJet_zero A)
    (h6 ▸ MemLp.zero) (by simpa using hcc)
  simpa [h6] using h7

end FurtherProofs.InstantonKnot.QuaternionBundle
