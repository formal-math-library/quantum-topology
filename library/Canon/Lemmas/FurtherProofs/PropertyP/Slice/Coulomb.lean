/-
Coulomb gauge for weak transforms of connections on twisted framed manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Coclosed
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CoulombPart
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.GaugeVariation
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Minimiser

/-!
# Coulomb gauge

Let the connection `A` bound twisted test functions by their covariant derivatives, and let its
deformation operator satisfy a Sobolev estimate.  If a weak transform `A + b` of `A₀` is close to
`A` in `L²` and in `L⁴`, then there is one with `d_A^* b = 0`.  It is the nearest one in `L²` among
those with a bound in `L⁴`: the estimates show that this bound holds strictly for the part of `b`
which is orthogonal to the covariant derivatives, so a variation in the direction of the other part
is allowed, and it would decrease the norm.

The right side of the equation for `b` contains the difference of the self-dual curvatures of the
transform and of `A`.  It is small if both connections solve an equation with a small perturbation.

## Main definitions

* `FurtherProofs.PropertyP.curvatureDifference he F A u`: the difference of the self-dual
  curvatures.
* `FurtherProofs.PropertyP.curvatureBracket he A η`: the bracket of the self-dual curvature and a
  function.

## Main results

* `FurtherProofs.PropertyP.IsWeakTransform.isWeakSolution_sub`: the equation.
* `FurtherProofs.PropertyP.exists_isWeakTransform_isCoclosed`: Coulomb gauge.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The norm of a bracket. -/
theorem norm_lie_le (v w : ℍ[ℝ]) : ‖⁅v, w⁆‖ ≤ 2 * ‖v‖ * ‖w‖ := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul]
  ring

/-- Half of the bracket of a form with itself is the self-dual part of its square. -/
theorem half_formBracket_self (b : FormSpace) : (1 / 2 : ℝ) • formBracket b b =
    WithLp.toLp 2 (Fin.cons 0 fun i => selfDual (fun j k => ⁅b j, b k⁆) i) := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [formBracket_apply_zero, Ring.lie_def]
  · rw [PiLp.smul_apply, formBracket_apply_succ]
    simp only [Fin.cons_succ, selfDual, Ring.lie_def]
    module

/-- **The norm of the square of a form.** -/
theorem norm_half_formBracket_self_le (b : FormSpace) :
    ‖(1 / 2 : ℝ) • formBracket b b‖ ≤ 2 * ‖b‖ ^ 2 := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h1 : ‖b‖ ^ 2 = ‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 + ‖b 2‖ ^ 2 + ‖b 3‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
  have h2 : ∀ i j k l : Fin 4, ‖⁅b i, b j⁆ + ⁅b k, b l⁆‖ ^ 2 ≤
      (2 * ‖b i‖ * ‖b j‖ + 2 * ‖b k‖ * ‖b l‖) ^ 2 := fun i j k l =>
    pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
      (add_le_add (norm_lie_le _ _) (norm_lie_le _ _))) 2
  rw [half_formBracket_self, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Fin.sum_univ_three, h1]
  have h3 := h2 0 1 2 3
  have h4 := h2 0 2 3 1
  have h5 := h2 0 3 1 2
  show ‖(0 : ℍ[ℝ])‖ ^ 2 + (‖⁅b 0, b 1⁆ + ⁅b 2, b 3⁆‖ ^ 2 + ‖⁅b 0, b 2⁆ + ⁅b 3, b 1⁆‖ ^ 2 +
    ‖⁅b 0, b 3⁆ + ⁅b 1, b 2⁆‖ ^ 2) ≤ _
  rw [norm_zero]
  nlinarith [sq_nonneg (‖b 0‖ * ‖b 1‖ - ‖b 2‖ * ‖b 3‖), sq_nonneg (‖b 0‖ * ‖b 2‖ - ‖b 1‖ * ‖b 3‖),
    sq_nonneg (‖b 0‖ * ‖b 3‖ - ‖b 1‖ * ‖b 2‖), sq_nonneg (‖b 0‖ ^ 2), sq_nonneg (‖b 1‖ ^ 2),
    sq_nonneg (‖b 2‖ ^ 2), sq_nonneg (‖b 3‖ ^ 2)]

/-- **The square of a form of class `L⁴`** is square integrable. -/
theorem memLp_half_formBracket_self {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {b : X → FormSpace} (hb : MemLp b 4 μ) :
    MemLp (fun x => (1 / 2 : ℝ) • formBracket (b x) (b x)) 2 μ ∧
      eLpNorm (fun x => (1 / 2 : ℝ) • formBracket (b x) (b x)) 2 μ ≤ 2 * eLpNorm b 4 μ ^ 2 := by
  have h442 : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have h1 : eLpNorm (fun x => (1 / 2 : ℝ) • formBracket (b x) (b x)) 2 μ ≤
      2 * eLpNorm b 4 μ ^ 2 := by
    have h2 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 4) (q := 4) (r := 2) hb.1.norm
      hb.1.norm (fun v w : ℝ => v * w) 1 (ae_of_all _ fun x => by rw [one_mul, nnnorm_mul])
    rw [ENNReal.coe_one, one_mul, eLpNorm_norm, ← sq] at h2
    refine le_trans ?_ (mul_le_mul' le_rfl h2)
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := fun x => ‖b x‖ * ‖b x‖) (c := 2)
      (ae_of_all _ fun x => NNReal.coe_le_coe.1 ?_) 2)
    refine (norm_half_formBracket_self_le (b x)).trans (le_of_eq ?_)
    simp [sq]
  exact ⟨⟨(formBracket.aestronglyMeasurable_comp₂ hb.1 hb.1).const_smul (1 / 2 : ℝ), h1.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.pow_lt_top hb.2))⟩, h1⟩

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
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]} {A₀ A : Fin 4 → M → ℍ[ℝ]}
  {F : Fin 3 → M → ℍ[ℝ]}

/-- The difference of the transform of the self-dual curvature `F` by `u` and the self-dual
curvature of `A`. -/
def curvatureDifference (he : IsLocalFrameOn I E ∞ e univ) (F : Fin 3 → M → ℍ[ℝ])
    (A : Fin 4 → M → ℍ[ℝ]) (u : M → ℍ[ℝ]) : M → FormSpace :=
  selfDualForm fun i x => star (u x) * F i x * u x - selfDualCurvature he A i x

/-- The bracket of the self-dual curvature of `A` and the function `η`. -/
def curvatureBracket (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ]) (η : M → ℍ[ℝ]) :
    M → FormSpace :=
  selfDualForm fun i x => ⁅selfDualCurvature he A i x, η x⁆

omit [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- The zero function is a covariant jet. -/
theorem isCovariantJet_zero (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ])
    (A : Fin 4 → M → ℍ[ℝ]) : IsCovariantJet he q A 0 0 where
  re_eq_zero _ := rfl
  isTwisted := isTwisted_zero
  isCarried := ⟨fun _ => Submodule.zero_mem _, fun g _ => (map_zero (twistForm q g)).symm⟩
  isLocalJet := by
    have h : (fun i x => (0 : M → FormSpace) x i - ⁅A i x, (0 : M → ℍ[ℝ]) x⁆) = fun _ _ => 0 := by
      funext i x
      simp [Ring.lie_def]
    rw [h]
    exact ⟨fun _ _ => MemLp.zero, fun _ _ _ => MemLp.zero, fun i w hw hc => by simp⟩
  exists_seq := by
    have h := covForm_smul (e := e) (I := I) A (φ := 0) contMDiff_const 0
    rw [zero_smul, zero_smul] at h
    refine ⟨fun _ => 0, fun _ => ⟨contMDiff_const, HasCompactSupport.zero, fun _ => rfl,
      isTwisted_zero⟩, .const MemLp.zero, ?_⟩
    simp only [h]
    exact .const MemLp.zero

/-- **The equation for the orthogonal part** of the form of a transform. -/
theorem IsWeakTransform.isWeakSolution_sub (ht : IsTwist e q) (hA : IsConnection I q A)
    (hF : HasSelfDualCurvature he A₀ F) {b : M → FormSpace} {u : M → ℍ[ℝ]}
    (hbu : IsWeakTransform he q A₀ A b u)
    (hg : MemLp (fun x => curvatureDifference he F A u x - (1 / 2 : ℝ) • formBracket (b x) (b x)) 2
      (frameVolume e)) {η : M → ℍ[ℝ]} {ζ : M → FormSpace} (hη : IsCovariantJet he q A η ζ)
    (hE : MemLp (curvatureBracket he A η) 2 (frameVolume e))
    (horth : IsCoclosed e q A fun x => b x - ζ x) :
    IsWeakSolution he deformationSymbol (fun x => b x - ζ x) fun x =>
      curvatureDifference he F A u x - (1 / 2 : ℝ) • formBracket (b x) (b x) -
        curvatureBracket he A η x - deformationPotential he A x (b x - ζ x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  set μ := frameVolume e
  have hloc : ∀ {f : M → FormSpace}, MemLp f 2 μ → ConvergesLocally 1 μ (fun _ => f) f := fun hf =>
    ConvergesLocally.of_two (ConvergesInMean.const hf).convergesLocally
  have hZ := continuous_deformationPotential he fun i => (hA i).1.continuous
  have hlocZ : ∀ {f g : M → FormSpace}, MemLp f 2 μ → MemLp g 2 μ → ConvergesLocally 1 μ
      (fun _ x => g x - selfDualPart (deformationPotential he A x (f x)))
      fun x => g x - selfDualPart (deformationPotential he A x (f x)) := fun hf hg K hK => by
    have h1 := convergesInMean_field (L := fun x => -(selfDualPart ∘L deformationPotential he A x))
      (continuous_const.clm_comp hZ).neg hK ENNReal.one_ne_top (hloc hf K hK)
    exact ((hloc hg K hK).add h1).congr (fun n => ae_of_all _ fun x => (sub_eq_add_neg _ _).symm)
      (ae_of_all _ fun x => (sub_eq_add_neg _ _).symm)
  have h1 := (hbu.isWeakGauge.isWeakSolution hF (fun i => (hA i).1) (fun i => (hA i).2.1)
    hbu.isCarried.mem).congr (h' := fun x => curvatureDifference he F A u x -
      (1 / 2 : ℝ) • formBracket (b x) (b x) - selfDualPart (deformationPotential he A x (b x)))
    (ae_eq_refl _) (ae_of_all _ fun x => by
      refine congrArg (· - _) ?_
      rw [half_formBracket_self]
      ext i : 1
      exact Fin.cases (sub_zero _).symm (fun i => rfl) i)
  have h2 := isWeakSolution_covDeriv (fun i => (hA i).1) hη.isLocalJet
  have h3 := h1.sub h2 (hloc hbu.memLp) (hloc hη.memLp_deriv) (hlocZ hbu.memLp hg)
    (hlocZ hη.memLp_deriv hE)
  refine isWeakSolution_of_orthogonal ht hA (hbu.memLp.sub hη.memLp_deriv)
    ⟨fun x => Submodule.sub_mem _ (hbu.isCarried.mem x) (hη.isCarried.mem x), fun g x => by
      rw [hbu.isCarried.smul, hη.isCarried.smul, map_sub]⟩ horth (hg.sub hE)
    (h3.congr (ae_eq_refl _) (ae_of_all _ fun x => ?_))
  simp only [map_sub]
  rw [sub_sub_sub_comm]
  rfl

omit [T2Space M] [Fintype G] in
/-- The difference of the curvatures is measurable. -/
theorem IsWeakTransform.memLp_curvatureDifference (hA : IsConnection I q A)
    (hF : HasSelfDualCurvature he A₀ F) {b : M → FormSpace} {u : M → ℍ[ℝ]}
    (hbu : IsWeakTransform he q A₀ A b u)
    (h : eLpNorm (curvatureDifference he F A u) 2 (frameVolume e) < ⊤) :
    MemLp (curvatureDifference he F A u) 2 (frameVolume e) := by
  obtain ⟨a, -, -, haF⟩ := hF
  have hu := hbu.isWeakGauge.aestronglyMeasurable
  refine ⟨aestronglyMeasurable_form fun i => ?_, h⟩
  refine Fin.cases aestronglyMeasurable_const (fun i => ?_) i
  exact (((conjugation.continuous.comp_aestronglyMeasurable hu).mul
    (aestronglyMeasurable_of_restrict fun K hK => (haF i K hK).2.1.1)).mul hu).sub
      ((contMDiff_curvature he (fun i => (hA i).1) _ _).continuous.add
        (contMDiff_curvature he (fun i => (hA i).1) _ _).continuous).aestronglyMeasurable

omit [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- The bracket of a bounded curvature and a square integrable function. -/
theorem IsCovariantJet.memLp_curvatureBracket (hA : IsConnection I q A) {L : ℝ}
    (hL : ∀ i x, ‖selfDualCurvature he A i x‖ ≤ L) {η : M → ℍ[ℝ]} {ζ : M → FormSpace}
    (hη : IsCovariantJet he q A η ζ) : MemLp (curvatureBracket he A η) 2 (frameVolume e) := by
  have h : ∀ i, MemLp (fun x => curvatureBracket he A η x i) 2 (frameVolume e) := fun i => by
    refine Fin.cases MemLp.zero (fun i => ?_) i
    have hc : Continuous (selfDualCurvature he A i) :=
      (contMDiff_curvature he (fun i => (hA i).1) _ _).continuous.add
        (contMDiff_curvature he (fun i => (hA i).1) _ _).continuous
    refine hη.memLp.of_le_mul (c := 2 * L) ((hc.aestronglyMeasurable.mul hη.memLp.1).sub
      (hη.memLp.1.mul hc.aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
    exact (norm_lie_le _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hL i x) zero_le_two) (norm_nonneg _))
  exact (convergesInMean_toLp fun i => ConvergesInMean.const (h i)).2.1

/-- **Coulomb gauge**: near `A` the transforms of `A₀` contain one in the slice through `A`. -/
theorem exists_isWeakTransform_isCoclosed (ht : IsTwist e q) (hA : IsConnection I q A) {C : ℝ≥0}
    (hgap : HasGap (I := I) e q A C) {L : ℝ} (hL : ∀ i x, ‖selfDualCurvature he A i x‖ ≤ L)
    (hF : HasSelfDualCurvature he A₀ F) {K N ν κ C₁ δ ε : ℝ≥0}
    (hK : ∀ b g, MemLp b 2 (frameVolume e) → IsCarried (twistForm q) imaginaryForms b →
      MemLp g 2 (frameVolume e) → IsWeakSolution he deformationSymbol b (fun x =>
        g x - deformationPotential he A x (b x)) → eLpNorm b 4 (frameVolume e) ≤
          K * (eLpNorm g 2 (frameVolume e) + eLpNorm b 2 (frameVolume e)))
    (hN : ∀ η ζ, IsCovariantJet he q A η ζ →
      eLpNorm η 2 (frameVolume e) ≤ C * eLpNorm ζ 2 (frameVolume e) →
        eLpNorm (curvatureBracket he A η) 2 (frameVolume e) ≤
          N * eLpNorm ζ 2 (frameVolume e) + ν * eLpNorm ζ 4 (frameVolume e))
    (hκ : ∀ b u, IsWeakTransform he q A₀ A b u → eLpNorm b 2 (frameVolume e) ≤ ε →
      eLpNorm b 4 (frameVolume e) ≤ δ → eLpNorm (curvatureDifference he F A u) 2 (frameVolume e) ≤
        κ + C₁ * eLpNorm b 2 (frameVolume e))
    (hsmall : K * (κ + (C₁ + N + 1) * ε + 2 * δ ^ 2 + 2 * ν * δ) < δ) {b₀ : M → FormSpace}
    {u₀ : M → ℍ[ℝ]} (h₀ : IsWeakTransform he q A₀ A b₀ u₀) (h2 : eLpNorm b₀ 2 (frameVolume e) ≤ ε)
    (h4 : eLpNorm b₀ 4 (frameVolume e) ≤ δ) :
    ∃ b u, IsWeakTransform he q A₀ A b u ∧ IsCoclosed e q A b ∧
      eLpNorm b 2 (frameVolume e) ≤ eLpNorm b₀ 2 (frameVolume e) ∧
      eLpNorm b 4 (frameVolume e) < δ ∧
      MemLp (fun x => curvatureDifference he F A u x - (1 / 2 : ℝ) • formBracket (b x) (b x)) 2
        (frameVolume e) ∧
      IsWeakSolution he deformationSymbol b fun x => curvatureDifference he F A u x -
        (1 / 2 : ℝ) • formBracket (b x) (b x) - deformationPotential he A x (b x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  set μ := frameVolume e
  have hAc : ∀ i, Continuous (A i) := fun i => (hA i).1.continuous
  have hA₀ : ∀ i (K : Set M), IsCompact K → MemLp (A₀ i) 2 (μ.restrict K) := fun i K hK => by
    obtain ⟨a, ha, ha2, haF⟩ := hF
    exact (ha2 i K hK).2.1
  obtain ⟨b, u, hbu, hb4, hmin⟩ := exists_isWeakTransform_le ht hA₀
    (fun i K hK => memLp_restrict_of_continuous he (hAc i) 2 hK) h₀ h4
  obtain ⟨η, ζ, hη, hηζ, horth, hpyth⟩ := exists_covariantProjection ht he hA hgap hbu.memLp
  have hb4' : MemLp b 4 μ := ⟨hbu.memLp.1, hb4.trans_lt ENNReal.coe_lt_top⟩
  have hb2 : eLpNorm b 2 μ ≤ eLpNorm b₀ 2 μ := hmin _ _ h₀ h4
  have hD := hκ b u hbu (hb2.trans h2) hb4
  have hD' := hbu.memLp_curvatureDifference hA hF (hD.trans_lt
    (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.mul_lt_top ENNReal.coe_lt_top hbu.memLp.2⟩))
  obtain ⟨hP, hP'⟩ := memLp_half_formBracket_self hb4'
  have hE : MemLp (curvatureBracket he A η) 2 μ := hη.memLp_curvatureBracket hA hL
  have hle : ∀ {x y : ℝ≥0∞}, x ^ 2 ≤ y ^ 2 → x ≤ y := (ENNReal.pow_le_pow_left_iff two_ne_zero).1
  have hz2 : eLpNorm ζ 2 μ ≤ ε := (hle (hpyth ▸ le_add_self)).trans (hb2.trans h2)
  have hb'2 : eLpNorm (fun x => b x - ζ x) 2 μ ≤ ε :=
    (hle (hpyth ▸ le_self_add)).trans (hb2.trans h2)
  have hb' : MemLp (fun x => b x - ζ x) 2 μ := hbu.memLp.sub hη.memLp_deriv
  -- the orthogonal part is small
  have h5 := hK _ _ hb' ⟨fun x => Submodule.sub_mem _ (hbu.isCarried.mem x) (hη.isCarried.mem x),
    fun g x => by rw [hbu.isCarried.smul, hη.isCarried.smul, map_sub]⟩ ((hD'.sub hP).sub hE)
    (hbu.isWeakSolution_sub ht hA hF (hD'.sub hP) hη hE horth)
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
    obtain ⟨n, hn2, hn4⟩ := ((eventually_eLpNorm_variedForm_lt ENNReal.ofNat_ne_top hη.memLp.1
      hbu.memLp hη.memLp_deriv hbu.memLp.2.ne le_rfl h6).and (eventually_eLpNorm_variedForm_lt
        ENNReal.ofNat_ne_top hη.memLp.1 hb4' hζ4' ENNReal.coe_ne_top hb4 hX)).exists
    refine (hmin _ _ ⟨⟨aestronglyMeasurable_variedForm hη.memLp.1 hbu.memLp.1 hη.memLp_deriv.1 _,
      hn2.trans hbu.memLp.2⟩, isCarried_variedForm ht hη.re_eq_zero hη.isTwisted hη.isCarried
        hbu.isCarried _, hbu.isWeakGauge.mul_cayley ht hη _⟩ hn4.le).not_gt hn2
  have hbζ : (fun x => b x - ζ x) =ᵐ[μ] b := hζ.mono fun x hx => by
    simp only [hx, Pi.zero_apply, sub_zero]
  have hcc : IsCoclosed e q A b := fun f hf => by
    rw [← horth f hf]
    exact integral_congr_ae (hbζ.mono fun x hx => by simp only [hx])
  refine ⟨b, u, hbu, hcc, hb2, (eLpNorm_congr_ae hbζ).symm.trans_lt hX, hD'.sub hP, ?_⟩
  have h6 : curvatureBracket he A 0 = 0 := funext fun x => by
    have h : (fun i x => ⁅selfDualCurvature he A i x, (0 : M → ℍ[ℝ]) x⁆) = 0 := by
      funext i y
      simp [Ring.lie_def]
    rw [curvatureBracket, h]
    exact selfDualForm_zero x
  have h7 := hbu.isWeakSolution_sub ht hA hF (hD'.sub hP) (isCovariantJet_zero he q A)
    (h6 ▸ MemLp.zero) (by simpa using hcc)
  simpa [h6] using h7

end FurtherProofs.PropertyP
