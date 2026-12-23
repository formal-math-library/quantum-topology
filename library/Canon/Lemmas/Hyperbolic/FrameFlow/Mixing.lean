import Canon.Lemmas.Hyperbolic.FrameFlow.Decay
import Canon.Lemmas.Hyperbolic.FrameFlow.Density

/-!
# Exponential mixing of the frame flow on compact quotients of `SL(2, ℂ)`

For a discrete cocompact subgroup `Γ` of `SL(2, ℂ)`, the correlations of smooth functions on
`G ⧸ Γ` along the frame flow converge exponentially fast to the product of the means, uniformly
in their `C²` norms.

## Main results

* `Hyperbolic.FrameFlow.exists_exponential_mixing`
-/

noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped RealInnerProductSpace

namespace Hyperbolic.FrameFlow

variable {Γ : Subgroup G} [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)]

omit [CompactSpace (G ⧸ Γ)] [DiscreteTopology Γ] in
lemma derivLin_const (X₀ : Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ) :
    derivLin X₀ (⟨fun _ => c, const_mem_smoothFunctions c⟩ : smoothFunctions (G ⧸ Γ)) = 0 :=
  Subtype.ext <| funext fun q => by
    show fderiv ℝ (fun _ : Matrix (Fin 2) (Fin 2) ℂ => c) 1 X₀ = 0
    simp

/-- The `C²` norm of a smooth function: supremum norms of the derivatives of order at most two. -/
def smoothNorm (φ : smoothFunctions (G ⧸ Γ)) : ℝ :=
  ‖toContMap φ‖ + ∑ i, ‖toContMap (derivLin (SmoothRep.lieBasis i) φ)‖ +
    ∑ i, ∑ j,
      ‖toContMap (derivLin (SmoothRep.lieBasis i) (derivLin (SmoothRep.lieBasis j) φ))‖

lemma smoothNorm_nonneg (φ : smoothFunctions (G ⧸ Γ)) : 0 ≤ smoothNorm φ := by
  unfold smoothNorm; positivity

variable [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] (ν : Measure (G ⧸ Γ)) [IsFiniteMeasure ν]

lemma inner_contToL2 (f g : C(G ⧸ Γ, ℝ)) : ⟪contToL2 ν f, contToL2 ν g⟫ = ∫ x, f x * g x ∂ν := by
  rw [ContinuousMap.inner_toLp]
  simp [mul_comm]

lemma inner_one_contToL2 (f : C(G ⧸ Γ, ℝ)) : ⟪oneL2 ν, contToL2 ν f⟫ = ∫ x, f x ∂ν := by
  rw [oneL2, inner_contToL2]; simp

lemma inner_oneL2_self : ⟪oneL2 ν, oneL2 ν⟫ = ν.real univ := by
  rw [oneL2, inner_contToL2]; simp

variable [SMulInvariantMeasure G (G ⧸ Γ) ν] [ν.IsOpenPosMeasure]

/-- The smooth function minus its mean. -/
def centre (φ : smoothFunctions (G ⧸ Γ)) : meanZeroSmooth ν :=
  ⟨φ - ⟨fun _ => (∫ x, toContMap φ x ∂ν) / ν.real univ, const_mem_smoothFunctions _⟩, by
    rw [mem_meanZeroSmooth, mem_meanZeroL2, inner_one_contToL2]
    show ∫ x, toContMap φ x - (∫ x, toContMap φ x ∂ν) / ν.real univ ∂ν = 0
    rw [integral_sub ((toContMap φ).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _), integral_const, smul_eq_mul]
    rcases eq_or_ne (ν.real univ) 0 with h | h
    · have h' : ν = 0 := Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff).1 h)
      simp [h, h']
    · rw [mul_div_cancel₀ _ h, sub_self]⟩

lemma coe_smoothToL2_centre (φ : smoothFunctions (G ⧸ Γ)) :
    (smoothToL2 ν (centre ν φ) : Lp ℝ 2 ν) =
      contToL2 ν (toContMap φ) - ((∫ x, toContMap φ x ∂ν) / ν.real univ) • oneL2 ν := by
  rw [coe_smoothToL2, centre, map_sub, map_sub, oneL2, ← map_smul]
  congr 2
  ext q
  simp

lemma inner_translMeanZero_centre (φ ψ : smoothFunctions (G ⧸ Γ)) (g : G) :
    ⟪translMeanZero ν g (smoothToL2 ν (centre ν φ)), smoothToL2 ν (centre ν ψ)⟫ =
      (∫ x, (φ : G ⧸ Γ → ℝ) (g⁻¹ • x) * (ψ : G ⧸ Γ → ℝ) x ∂ν) -
        (∫ x, (φ : G ⧸ Γ → ℝ) x ∂ν) * (∫ x, (ψ : G ⧸ Γ → ℝ) x ∂ν) / ν.real univ := by
  set b := (∫ x, toContMap ψ x ∂ν) / ν.real univ
  have hmem : ⟪translL2 ν g (smoothToL2 ν (centre ν φ) : Lp ℝ 2 ν), oneL2 ν⟫ = 0 := by
    rw [real_inner_comm]
    exact (mem_meanZeroL2 ν).1 (translL2_mem ν g (smoothToL2 ν (centre ν φ)).2)
  show ⟪translL2 ν g (smoothToL2 ν (centre ν φ) : Lp ℝ 2 ν),
    (smoothToL2 ν (centre ν ψ) : Lp ℝ 2 ν)⟫ = _
  rw [coe_smoothToL2_centre ν ψ, inner_sub_right, real_inner_smul_right, hmem, mul_zero, sub_zero,
    coe_smoothToL2_centre ν φ, map_sub, map_smul, translL2_one_fun, inner_sub_left,
    real_inner_smul_left, translL2_contToL2, inner_contToL2, inner_one_contToL2, div_mul_eq_mul_div]
  rfl

lemma norm_contToL2_le (f : C(G ⧸ Γ, ℝ)) : ‖contToL2 ν f‖ ≤ ‖contToL2 ν‖ * ‖f‖ :=
  (contToL2 ν).le_opNorm f

lemma norm_smoothToL2_centre_le (φ : smoothFunctions (G ⧸ Γ)) :
    ‖smoothToL2 ν (centre ν φ)‖ ≤ ‖contToL2 ν‖ * ‖toContMap φ‖ := by
  refine le_trans ?_ (norm_contToL2_le ν (toContMap φ))
  set v := smoothToL2 ν (centre ν φ)
  set a := (∫ x, toContMap φ x ∂ν) / ν.real univ
  have hsplit : contToL2 ν (toContMap φ) = (v : Lp ℝ 2 ν) + a • oneL2 ν := by
    rw [coe_smoothToL2_centre, sub_add_cancel]
  have hort : ⟪(v : Lp ℝ 2 ν), a • oneL2 ν⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, (mem_meanZeroL2 ν).1 v.2, mul_zero]
  rw [hsplit, Submodule.coe_norm]
  refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_
  rw [norm_add_sq_eq_norm_sq_add_norm_sq_real hort]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

lemma coreDeriv_centre (X₀ : Matrix (Fin 2) (Fin 2) ℂ) (φ : smoothFunctions (G ⧸ Γ)) :
    coreDeriv ν X₀ (smoothEquiv ν (centre ν φ)) =
      smoothEquiv ν ⟨derivLin X₀ φ, derivLin_mem ν X₀ φ⟩ := by
  rw [coreDeriv_smoothEquiv]
  refine congrArg _ (Subtype.ext ?_)
  show derivLin X₀ (φ - _) = derivLin X₀ φ
  rw [map_sub, derivLin_const, sub_zero]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] {F : Set G}

/-- Exponential decay of correlations for an invariant measure induced from Haar measure. -/
theorem exists_exponential_mixing_of_eq (hF : IsFundamentalDomain Γ.op F μ)
    (hν : ν = quotientMeasure μ Γ F) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧ ∀ (φ ψ : smoothFunctions (G ⧸ Γ)) (t : ℝ), 0 ≤ t →
      |(∫ x, (φ : G ⧸ Γ → ℝ) ((flow t)⁻¹ • x) * (ψ : G ⧸ Γ → ℝ) x ∂ν) -
          (∫ x, (φ : G ⧸ Γ → ℝ) x ∂ν) * (∫ x, (ψ : G ⧸ Γ → ℝ) x ∂ν) / ν.real univ| ≤
        C * smoothNorm φ * smoothNorm ψ * Real.exp (-(q * t)) := by
  obtain ⟨C, q, hC, hq, h⟩ := (l2Rep ν (dense_range_smoothToL2 Γ ν)).exists_abs_inner_rep_flow_le_exp
    (fun x hx => eq_zero_of_translMeanZero_eq μ ν hF hν hx)
    (fun U hU => exists_isCompactOperator_meanZero μ ν hF hν hU)
  set c := ‖contToL2 ν‖
  have hN : ∀ φ, (l2Rep ν (dense_range_smoothToL2 Γ ν)).sobolev (smoothEquiv ν (centre ν φ)) ≤
      c * smoothNorm φ := fun φ => by
    simp only [SmoothRep.sobolev, smoothNorm, mul_add, Finset.mul_sum]
    refine add_le_add (add_le_add (norm_smoothToL2_centre_le ν φ) (Finset.sum_le_sum fun i _ => ?_))
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    · show ‖((coreDeriv ν _ (smoothEquiv ν (centre ν φ))) : meanZeroL2 ν)‖ ≤ _
      rw [coreDeriv_centre]
      exact norm_contToL2_le ν _
    · show ‖((coreDeriv ν _ (coreDeriv ν _ (smoothEquiv ν (centre ν φ)))) : meanZeroL2 ν)‖ ≤ _
      rw [coreDeriv_centre, coreDeriv_smoothEquiv]
      exact norm_contToL2_le ν _
  refine ⟨C * (c * c), q, by positivity, hq, fun φ ψ t ht => ?_⟩
  rw [← inner_translMeanZero_centre]
  refine (h (smoothEquiv ν (centre ν φ)) (smoothEquiv ν (centre ν ψ)) t ht).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc _ ≤ C * (c * smoothNorm φ) * (c * smoothNorm ψ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hN φ) hC) (hN ψ) (SmoothRep.sobolev_nonneg _ _)
          (by have := smoothNorm_nonneg φ; positivity)
    _ = _ := by ring

omit [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] in
/-- **Exponential mixing of the frame flow.** -/
theorem exists_exponential_mixing [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (hF : IsFundamentalDomain Γ.op F μ) (hfin : μ F < ⊤) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧ ∀ (φ ψ : smoothFunctions (G ⧸ Γ)) (t : ℝ), 0 ≤ t →
      |(∫ x, (φ : G ⧸ Γ → ℝ) ((flow t)⁻¹ • x) * (ψ : G ⧸ Γ → ℝ) x ∂quotientMeasure μ Γ F) -
          (∫ x, (φ : G ⧸ Γ → ℝ) x ∂quotientMeasure μ Γ F) *
            (∫ x, (ψ : G ⧸ Γ → ℝ) x ∂quotientMeasure μ Γ F) / μ.real F| ≤
        C * smoothNorm φ * smoothNorm ψ * Real.exp (-(q * t)) := by
  haveI := isFiniteMeasure_quotientMeasure μ (Γ := Γ) hfin
  haveI := smulInvariantMeasure_quotientMeasure μ hF
  haveI := isOpenPosMeasure_quotientMeasure μ hF
  have hV : (quotientMeasure μ Γ F).real univ = μ.real F := by
    simp [measureReal_def, quotientMeasure_apply μ MeasurableSet.univ]
  simpa only [hV] using exists_exponential_mixing_of_eq (quotientMeasure μ Γ F) μ hF rfl

end Hyperbolic.FrameFlow
