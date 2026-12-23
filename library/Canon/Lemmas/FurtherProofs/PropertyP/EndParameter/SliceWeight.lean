/-
Weights which differ from end to end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.WeightFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceConnection

/-!
# Weights which differ from end to end

The slices of a product end need not be connected.  Let `p` be an invariant function on them which
is constant on each component, and let the differential of a function `ρ` be that of the time
multiplied by `p` far out.  Then the part of order zero which belongs to the weight `exp ρ` is the
multiplication by `p` on the slices.

## Main definition

* `FurtherProofs.PropertyP.sliceMultiple`: the multiplication by a function on the slices.

## Main result

* `FurtherProofs.PropertyP.IsProductEnd.hasSliceLimit_gradientTerm`
-/

open Set MeasureTheory Manifold Filter
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {p : N → ℝ}

/-- The multiples of the identity by a continuous function are bounded. -/
theorem memLp_top_multiple (hf : IsLocalFrameOn J E' ∞ f univ) (hp : Continuous p) :
    MemLp (fun y => p y • ContinuousLinearMap.id ℝ FormSpace) ∞ (frameVolume f) := by
  have := SeibergWitten.secondCountableTopology_of_compact hf
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hp.continuousOn
  refine memLp_top_of_bound (f := fun y => p y • ContinuousLinearMap.id ℝ FormSpace)
    (hp.aestronglyMeasurable.smul_const _) C (ae_of_all _ fun x =>
      ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC x (mem_univ x))) fun v => ?_)
  rw [_root_.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x (mem_univ x)) (norm_nonneg v)

omit [TopologicalSpace N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] in
/-- The multiples of the identity by an invariant function are compatible with the actions. -/
theorem isTwistedField_multiple (hpG : ∀ (g : G) (y : N), p (g • y) = p y) :
    IsTwistedField (fun y => p y • ContinuousLinearMap.id ℝ FormSpace) (twistForm q) imaginaryForms
      (twistForm q) imaginaryForms :=
  ⟨fun y v hv => imaginaryForms.smul_mem (p y) hv, fun g y v => by
    rw [hpG]
    exact (map_smul (twistForm q g) (p y) v).symm⟩

/-- The multiplication by an invariant function on the slices. -/
def sliceMultiple (q : G → ℍ[ℝ]) (hf : IsLocalFrameOn J E' ∞ f univ) (hp : Continuous p)
    (hpG : ∀ (g : G) (y : N), p (g • y) = p y) :
    ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) :=
  twistedField (frameVolume f) _ (memLp_top_multiple hf hp) (isTwistedField_multiple hpG)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [BoundarylessManifold J N] [T2Space N] [MulAction G M] [Fintype G]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ ρ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **The weight on the slices.** -/
theorem IsProductEnd.hasSliceLimit_gradientTerm (h : IsProductEnd G f e τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hρ : IsWeightFunction e G ρ) (hp : Continuous p)
    (hpG : ∀ (g : G) (y : N), p (g • y) = p y) {T : ℝ}
    (hρp : ∀ x, T < τ x → ∀ k, frameDeriv e k ρ x = p (j.symm x).2 * frameDeriv e k τ x) :
    h.HasSliceLimit hf he ht ht' (gradientTerm ht he hρ) (sliceMultiple q hf hp hpG) := by
  refine h.hasSliceLimit_twistedField hf he ht ht' (hρ.memLp_top he) (hρ.isTwistedField ht)
    (hp.smul continuous_const) _ _ (fun y v w => by
      simp [real_inner_smul_left, real_inner_smul_right]) fun ε hε => ⟨max T 0, fun x hx => ?_⟩
  have hx0 := (le_max_right _ _).trans_lt hx
  obtain ⟨y, hy⟩ := h.exists_eq hx0
  have h2 : j.symm x = (τ x, y) := by
    rw [← hy, j.left_inv (h.mem_source (by exact hy.symm ▸ hx0)), hy]
  have h3 : ∀ k, frameDeriv e k ρ x = p y * R y 0 k := fun k => by
    have h3 := h.isProductPart.frameDeriv_time (p := (τ x, y)) hx0 k
    rw [hy] at h3
    rw [hρp x ((le_max_left _ _).trans_lt hx), h3, h2]
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
  refine (le_of_eq ?_).trans (mul_nonneg hε.le (norm_nonneg v))
  rw [norm_eq_zero, _root_.sub_apply, sub_eq_zero, h2]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, symbolAt, FunLike.coe_sum,
    Finset.sum_apply, map_smul, map_sum, h3, formTurn_deformationSymbol (h.turn_mem y), mul_smul]
  rw [← Finset.smul_sum]
  congr 1
  simp only [Finset.smul_sum (r := R y 0 _), smul_smul (R y 0 _)]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_row_mul_row (h.turn_mem y), ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, deformationSymbol_zero]
  rfl

end FurtherProofs.PropertyP
