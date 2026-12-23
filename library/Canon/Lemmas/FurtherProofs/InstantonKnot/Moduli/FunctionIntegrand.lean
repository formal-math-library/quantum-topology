/-
Products of functions and forms on a space of connections under the integral.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.IrreducibleSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.FunctionForm

/-!
# Integrals of products with functions

Forms which can be integrated over solutions are closed under sums and under products with smooth
gauge invariant functions.  Where its integral converges, a form may be multiplied with bounded
functions, and the limit of the integrals is the integral of the limit.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsIntegrable o Ω`: the integral of `Ω` over
  the solutions with given limits converges.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsIntegrand.smul`: products with functions.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsIntegrable.tendsto_integral_smul`: limits.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

namespace QuaternionBundle

section Integrand

variable {n k : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {S : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {f : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) → ℝ}
  {f' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 1}
  {Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k}
  {Ω' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) (k + 1)}

/-- Intersections of neighbourhoods. -/
theorem IsNeighbourhood.inter {𝒟 𝒟' : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])}
    {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F.IsNeighbourhood 𝒟 A)
    (h' : F.IsNeighbourhood 𝒟' A) : F.IsNeighbourhood (𝒟 ∩ 𝒟') A := by
  rw [inter_eq_iInter]
  exact .iInter fun b => by cases b <;> assumption

/-- **Products of functions and forms** can be integrated.  Their derivatives are given by the
product rule. -/
theorem IsIntegrand.smul (hf : F.IsIntegrand S (.ofFunction f) f') (h : F.IsIntegrand S Ω Ω') :
    F.IsIntegrand S (f • Ω) (f • Ω' + (-1 : ℝ) ^ k • Ω.wedge f') := by
  obtain ⟨𝒟, h1, h2, h3, h4⟩ := hf.exists_isExtDeriv
  obtain ⟨𝒟', h1', h2', h3', h4'⟩ := h.exists_isExtDeriv
  obtain ⟨K, hK, hK1, hK2⟩ := hf.exists_isCompact
  obtain ⟨K', hK', hK1', hK2'⟩ := h.exists_isCompact
  have h5 {j : ℕ} {Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) j} (h : F.IsBasic 𝒟' Ω) :
      F.IsBasic (𝒟 ∩ 𝒟') (f • Ω) :=
    ⟨fun hA hA' hu ha => congrArg₂ (· * ·) (h2.apply_gaugeTransform (a := 0) hA.1 hA' hu
      fun i => i.elim0) (h.apply_gaugeTransform hA.2 hA' hu ha), fun hA hA' hξ hξ' ha =>
        (congrArg (f _ * ·) (h.apply_eq_zero hA.2 hA' hξ hξ' ha)).trans (mul_zero _)⟩
  refine ⟨⟨𝒟 ∩ 𝒟', (h1.mono inter_subset_left).smul (h1'.mono inter_subset_right), h5 h2',
    (h5 h3').add (((h2'.mono inter_subset_right).wedge (h3.mono inter_subset_left)).const_smul _),
      fun A hA => (h4 A hA).inter (h4' A hA)⟩, K ∪ K', hK.union hK',
        (hK1.mono subset_union_left).smul (hK1'.mono subset_union_right), ?_⟩
  exact ((hK1.mono subset_union_left).smul (hK2'.mono subset_union_right)).add
    (((hK1'.mono subset_union_right).wedge (hK2.mono subset_union_left)).const_smul _)

/-- Sums can be integrated. -/
theorem IsIntegrand.add {Ω₁ : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k}
    {Ω₁' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) (k + 1)} (h : F.IsIntegrand S Ω Ω')
    (h₁ : F.IsIntegrand S Ω₁ Ω₁') : F.IsIntegrand S (Ω + Ω₁) (Ω' + Ω₁') := by
  obtain ⟨𝒟, h1, h2, h3, h4⟩ := h.exists_isExtDeriv
  obtain ⟨𝒟', h1', h2', h3', h4'⟩ := h₁.exists_isExtDeriv
  obtain ⟨K, hK, hK1, hK2⟩ := h.exists_isCompact
  obtain ⟨K', hK', hK1', hK2'⟩ := h₁.exists_isCompact
  exact ⟨⟨𝒟 ∩ 𝒟', (h1.mono inter_subset_left).add (h1'.mono inter_subset_right),
    (h2.mono inter_subset_left).add (h2'.mono inter_subset_right),
    (h3.mono inter_subset_left).add (h3'.mono inter_subset_right),
    fun A hA => (h4 A hA).inter (h4' A hA)⟩, K ∪ K', hK.union hK',
    (hK1.mono subset_union_left).add (hK1'.mono subset_union_right),
    (hK2.mono subset_union_left).add (hK2'.mono subset_union_right)⟩

/-- Multiples can be integrated. -/
theorem IsIntegrand.const_smul (h : F.IsIntegrand S Ω Ω') (c : ℝ) :
    F.IsIntegrand S (c • Ω) (c • Ω') :=
  ⟨h.exists_isExtDeriv.imp fun _ h => ⟨h.1.const_smul c, h.2.1.const_smul c, h.2.2.1.const_smul c,
    h.2.2.2⟩, h.exists_isCompact.imp fun _ h => ⟨h.1, h.2.1.const_smul c, h.2.2.const_smul c⟩⟩

/-- Derivatives can be integrated. -/
theorem IsIntegrand.closed (h : F.IsIntegrand S Ω Ω') : F.IsIntegrand S Ω' 0 :=
  ⟨h.exists_isExtDeriv.imp fun _ h => ⟨h.1.closed, h.2.2.1, ⟨fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl⟩, h.2.2.2⟩, h.exists_isCompact.imp fun _ h => ⟨h.1, h.2.2,
      fun _ _ _ _ _ _ => rfl⟩⟩

end Integrand

namespace Ends

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {P : Perturbation F} [BoundarylessManifold I M] [T2Space M]
  {x : ∀ k, (N k).CriticalClass} {k : ℕ}

/-- The integral of the form `Ω` over the solutions with the limits `x` converges. -/
def IsIntegrable (o : (P.family Unit).Signs (W.withLimits x)) (Ω : SectionForm M FormSpace k) :
    Prop :=
  Integrable (fun q => P.problem.value o.sgn (Ω.onPairs Unit)
    (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field))
      (P.problem.volume (W.ofDimension P.problem x k) k)

variable {o : (P.family Unit).Signs (W.withLimits x)} {Ω Ω₁ : SectionForm M FormSpace k}

/-- The integral of a sum. -/
theorem IsIntegrable.integral_add (h : W.IsIntegrable o Ω) (h₁ : W.IsIntegrable o Ω₁) :
    W.integral o (Ω + Ω₁) = W.integral o Ω + W.integral o Ω₁ :=
  (congrArg Complex.ofReal ((integral_congr_ae (ae_of_all _ fun _ => mul_add _ _ _)).trans
    (MeasureTheory.integral_add h h₁))).trans (Complex.ofReal_add _ _)

/-- Integrals of multiples converge. -/
theorem IsIntegrable.const_smul (h : W.IsIntegrable o Ω) (c : ℝ) : W.IsIntegrable o (c • Ω) :=
  (h.const_mul c).congr (ae_of_all _ fun _ => (mul_left_comm _ _ _).symm)

/-- Integrals of sums converge. -/
theorem IsIntegrable.add (h : W.IsIntegrable o Ω) (h₁ : W.IsIntegrable o Ω₁) :
    W.IsIntegrable o (Ω + Ω₁) :=
  (Integrable.add h h₁).congr (ae_of_all _ fun _ => (mul_add _ _ _).symm)

/-- The integral of a multiple. -/
theorem integral_const_smul (o : (P.family Unit).Signs (W.withLimits x)) (c : ℝ)
    (Ω : SectionForm M FormSpace k) : W.integral o (c • Ω) = c * W.integral o Ω :=
  (congrArg Complex.ofReal ((integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)).trans
    (MeasureTheory.integral_const_mul c _))).trans (Complex.ofReal_mul _ _)

/-- **Products with bounded functions** which tend to a constant. -/
theorem IsIntegrable.tendsto_integral_smul (h : W.IsIntegrable o Ω) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → (M → FormSpace) → ℝ} {c C : ℝ}
    (hf : ∀ᶠ i in l, W.IsIntegrable o (f i • Ω))
    (hC : ∀ᶠ i in l, ∀ z : P.problem.SolutionSpace (W.ofDimension P.problem x k), |f i z.field| ≤ C)
    (hc : ∀ z : P.problem.SolutionSpace (W.ofDimension P.problem x k),
      Tendsto (fun i => f i z.field) l (𝓝 c)) :
    Tendsto (fun i => W.integral o (f i • Ω)) l (𝓝 (c * W.integral o Ω)) := by
  refine (((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_integral_filter_of_dominated_convergence _ (hf.mono fun i hi => hi.1)
      (hC.mono fun i hi => ae_of_all _ fun q => ?_) (h.norm.const_mul C) (ae_of_all _ fun q =>
        ((hc _).mul_const _).congr fun i => (mul_left_comm _ _ _).symm))).trans_eq ?_)
  · refine (norm_mul_le_of_le le_rfl (norm_mul_le_of_le (hi _) le_rfl)).trans_eq ?_
    rw [mul_left_comm, ← norm_mul]
    rfl
  · rw [MeasureTheory.integral_const_mul, Complex.ofReal_mul]
    rfl

end Ends

end QuaternionBundle

end FurtherProofs.InstantonKnot
