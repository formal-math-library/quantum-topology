/-
Operators of first order which are complex linear outside a compact set.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Jets
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Complex
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.TwistedFields

/-!
# Differential operators which are complex linear near infinity

Let `S` and `S'` be smooth fields of linear maps, for instance of complex structures, on the values
of functions and on those of their images under an operator of first order on twisted functions.
If the symbol commutes with them, the commutator of the operator has order zero.  If moreover it
vanishes outside a compact set, it is a limit of operators of finite rank.

## Main results

* `FurtherProofs.PropertyP.mem_approximable_of_hasCompactSupport`: multiplication by a field with
  compact support.
* `FurtherProofs.PropertyP.isAlmostComplex_of_local`: operators of first order.
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology
open MeasureTheory Set Manifold Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}

omit [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- A compact set has a smooth cut-off with compact support. -/
theorem exists_isBoundedCutoff (he : IsLocalFrameOn I E ∞ e univ) {K : Set M}
    (hK : IsCompact K) : ∃ θ : M → ℝ, IsBoundedCutoff e θ ∧ HasCompactSupport θ ∧
      ∀ x ∈ K, θ x = 1 := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨θ, hθ1, hθ0, hθI⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hc : HasCompactSupport θ := HasCompactSupport.intro hL hθ0
  have hd : ∀ i, ∃ C, ∀ x, ‖frameDeriv e i θ x‖ ≤ C := fun i =>
    (hasCompactSupport_frameDeriv e i hc).exists_bound_of_continuous
      (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous θ.contMDiff
        (by simp))
  choose C hC using hd
  refine ⟨θ, ⟨θ.contMDiff, 1 + ∑ i, |C i|, fun x => ⟨?_, fun i => ?_⟩⟩, hc, fun x hx =>
    (hθ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds⟩
  · rw [abs_of_nonneg (hθI x).1]
    exact (hθI x).2.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  · refine ((hC i x).trans (le_abs_self _)).trans
      ((Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

/-- **Multiplication by a field with compact support** is a limit of operators of finite rank from
`L²_1` to `L²`. -/
theorem mem_approximable_of_hasCompactSupport
    {C : TwistedJets r V₀ he →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)} {κ : M → V →L[ℝ] W}
    (hκ : Continuous κ) (hκc : HasCompactSupport κ)
    (hC : ∀ J, (C J).1 =ᵐ[frameVolume e] fun x => κ x (J.1.1 x).1) :
    C ∈ approximable (TwistedJets r V₀ he) (TwistedLp s W₀ 2 (frameVolume e)) := by
  obtain ⟨θ, hθ, hθc, hθ1⟩ := exists_isBoundedCutoff he hκc.isCompact
  obtain ⟨D, hD⟩ := hκc.exists_bound_of_continuous hκ
  have hκ' : MemLp κ ∞ (frameVolume e) := memLp_top_of_bound hκ.aestronglyMeasurable D
    (ae_of_all _ hD)
  set F : ↥(twistedJets r V₀ he) →L[ℝ] Lp W 2 (frameVolume e) :=
    (fieldMulL (frameVolume e) κ hκ' ∘L jetValue he V ∘L jetSmul he hθ) ∘L
      (twistedJets r V₀ he).subtypeL
  have hF : ∀ J, F J = (C J).1 := fun J => by
    refine Lp.ext ?_
    filter_upwards [coeFn_fieldMulL hκ' (jetValue he V (jetSmul he hθ J.1)),
      coeFn_jetValue he (jetSmul he hθ J.1), coeFn_jetSmul he hθ J.1, hC J] with x h1 h2 h3 h4
    rw [h4]
    refine h1.trans ?_
    rw [h2, h3]
    by_cases hx : x ∈ tsupport κ
    · simp [hθ1 x hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hFc : IsCompactOperator F :=
    ((isCompactOperator_jetValue_jetSmul (V := V) (he := he) hθ hθc).clm_comp
      (fieldMulL (frameVolume e) κ hκ')).comp_clm (twistedJets r V₀ he).subtypeL
  have h1 := hFc.codRestrict (V := twistedLp s W₀ 2 (frameVolume e))
    (fun J => by rw [hF]; exact (C J).2)
    (isClosed_twistedLp W₀.closed_of_finiteDimensional)
  have h2 : ∀ C' : ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e)),
      (∀ J, (C' J).1 = F J) → C' ∈ approximable ↥(twistedJets r V₀ he)
        ↥(twistedLp s W₀ 2 (frameVolume e)) := fun C' hC' => by
    refine mem_approximable_of_isCompactOperator ?_
    have h3 : (C' : ↥(twistedJets r V₀ he) → ↥(twistedLp s W₀ 2 (frameVolume e))) =
        Set.codRestrict F (twistedLp s W₀ 2 (frameVolume e)) (fun J => by rw [hF]; exact (C J).2) :=
      funext fun J => Subtype.ext (hC' J)
    rw [h3]
    exact h1
  exact h2 C fun J => (hF J).symm

/-- **Operators of first order** with a constant symbol which commutes with the fields `S` and `S'`
commute with them up to a limit of operators of finite rank, if they commute outside a compact
set. -/
theorem isAlmostComplex_of_local (ht : IsTwist e q)
    {T : TwistedJets r V₀ he →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)} {σ : (ι → V) →L[ℝ] W}
    {B : M → V →L[ℝ] W} (hB : Continuous B)
    (hT : ∀ J, (T J).1 =ᵐ[frameVolume e] fun x => σ (J.1.1 x).2 + B x (J.1.1 x).1)
    {S : M → V →L[ℝ] V} (hS : IsBoundedField e S) (hSr : IsTwistedField S r V₀ r V₀)
    {S' : M → W →L[ℝ] W} (hS' : IsBoundedField e S') (hSs : IsTwistedField S' s W₀ s W₀)
    (hσ : ∀ x v, σ (fun i => S x (v i)) = S' x (σ v)) {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∉ K, ∀ v, σ (fun i => frameDeriv e i S x v) + B x (S x v) = S' x (B x v)) :
    IsAlmostComplex (twistedJetMul he ht hS hSr) (twistedField _ _ hS'.memLp_top hSs) T := by
  set κ : M → V →L[ℝ] W := fun x => σ.comp (.pi fun i => frameDeriv e i S x) +
    ((B x).comp (S x) - (S' x).comp (B x)) with hκ
  have hκa : ∀ x v, κ x v = σ (fun i => frameDeriv e i S x v) + (B x (S x v) - S' x (B x v)) :=
    fun x v => rfl
  have hd : ∀ i, Continuous (frameDeriv e i S) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hS.contMDiff
      (by simp)
  have hκc : Continuous κ := continuous_clm_apply.2 fun v => by
    simp only [hκa]
    exact (σ.continuous.comp (continuous_pi fun i => (hd i).clm_apply continuous_const)).add
      ((hB.clm_apply (hS.contMDiff.continuous.clm_apply continuous_const)).sub
        (hS'.contMDiff.continuous.clm_apply (hB.clm_apply continuous_const)))
  refine mem_approximable_of_hasCompactSupport hκc (HasCompactSupport.intro hK fun x hx =>
    ContinuousLinearMap.ext fun v => ?_) fun J => ?_
  · rw [hκa, ← add_sub_assoc, h x hx v, sub_self]
    rfl
  · rw [sub_apply]
    filter_upwards [Lp.coeFn_sub (T (twistedJetMul he ht hS hSr J)).1
        (twistedField _ _ hS'.memLp_top hSs (T J)).1, hT (twistedJetMul he ht hS hSr J),
      coeFn_twistedJetMul he ht hS hSr J, coeFn_twistedField hS'.memLp_top hSs (T J), hT J]
      with x h1 h2 h3 h4 h5
    refine h1.trans ?_
    rw [Pi.sub_apply, h2, h3, h4, h5, hκa, map_add, ← hσ]
    have h6 : (fun i => S x ((J.1.1 x).2 i) + frameDeriv e i S x (J.1.1 x).1) =
        (fun i => S x ((J.1.1 x).2 i)) + fun i => frameDeriv e i S x (J.1.1 x).1 := rfl
    rw [h6, map_add]
    abel

end FurtherProofs.PropertyP
