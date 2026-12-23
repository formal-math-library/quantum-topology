/-
The volume of a compact simply connected Lie group in its basic inner product.
-/
import Canon.Lemmas.LowDimensionalTopology.Witten.Centre
import Canon.Lemmas.LowDimensionalTopology.Witten.ZetaWeights
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Model
import Canon.Lemmas.FurtherProofs.VerlindeVolume.PeakAverage
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.Ratio
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Uniqueness

/-!
# The volume of a compact simply connected group

In the inner product in which long roots have square length `2` the volume of the group is a
product over the simple factors of powers of `2 π`, the square root of the index of the coroot
lattice and the values of the positive roots at `ρ`.

## Main results

* `FurtherProofs.VerlindeVolume.exists_factors_toReal_frameVolume`
-/

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup MeasureTheory Finset Filter Topology
open KTheory KTheory.ConjugationTwisting LieGroup Manifold
open scoped Matrix Matrix.Norms.L2Operator Real Manifold ContDiff TensorProduct DirectSum

noncomputable section

namespace FurtherProofs.VerlindeVolume

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G]

/-- An orthonormal family of the right size is a basis. -/
theorem exists_basis_of_orthonormal {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
    {e : Fin (finrank ℝ E) → GroupLieAlgebra 𝓘(ℝ, E) G}
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ (GroupLieAlgebra 𝓘(ℝ, E) G), ∀ i, b i = e i := by
  have hli : LinearIndependent ℝ e := Fintype.linearIndependent_iff.2 fun c hc j => by
    have h := congrArg (fun v => B v (e j)) hc
    simpa [he] using h
  have : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := inferInstanceAs (FiniteDimensional ℝ E)
  have hcard : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := by
    rw [Fintype.card_fin]
    rfl
  exact ⟨Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hcard).ge, fun i => Basis.mk_apply _ _ i⟩

variable [MeasurableSpace E] [BorelSpace E] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
  [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]

/-- **The volume of a compact simply connected group** in its basic inner product. -/
theorem exists_factors_toReal_frameVolume
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (e : Fin (finrank ℝ E) → GroupLieAlgebra 𝓘(ℝ, E) G)
    (H₀ : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G))
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hB : H₀.IsLongRootNormalized (-(B.baseChange ℂ))) :
    ∃ (J : Type) (_ : Fintype J) (I : J → Type) (_ : ∀ j, Fintype (I j))
      (_ : ∀ j, DecidableEq (I j)) (C : ∀ j, CartanDatum (I j)) (hC : ∀ j, (C j).IsFiniteType),
      (∀ j, (C j).IsIndecomposable) ∧
      Nonempty ((ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ≃ₗ⁅ℂ⁆
        ⨁ j, Matrix.ToLieAlgebra ℂ (C j).cartan) ∧
      finrank ℝ E = ∑ j, (Fintype.card (I j) + 2 * (C j).positiveRoots.ncard) ∧
      0 < (frameVolume (fun i => mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (e i))
        Set.univ).toReal ∧
      (frameVolume (fun i => mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (e i))
        Set.univ).toReal = ∏ j, (2 * π) ^ (Fintype.card (I j) + (C j).positiveRoots.ncard) *
            √(((C j).cartan.det : ℝ) * ∏ i, ((C j).rootNorm (C j).highestRoot : ℝ) /
              (2 * ((C j).d i : ℝ))) /
          ∏ β ∈ (hC j).finite_positiveRoots.toFinset,
            (2 * ((C j).form β (C j).rho : ℝ) / ((C j).rootNorm (C j).highestRoot : ℝ)) ∧
      Nat.card (Subgroup.center G) = ∏ j, (1 + {i | (C j).highestRoot i = 1}.ncard) ∧
      ∀ m, Representation.wittenZeta G m = ∑' x : (Σ j, I j) → ℕ, (ENNReal.ofReal (∏ j,
        (∏ β ∈ (hC j).finite_positiveRoots.toFinset,
            ((C j).form β ((fun i => (x ⟨j, i⟩ : ℤ)) + (C j).rho) : ℝ)) /
          ∏ β ∈ (hC j).finite_positiveRoots.toFinset, ((C j).form β (C j).rho : ℝ)))⁻¹ ^ m := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := inferInstanceAs (FiniteDimensional ℝ E)
  have := LowDimensionalTopology.isKilling_complexifiedLieAlgebra (E := E) (G := G)
  obtain ⟨n, K, hKc, e₀, ι, Φ, hι, hG, hΦ⟩ := exists_complexifiedModel E G
  obtain ⟨v, hv⟩ := exists_basis_of_orthonormal he
  let f : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (repDeriv (E := E) ι).toLinearMap
  have hιc : Continuous ι := by
    have h1 : Continuous fun g => toMatrix K (e₀ g) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp e₀.continuous)
    exact h1.congr fun g => (hι g).symm
  have hιi : Function.Injective ι := fun g g' hgg => by
    rw [hι, hι] at hgg
    exact e₀.injective (Subtype.ext (Subtype.ext hgg))
  have hιu : ∀ g, ι g ∈ Matrix.unitaryGroup (Fin n) ℂ := fun g => by
    rw [hι]
    exact (e₀ g).1.2
  have hskew : ∀ X, (f X)ᴴ = -f X := fun X =>
    WittenVolume.conjTranspose_eq_neg hιu ((range_repDeriv (E := E) hιc hιi).le ⟨X, rfl⟩)
  obtain ⟨H, hH, hHt, b, J, _, I, _, _, C, eJ, h, hψ, hpos, hpos', hratio⟩ :=
    exists_gaussian_ratio (f := f) hG hΦ hskew (repDeriv_injective (E := E) hιc hιi) v
      (fun i j => by rw [hv, hv, he]) hB
  refine ⟨J, inferInstance, I, inferInstance, inferInstance, C, h.isFiniteType, h.isIndecomposable,
    hψ, ?_⟩
  -- the averages over the group
  let μ : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by
    simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩
  let vE : Basis (Fin (finrank ℝ E)) ℝ E := v
  obtain ⟨hvol, hlim⟩ := tendsto_sqrt_pow_mul_integral_peak_pow hιc hιi hιu μ (b := vE) (e := e)
    (fun i => hv i) fun X => (congrArg Matrix.trace (hΦ X)).symm.trans
      (trace_eq_zero_of_isSimplyConnectedCompactForm hG _)
  -- the averages over the torus
  obtain ⟨a, ha⟩ := exists_torusMap hG h
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μK : Measure K := μ.map e₀
  have : IsProbabilityMeasure μK := Measure.isProbabilityMeasure_map e₀.continuous.aemeasurable
  have : μK.IsMulLeftInvariant :=
    isMulLeftInvariant_map (μ := μ) (e₀ : G →ₙ* K) e₀.continuous.measurable e₀.surjective
  have havg : ∀ s : ℕ, ∫ g, peak (ι g) ^ s ∂μ = ∫ k, peak (toMatrix K k) ^ s ∂μK := fun s => by
    have hp : Continuous fun k : K => peak (toMatrix K k) ^ s :=
      (continuous_peak.comp (continuous_subtype_val.comp continuous_subtype_val)).pow s
    refine Eq.trans ?_ (integral_map (μ := μ) (φ := (e₀ : G → K))
      e₀.continuous.measurable.aemeasurable hp.aestronglyMeasurable).symm
    simp only [hι]
  have hlim' := (tendsto_sqrt_pow_mul_integral_torus hG h ha).const_mul
    (∏ j, (Nat.card (C j).weylGroup : ℝ))⁻¹
  have hlim'' := hlim'.congr fun s => (mul_left_comm _ _ _).trans
    (congrArg (_ * ·) ((integral_peak_pow_eq μK hG h ha s).symm.trans (havg s).symm))
  have hW : 0 < ∏ j, (Nat.card (C j).weylGroup : ℝ) := prod_pos fun j _ => by
    have := (h.isFiniteType j).finite_weylGroup
    exact Nat.cast_pos.2 Nat.card_pos
  have hpos₁ : 0 < ∫ x : Fin (finrank ℝ E) → ℝ,
      Real.exp (-traceNorm (repDeriv (E := E) ι (vE.equivFun.symm x))) := hpos
  obtain ⟨hD, hc⟩ := eq_of_tendsto_sqrt_pow_mul (mul_pos (inv_pos.2 hvol) hpos₁).ne'
    (mul_pos (inv_pos.2 hW) hpos').ne' hlim hlim''
  have hdim : Fintype.card (Fin (finrank ℝ E)) =
      ∑ j, (Fintype.card (I j) + 2 * (C j).positiveRoots.ncard) := by
    rw [hD, Fintype.card_sigma, sum_add_distrib, mul_sum]
  have hr := hratio hdim
  rw [← hc] at hr
  refine ⟨by rwa [Fintype.card_fin] at hdim, hvol, ?_, ?_, fun m => ?_⟩
  · have hr' := mul_right_cancel₀ hpos₁.ne' ((one_mul _).trans (hr.trans (mul_assoc _ _ _).symm))
    exact (one_mul _).symm.trans ((eq_mul_inv_iff_mul_eq₀ hvol.ne').1 hr')
  · rw [← (LowDimensionalTopology.Witten.natCard_center hG h).2]
    exact Nat.card_congr (Subgroup.centerCongr (e₀ : G ≃* K)).toEquiv
  · exact LowDimensionalTopology.Witten.wittenZeta_eq_tsum_weights e₀ hG h m

end FurtherProofs.VerlindeVolume

end
