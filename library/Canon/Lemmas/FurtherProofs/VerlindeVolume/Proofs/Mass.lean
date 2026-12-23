/-
Witten's mass of the moduli space as the leading coefficient of the Verlinde numbers.
-/
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.Growth
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.Volume

/-!
# Witten's mass and the leading Verlinde coefficient

For a compact simply connected group the mass
`#Z(G) Vol(G) ^ (2g-2) (2π) ^ (-2n) ∑ (dim V) ^ (2-2g)` is the product of the leading coefficients
of the Verlinde numbers of its simple factors.

## Main results

* `FurtherProofs.VerlindeVolume.exists_factors_isBigO`
-/

open Module QuantumGroup Finset Filter Asymptotics Manifold Topology
open scoped Real Manifold ContDiff TensorProduct DirectSum ENNReal

noncomputable section

namespace FurtherProofs.VerlindeVolume

/-- Over a finite product of types, the series of the products of terms is the product of the
series. -/
theorem tsum_ofReal_prod_eq {J : Type*} [Fintype J] {α : J → Type*} {f : ∀ j, α j → ℝ}
    (h0 : ∀ j a, 0 ≤ f j a) (hf : ∀ j, Summable (f j)) :
    ∑' x : ∀ j, α j, ENNReal.ofReal (∏ j, f j (x j)) = ENNReal.ofReal (∏ j, ∑' a, f j a) := by
  classical
  have h : Tendsto (fun t : ∀ j, Finset (α j) => Fintype.piFinset t) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun s t hst => Fintype.piFinset_subset s t hst) fun x =>
      ⟨fun j => {x j}, by simp⟩
  have he : ∀ j, Tendsto (fun t : ∀ j, Finset (α j) => t j) atTop atTop := fun j =>
    tendsto_atTop_finset_of_monotone (fun s t hst => hst j) fun x =>
      ⟨Function.update (fun _ => ∅) j {x}, by simp⟩
  refine tendsto_nhds_unique (ENNReal.summable.hasSum.comp h)
    (((ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_finsetProd univ fun j _ => (hf j).hasSum.comp (he j))).congr fun t => ?_)
  simp only [Function.comp_apply, prod_univ_sum]
  exact ENNReal.ofReal_sum_of_nonneg fun x _ => prod_nonneg fun j _ => h0 j _

/-- **Witten's mass is the leading Verlinde coefficient.**  A compact simply connected group has
simple factors such that any sequence of dimensions that are products of their Verlinde numbers at
diagonal level is asymptotic to Witten's mass times the power of the level. -/
theorem exists_factors_isBigO
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
    [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (e : Fin (finrank ℝ E) → GroupLieAlgebra 𝓘(ℝ, E) G)
    (H : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G))
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hB : H.IsLongRootNormalized (-(B.baseChange ℂ))) :
    ∃ (J : Type) (_ : Fintype J) (I : J → Type) (_ : ∀ j, Fintype (I j))
      (_ : ∀ j, DecidableEq (I j)) (C : ∀ j, CartanDatum (I j)),
      (∀ j, (C j).IsFiniteType ∧ (C j).IsIndecomposable) ∧
      Nonempty ((ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ≃ₗ⁅ℂ⁆
        ⨁ j, Matrix.ToLieAlgebra ℂ (C j).cartan) ∧
      ∀ g : ℕ, 2 ≤ g → ∀ V : ℝ≥0∞, V = (Nat.card (Subgroup.center G) : ℝ≥0∞) *
          frameVolume (I := 𝓘(ℝ, E)) (fun i => mulInvariantVectorField (e i)) Set.univ
            ^ (2 * g - 2) * (ENNReal.ofReal ((2 * π) ^ (2 * ((g - 1) * finrank ℝ E))))⁻¹ *
          Representation.wittenZeta G (2 * g - 2) →
        ∀ d : ℕ → ℕ, (∀ k, (d k : ℂ) = ∏ j, Verlinde.number (C j) k g) →
          (fun k : ℕ => (d k : ℝ) - V.toReal * (k : ℝ) ^ ((g - 1) * finrank ℝ E)) =O[atTop]
            fun k : ℕ => (k : ℝ) ^ ((((g - 1) * finrank ℝ E : ℕ) : ℤ) - 1) := by
  obtain ⟨J, _, I, _, _, C, hC, hI, hψ, hdim, -, hvolume, hcentre, hzeta⟩ :=
    exists_factors_toReal_frameVolume B e H he hB
  refine ⟨J, inferInstance, I, inferInstance, inferInstance, C, fun j => ⟨hC j, hI j⟩, hψ,
    fun g hg V hV d hd => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, g = p + 1 := ⟨g - 1, by omega⟩
  have hp : 1 ≤ p := by omega
  rw [Nat.add_sub_cancel, show 2 * (p + 1) - 2 = 2 * p by omega] at hV
  rw [Nat.add_sub_cancel]
  choose f hf hgrow using fun j => exists_isBigO_number_div_sub (hC j) (hI j) hp
  have hu : (fun k : ℕ => (k : ℝ)⁻¹) =O[atTop] fun _ => (1 : ℝ) :=
    tendsto_inv_atTop_nhds_zero_nat.isBigO_one ℝ
  have hq : ∀ j (n : I j → ℕ), 0 < (∏ β ∈ (hC j).finite_positiveRoots.toFinset,
        ((C j).form β ((fun i => (n i : ℤ)) + (C j).rho) : ℝ)) /
      ∏ β ∈ (hC j).finite_positiveRoots.toFinset, ((C j).form β (C j).rho : ℝ) := fun j n =>
    div_pos (prod_form_pos (hC j) fun i => Int.lt_add_one_of_le (Int.natCast_nonneg (n i)))
      (prod_form_pos (hC j) fun _ => Int.one_pos)
  have hsum : ∀ j, Summable fun n : I j → ℕ => ((∏ β ∈ (hC j).finite_positiveRoots.toFinset,
        ((C j).form β ((fun i => (n i : ℤ)) + (C j).rho) : ℝ)) /
      ∏ β ∈ (hC j).finite_positiveRoots.toFinset, ((C j).form β (C j).rho : ℝ))⁻¹ ^ (2 * p) :=
    fun j => by
      simp_rw [inv_prod_div_pow_eq (hC j) (hI j)]
      exact (WittenVolume.summable_limitTerm (hC j) (hI j) hp).mul_left _
  have hZ : (Representation.wittenZeta G (2 * p)).toReal = ∏ j, ∑' n : I j → ℕ,
      ((∏ β ∈ (hC j).finite_positiveRoots.toFinset,
          ((C j).form β ((fun i => (n i : ℤ)) + (C j).rho) : ℝ)) /
        ∏ β ∈ (hC j).finite_positiveRoots.toFinset, ((C j).form β (C j).rho : ℝ))⁻¹ ^ (2 * p) := by
    have h0 := fun j (n : I j → ℕ) => pow_nonneg (inv_nonneg.2 (hq j n).le) (2 * p)
    rw [hzeta, ← (Equiv.piCurry fun j (_ : I j) => ℕ).symm.tsum_eq,
      ← ENNReal.toReal_ofReal (prod_nonneg fun j _ => tsum_nonneg (h0 j)),
      ← tsum_ofReal_prod_eq h0 hsum]
    refine congrArg _ (tsum_congr fun y => ?_)
    have h1 := prod_pos fun j (_ : j ∈ univ) => hq j (y j)
    rw [prod_pow, prod_inv_distrib, ENNReal.ofReal_pow (inv_nonneg.2 h1.le),
      ENNReal.ofReal_inv_of_pos h1]
    rfl
  have h := isBigO_prod_sub univ hu fun j _ => hgrow j
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_inv_distrib, prod_pow,
    prod_pow_eq_pow_sum, ← mul_sum, ← mul_sum, ← hdim, ← hvolume, ← hZ, ← Nat.cast_prod,
    ← hcentre] at h
  refine ((isBigO_refl (fun k : ℕ => (k : ℝ) ^ (p * finrank ℝ E)) atTop).mul h).congr' ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with k hk
    have hd' : (d k : ℝ) = ∏ j, f j k := Complex.ofReal_injective (by
      rw [Complex.ofReal_natCast, hd, Complex.ofReal_prod]
      exact prod_congr rfl fun j _ => hf j k)
    rw [prod_div_distrib, prod_pow_eq_pow_sum, ← mul_sum, ← hdim, ← hd', mul_sub,
      mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hk)), mul_comm _ (_ * _), hV]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [ENNReal.toReal_ofReal (by positivity)]
  · filter_upwards [eventually_ne_atTop 0] with k hk
    rw [zpow_sub_one₀ (Nat.cast_ne_zero.2 hk), zpow_natCast]

end FurtherProofs.VerlindeVolume

end
