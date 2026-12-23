import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# An algebraically closed complete field with algebraic residues

The completion of the algebraic closure of the field of rational Laurent series is an algebraically
closed complete ultrametric field in which every integral element is congruent to an algebraic
number.

## Main results

* `FurtherProofs.QDifference.exists_isAlgebraic_norm_sub_lt_one`
* `FurtherProofs.QDifference.exists_isAlgClosed_extension`
* `FurtherProofs.QDifference.exists_field`
-/

open Filter Topology Finset Polynomial

namespace FurtherProofs.QDifference

/-- Let `k` be a complete ultrametric field of characteristic zero whose integral elements are
congruent to rational numbers.  An integral element of the algebraic closure of `k` is congruent to
an algebraic number. -/
theorem exists_isAlgebraic_norm_sub_lt_one {k L : Type*} [NontriviallyNormedField k]
    [IsUltrametricDist k] [CharZero k] (hk : ∀ x : k, ‖x‖ ≤ 1 → ∃ q : ℚ, ‖x - q‖ < 1)
    [NormedField L] [IsUltrametricDist L] [CharZero L] [NormedAlgebra k L] [IsAlgClosed L]
    [Algebra.IsAlgebraic k L] (hL : ∀ x : L, ‖x‖ = spectralNorm k L x) {α : L} (hα : ‖α‖ ≤ 1) :
    ∃ γ, IsAlgebraic ℚ γ ∧ ‖α - γ‖ < 1 := by
  set P := minpoly k α with hP
  have hPm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hPc : ∀ n, ‖P.coeff n‖ ≤ 1 := by
    rw [← spectralValue_le_one_iff hPm]
    rwa [hL] at hα
  choose q hq using fun n => hk _ (hPc n)
  set Q : ℚ[X] := X ^ P.natDegree + ∑ i ∈ range P.natDegree, C (q i) * X ^ i with hQ
  have hQm : Q.Monic := monic_X_pow_add (by
    refine (degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast mem_range.1 hi))
  have h1 : ‖aeval α Q‖ < 1 := by
    have h2 : aeval α P = 0 := minpoly.aeval k α
    rw [aeval_eq_sum_range, sum_range_succ, hPm.coeff_natDegree, one_smul] at h2
    have h3 : aeval α Q = - ∑ i ∈ range P.natDegree, algebraMap k L (P.coeff i - q i) * α ^ i := by
      have h4 : ∑ i ∈ range P.natDegree, P.coeff i • α ^ i =
          ∑ i ∈ range P.natDegree, algebraMap k L (P.coeff i - q i) * α ^ i +
            ∑ i ∈ range P.natDegree, aeval α (C (q i) * X ^ i) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [map_mul, aeval_C, map_pow, aeval_X, map_sub, Algebra.smul_def, eq_ratCast, map_ratCast]
        ring
      rw [hQ, map_add, map_pow, aeval_X, map_sum]
      linear_combination h2 - h4
    rw [h3, norm_neg]
    refine sum_induction _ (fun x : L => ‖x‖ < 1)
      (fun x y hx hy => (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy))
      (by simp) fun i _ => ?_
    rw [norm_mul, norm_algebraMap', norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hα)).trans_lt (hq i)
  by_contra! hcon
  have h2 : aeval α Q = ((Q.map (algebraMap ℚ L)).roots.map fun γ => α - γ).prod := by
    rw [← (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (hQm.map _), eval_map_algebraMap]
  have h3 : 1 ≤ ((Q.map (algebraMap ℚ L)).roots.map fun γ => ‖α - γ‖).prod := by
    refine Multiset.prod_induction (fun x : ℝ => 1 ≤ x) _
      (fun x y hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl fun x hx => ?_
    obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 hx
    refine hcon γ ⟨Q, hQm.ne_zero, ?_⟩
    rw [← eval_map_algebraMap]
    exact (mem_roots'.1 hγ).2
  refine h1.not_ge (h3.trans_eq ?_)
  rw [h2]
  exact ((map_multiset_prod (normHom : L →*₀ ℝ) _).trans (by rw [Multiset.map_map]; rfl)).symm

/-- A complete ultrametric field of characteristic zero whose integral elements are congruent to
rational numbers lies in an algebraically closed complete ultrametric field whose integral elements
are congruent to algebraic numbers. -/
theorem exists_isAlgClosed_extension (k : Type) [NontriviallyNormedField k] [IsUltrametricDist k]
    [CompleteSpace k] [CharZero k] (hk : ∀ x : k, ‖x‖ ≤ 1 → ∃ q : ℚ, ‖x - q‖ < 1) :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : CompleteSpace K) (_ : IsUltrametricDist K)
      (_ : IsAlgClosed K) (_ : CharZero K) (i : k →+* K), (∀ x, ‖i x‖ = ‖x‖) ∧
        ∀ α : K, ‖α‖ ≤ 1 → ∃ γ, IsAlgebraic ℚ γ ∧ ‖α - γ‖ < 1 := by
  let L := AlgebraicClosure k
  let _ : NontriviallyNormedField L := spectralNorm.nontriviallyNormedField k L
  let _ : NormedAlgebra k L := spectralNorm.normedAlgebra k L
  have hL : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := k) (L := L))
  have hL0 : CharZero L := (RingHom.charZero_iff (algebraMap k L).injective).1 inferInstance
  let K := UniformSpace.Completion L
  let _ : NontriviallyNormedField K :=
    { (inferInstance : NormedField K) with
      non_trivial := by
        obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := L)
        exact ⟨x, by rwa [UniformSpace.Completion.norm_coe]⟩ }
  have hK : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra L
  have hK0 : CharZero K := (RingHom.charZero_iff (algebraMap L K).injective).1 inferInstance
  have hKc : IsAlgClosed K :=
    IsAlgClosed.of_denseRange (K := L) UniformSpace.Completion.denseRange_coe
  refine ⟨K, inferInstance, inferInstance, hK, hKc, hK0, (algebraMap L K).comp (algebraMap k L),
    fun x => ?_, fun α hα => ?_⟩
  · rw [RingHom.comp_apply, norm_algebraMap', norm_algebraMap']
  · obtain ⟨β, hβ⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt α one_pos
    rw [dist_eq_norm] at hβ
    have h1 : ‖β‖ ≤ 1 := by
      rw [← UniformSpace.Completion.norm_coe, ← sub_sub_cancel α (β : K), sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le hα (by rw [norm_neg]; exact hβ.le))
    obtain ⟨γ, hγ, h2⟩ := exists_isAlgebraic_norm_sub_lt_one hk (fun _ => rfl) h1
    refine ⟨(γ : K), hγ.algebraMap, ?_⟩
    rw [← sub_add_sub_cancel α (β : K) γ]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hβ ?_)
    rwa [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]

open LaurentSeries MonoidWithZeroHom in
/-- The valuation of the field of rational Laurent series has rank one. -/
theorem nonempty_rankOne_laurentSeries :
    Nonempty (Valuation.RankOne (Valued.v : Valuation ℚ⸨X⸩ _)) := by
  have : (Valued.v : Valuation ℚ⸨X⸩ _).IsNontrivial := by
    refine ⟨⟨((PowerSeries.X : PowerSeries ℚ) : ℚ⸨X⸩) ^ 1, ?_, ?_⟩⟩
    · rw [valuation_X_pow]
      exact WithZero.exp_ne_zero
    · rw [valuation_X_pow]
      decide
  refine Valuation.nonempty_rankOne_iff_mulArchimedean.2 ?_
  have h := ValueGroup₀.embedding_strictMono (f := (.ofClass (Valued.v : Valuation ℚ⸨X⸩ _)))
  exact MulArchimedean.comap
    (ValueGroup₀.embedding (f := (.ofClass (Valued.v : Valuation ℚ⸨X⸩ _)))).toMonoidHom h

open LaurentSeries in
/-- **The field of the degree theorem.**  There is an algebraically closed complete ultrametric
field of characteristic zero with trivial norm on the integers, whose integral elements are
congruent to algebraic numbers, and with an element of norm strictly between zero and one. -/
theorem exists_field : ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : CompleteSpace K)
    (_ : IsUltrametricDist K) (_ : IsAlgClosed K) (_ : CharZero K) (θ : Kˣ),
      (∀ n : ℕ, n ≠ 0 → ‖(n : K)‖ = 1) ∧
      (∀ α : K, ‖α‖ ≤ 1 → ∃ γ, IsAlgebraic ℚ γ ∧ ‖α - γ‖ < 1) ∧ ‖(θ : K)‖ < 1 := by
  obtain ⟨hr⟩ := nonempty_rankOne_laurentSeries
  let _ : NontriviallyNormedField ℚ⸨X⸩ := Valued.toNontriviallyNormedField _ _
  have hX : ‖((PowerSeries.X : PowerSeries ℚ) : ℚ⸨X⸩)‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff, ← pow_one ((PowerSeries.X : PowerSeries ℚ) : ℚ⸨X⸩),
      valuation_X_pow]
    decide
  have hX0 : ((PowerSeries.X : PowerSeries ℚ) : ℚ⸨X⸩) ≠ 0 := by
    intro h
    have h1 := valuation_X_pow ℚ 1
    rw [pow_one, h, map_zero] at h1
    exact WithZero.exp_ne_zero h1.symm
  have hint : ∀ F : PowerSeries ℚ, ‖(F : ℚ⸨X⸩)‖ ≤ 1 := fun F => by
    rw [Valued.toNormedField.norm_le_one_iff, val_le_one_iff_eq_coe]
    exact ⟨F, rfl⟩
  have h0 : CharZero ℚ⸨X⸩ := charZero_of_injective_algebraMap (algebraMap ℚ ℚ⸨X⸩).injective
  have hC : ∀ q : ℚ, ((PowerSeries.C q : PowerSeries ℚ) : ℚ⸨X⸩) = q := fun q => by
    rw [PowerSeries.coe_C, ← LaurentSeries.algebraMap_apply, eq_ratCast]
  obtain ⟨K, i1, i2, i3, i4, i5, i, hi, hK⟩ := exists_isAlgClosed_extension ℚ⸨X⸩ fun x hx => by
    rw [Valued.toNormedField.norm_le_one_iff, val_le_one_iff_eq_coe] at hx
    obtain ⟨F, rfl⟩ := hx
    refine ⟨PowerSeries.constantCoeff F, ?_⟩
    rw [← hC, ← PowerSeries.coe_sub, PowerSeries.sub_const_eq_X_mul_shift, PowerSeries.coe_mul,
      norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hX (hint _)
  refine ⟨K, i1, i2, i3, i4, i5, Units.mk0 _ ((map_ne_zero i).2 hX0), fun n hn => ?_, hK, ?_⟩
  · have h1 : ∀ q : ℚ, ‖(q : ℚ⸨X⸩)‖ ≤ 1 := fun q => hC q ▸ hint _
    have h2 := h1 n
    have h3 := h1 (n : ℚ)⁻¹
    rw [Rat.cast_inv, norm_inv, Rat.cast_natCast] at h3
    rw [Rat.cast_natCast] at h2
    rw [← map_natCast i, hi]
    exact le_antisymm h2 ((inv_le_one₀ (norm_pos_iff.2 (Nat.cast_ne_zero.2 hn))).1 h3)
  · rw [Units.val_mk0, hi]
    exact hX

end FurtherProofs.QDifference
