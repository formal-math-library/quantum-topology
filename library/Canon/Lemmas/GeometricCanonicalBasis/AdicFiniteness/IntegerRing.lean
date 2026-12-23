import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.DerivedComplete
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.Lattice
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The ring of integers of a finite extension of `ℚ_ℓ`

Let `E` be a finite extension of `ℚ_ℓ` in an algebraic closure and `O` its ring of integers.

## Main results

* `exists_uniformizer`: `E` has a uniformizer.
* `isDiscreteValuationRing_integerRing`, `isMaximal_span_uniformizer`,
  `finite_quotient_uniformizer`: `O` is a discrete valuation ring with finite residue field.
* `hasAdicSums_integerRing`, `hasAdicSums_subringSections`: `O` and the rings of continuous
  functions to `O` are complete.
* `exists_eq_sum_of_mem_adicFunctions`: on a compact space every function with values in a finite
  extension of `ℚ_ℓ` is a linear combination of functions to `O`.
-/

universe u

open CategoryTheory AlgebraicGeometry Metric

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))

/-- The closed unit ball of a finite extension of `ℚ_ℓ` is compact. -/
theorem isCompact_integerRing [FiniteDimensional ℚ_[ℓ] E] :
    IsCompact (integerRing ℓ E : Set (PadicAlgCl ℓ)) := by
  have : ProperSpace E := FiniteDimensional.proper ℚ_[ℓ] E
  convert (isCompact_closedBall (0 : E) 1).image continuous_subtype_val using 1
  ext x
  constructor
  · exact fun h ↦ ⟨⟨x, h.1⟩, by simpa using h.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, by simpa using hy⟩

variable (ℓ) in
/-- The norm of `ℓ` is between `0` and `1`. -/
theorem norm_prime : 0 < ‖(ℓ : PadicAlgCl ℓ)‖ ∧ ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := by
  have h : ‖(ℓ : PadicAlgCl ℓ)‖ = ‖(ℓ : ℚ_[ℓ])‖ := by
    rw [← PadicAlgCl.norm_extends, map_natCast]
  rw [h]
  exact ⟨norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero), Padic.norm_p_lt_one⟩

/-- A finite extension of `ℚ_ℓ` has a uniformizer. -/
theorem exists_uniformizer [FiniteDimensional ℚ_[ℓ] E] :
    ∃ ϖ ∈ E, ϖ ≠ 0 ∧ ∀ x ∈ E, ‖x‖ < 1 ↔ ‖x‖ ≤ ‖ϖ‖ := by
  obtain ⟨ϖ, hϖ, hmax⟩ := ((isCompact_integerRing E).inter_right
    (IsUltrametricDist.isClosed_ball (0 : PadicAlgCl ℓ) 1)).exists_isMaxOn ⟨0, zero_mem _, by simp⟩
      continuous_norm.continuousOn
  have h1 : ‖ϖ‖ < 1 := by simpa using hϖ.2
  have h2 : ∀ x ∈ E, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖ := fun x hx h ↦ hmax ⟨⟨hx, h.le⟩, by simpa using h⟩
  exact ⟨ϖ, hϖ.1.1, norm_pos_iff.1 ((norm_prime ℓ).1.trans_le (h2 _ (natCast_mem E ℓ)
    (norm_prime ℓ).2)), fun x hx ↦ ⟨h2 x hx, fun h ↦ h.trans_lt h1⟩⟩

variable {E} {ϖ : integerRing ℓ E}

/-- The units of the ring of integers are the elements of norm `1`. -/
theorem isUnit_integerRing {x : integerRing ℓ E} (hx : ‖x.1‖ = 1) : IsUnit x := by
  have h : x.1 ≠ 0 := norm_ne_zero_iff.1 (hx ▸ one_ne_zero)
  exact .of_mul_eq_one ⟨x.1⁻¹, inv_mem x.2.1, by rw [norm_inv, hx, inv_one]⟩
    (Subtype.ext (mul_inv_cancel₀ h))

/-- Divisibility in the ring of integers. -/
theorem dvd_integerRing {x y : integerRing ℓ E} (hx : x ≠ 0) (h : ‖y.1‖ ≤ ‖x.1‖) : x ∣ y := by
  have hx' : x.1 ≠ 0 := fun h ↦ hx (Subtype.ext h)
  exact ⟨⟨y.1 / x.1, div_mem y.2.1 x.2.1, (norm_div _ _).trans_le
    (div_le_one_of_le₀ h (norm_nonneg _))⟩, Subtype.ext (mul_div_cancel₀ y.1 hx').symm⟩

variable (hϖ₀ : ϖ ≠ 0) (hϖ : ∀ x ∈ E, ‖x‖ < 1 ↔ ‖x‖ ≤ ‖ϖ.1‖)

include hϖ in
/-- An element of the ring of integers that is no multiple of the uniformizer is a unit. -/
theorem isUnit_of_norm_lt {x : integerRing ℓ E} (hx : ‖ϖ.1‖ < ‖x.1‖) : IsUnit x :=
  isUnit_integerRing (x.2.2.antisymm (not_lt.1 fun h ↦ hx.not_ge ((hϖ x.1 x.2.1).1 h)))

include hϖ₀ hϖ

/-- A uniformizer is irreducible. -/
theorem irreducible_uniformizer : Irreducible ϖ := by
  have h0 : 0 < ‖ϖ.1‖ := norm_pos_iff.2 fun h ↦ hϖ₀ (Subtype.ext h)
  have h1 : ‖ϖ.1‖ < 1 := (hϖ ϖ.1 ϖ.2.1).2 le_rfl
  refine ⟨fun h ↦ ?_, fun x y h ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h.exists_right_inv
    have h2 : ‖ϖ.1‖ * ‖y.1‖ = 1 := by
      rw [← norm_mul, ← Subring.coe_mul, hy, OneMemClass.coe_one, norm_one]
    exact (mul_lt_one_of_nonneg_of_lt_one_left h0.le h1 y.2.2).ne h2
  · by_contra! hxy
    have h2 : ‖x.1‖ ≤ ‖ϖ.1‖ := not_lt.1 fun h ↦ hxy.1 (isUnit_of_norm_lt hϖ h)
    have h3 : ‖y.1‖ < 1 := (hϖ y.1 y.2.1).2 (not_lt.1 fun h ↦ hxy.2 (isUnit_of_norm_lt hϖ h))
    have h4 : ‖ϖ.1‖ = ‖x.1‖ * ‖y.1‖ := by rw [h, Subring.coe_mul, norm_mul]
    nlinarith [norm_nonneg x.1, norm_nonneg y.1]

/-- The ring of integers of a finite extension of `ℚ_ℓ` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_integerRing : IsDiscreteValuationRing (integerRing ℓ E) := by
  have h0 : 0 < ‖ϖ.1‖ := norm_pos_iff.2 fun h ↦ hϖ₀ (Subtype.ext h)
  have h1 : ‖ϖ.1‖ < 1 := (hϖ ϖ.1 ϖ.2.1).2 le_rfl
  refine .ofHasUnitMulPowIrreducibleFactorization
    ⟨ϖ, irreducible_uniformizer hϖ₀ hϖ, fun {x} hx ↦ ?_⟩
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one
    (norm_pos_iff.2 fun h ↦ hx (Subtype.ext h)) x.2.2 h0 h1
  obtain ⟨y, rfl⟩ := dvd_integerRing (x := ϖ ^ n) (y := x) (pow_ne_zero n hϖ₀) (by simpa using hn')
  refine ⟨n, (isUnit_of_norm_lt hϖ (x := y) ?_).unit, rfl⟩
  simp only [Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow, pow_succ] at hn
  exact lt_of_mul_lt_mul_left hn (pow_pos h0 n).le

/-- A uniformizer generates the maximal ideal. -/
theorem isMaximal_span_uniformizer : (Ideal.span {ϖ}).IsMaximal :=
  have := isDiscreteValuationRing_integerRing hϖ₀ hϖ
  PrincipalIdealRing.isMaximal_of_irreducible (irreducible_uniformizer hϖ₀ hϖ)

variable (E) in
omit hϖ₀ hϖ in
instance [FiniteDimensional ℚ_[ℓ] E] : IsPrincipalIdealRing (integerRing ℓ E) := by
  obtain ⟨ϖ, h, h0, hϖ⟩ := exists_uniformizer E
  have := isDiscreteValuationRing_integerRing (ϖ := ⟨ϖ, h, ((hϖ ϖ h).2 le_rfl).le⟩)
    (fun h ↦ h0 (congrArg Subtype.val h)) hϖ
  infer_instance

/-- The residue field of a finite extension of `ℚ_ℓ` is finite. -/
theorem finite_quotient_uniformizer [FiniteDimensional ℚ_[ℓ] E] :
    Finite (integerRing ℓ E ⧸ Ideal.span {ϖ}) := by
  obtain ⟨t, hts, ht, h⟩ :=
    finite_approx_of_totallyBounded (isCompact_integerRing E).totallyBounded 1 one_pos
  have := ht.to_subtype
  refine .of_surjective (fun y : t ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) ⟨y.1, hts y.2⟩) fun z ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (h x.2)
  refine ⟨⟨y, hy⟩, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (dvd_integerRing hϖ₀ ?_)))⟩
  refine (hϖ _ (sub_mem (hts hy).1 x.2.1)).1 ?_
  rwa [mem_ball, dist_comm, dist_eq_norm] at hxy

omit hϖ₀ in
/-- A sequence of integers in which every member is a multiple of the next one is zero. -/
theorem eq_zero_of_forall_eq_mul {x : ℕ → PadicAlgCl ℓ} (hx : ∀ n, ‖x n‖ ≤ 1)
    (h : ∀ n, x n = ϖ.1 * x (n + 1)) (n : ℕ) : x n = 0 := by
  have h1 : ‖ϖ.1‖ < 1 := (hϖ ϖ.1 ϖ.2.1).2 le_rfl
  have h2 (k n : ℕ) : ‖x n‖ ≤ ‖ϖ.1‖ ^ k := by
    induction k generalizing n with
    | zero => simpa using hx n
    | succ k ih =>
      rw [h, norm_mul, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)
  exact norm_le_zero_iff.1 (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1) fun k ↦ h2 k n)

omit hϖ₀ in
/-- Sequences of functions with values in the ring of integers have adic sums. -/
theorem exists_adicSums [FiniteDimensional ℚ_[ℓ] E] {T : Type*} [TopologicalSpace T]
    {y : ℕ → C(T, PadicAlgCl ℓ)} (hy : ∀ n t, y n t ∈ integerRing ℓ E) :
    ∃ x : ℕ → C(T, PadicAlgCl ℓ), (∀ n t, x n t ∈ integerRing ℓ E) ∧
      ∀ n t, x n t = y n t + ϖ.1 * x (n + 1) t := by
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[ℓ] E
  have h1 : ‖ϖ.1‖ < 1 := (hϖ ϖ.1 ϖ.2.1).2 le_rfl
  let f (n k : ℕ) (t : T) : E := ⟨ϖ.1, ϖ.2.1⟩ ^ k * ⟨y (n + k) t, (hy _ t).1⟩
  have hf (n k : ℕ) (t : T) : ‖f n k t‖ ≤ ‖ϖ.1‖ ^ k := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) k) (hy (n + k) t).2
  have hs := summable_geometric_of_lt_one (norm_nonneg _) h1
  have hs' (n : ℕ) (t : T) : Summable fun k ↦ f n k t := .of_norm_bounded hs fun k ↦ hf n k t
  refine ⟨fun n ↦ ⟨fun t ↦ (∑' k, f n k t : E), continuous_subtype_val.comp
    (continuous_tsum (fun k ↦ ?_) hs fun k t ↦ hf n k t)⟩, fun n t ↦ ?_, fun n t ↦ ?_⟩
  · exact continuous_const.mul ((y (n + k)).continuous.subtype_mk _)
  · refine ⟨(∑' k, f n k t : E).2, ?_⟩
    exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun k ↦
      (hf n k t).trans (pow_le_one₀ (norm_nonneg _) h1.le)
  · have h2 (k : ℕ) : f n (k + 1) t = ⟨ϖ.1, ϖ.2.1⟩ * f (n + 1) k t := by
      have h3 : n + (k + 1) = n + 1 + k := by omega
      simp only [f, h3, pow_succ', mul_assoc]
    have h3 := (hs' n t).tsum_eq_zero_add
    simp only [h2, tsum_mul_left] at h3
    refine (congrArg Subtype.val h3).trans ?_
    simp [f]

omit hϖ₀

/-- The ring of integers of a finite extension of `ℚ_ℓ` is complete. -/
theorem hasAdicSums_integerRing [FiniteDimensional ℚ_[ℓ] E] :
    HasAdicSums ϖ (integerRing ℓ E) := by
  refine hasAdicSums_iff.2 fun y ↦ ?_
  obtain ⟨x, hx, hx'⟩ := exists_adicSums hϖ (T := Unit) (y := fun n ↦ .const _ (y n).1)
    fun n _ ↦ (y n).2
  refine ⟨fun n ↦ ⟨x n (), hx n ()⟩, fun n ↦ Subtype.ext (hx' n ()), fun x' h ↦ funext fun n ↦
    Subtype.ext (sub_eq_zero.1 ?_)⟩
  refine eq_zero_of_forall_eq_mul hϖ (x := fun n ↦ (x' n).1 - x n ()) (fun n ↦
    (sub_mem (x' n).2 (hx n ())).2) (fun n ↦ ?_) n
  rw [hx' n (), h n]
  simp [mul_sub]

/-- The functions with values in the ring of integers of a finite extension of `ℚ_ℓ` form a
complete ring. -/
theorem hasAdicSums_subringSections [FiniteDimensional ℚ_[ℓ] E] {X : Scheme.{u}} (U : X.ProEtᵒᵖ) :
    HasAdicSums (⟨constantSection ℓ U ϖ, fun _ ↦ ϖ.2⟩ : subringSections (integerRing ℓ E) X U)
      (subringSections (integerRing ℓ E) X U) := by
  refine hasAdicSums_iff.2 fun y ↦ ?_
  obtain ⟨x, hx, hx'⟩ := exists_adicSums hϖ (y := fun n ↦ (y n).1.down.1) fun n t ↦ (y n).2 t
  refine ⟨fun n ↦ ⟨⟨x n, fun t ↦ ⟨E, inferInstance, .of_forall fun t ↦ (hx n t).1⟩⟩, hx n⟩,
    fun n ↦ Subtype.ext (ULift.ext _ _ (Subtype.ext (ContinuousMap.ext (hx' n)))), fun x' h ↦
      funext fun n ↦ Subtype.ext (ULift.ext _ _ (Subtype.ext (ContinuousMap.ext fun t ↦
        sub_eq_zero.1 ?_)))⟩
  refine eq_zero_of_forall_eq_mul hϖ (x := fun n ↦ (x' n).1.down.1 t - x n t) (fun n ↦
    (sub_mem ((x' n).2 t) (hx n t)).2) (fun n ↦ ?_) n
  have h2 : (x' n).1.down.1 t = (y n).1.down.1 t + ϖ.1 * (x' (n + 1)).1.down.1 t :=
    congrArg (fun s : subringSections (integerRing ℓ E) X U ↦ s.1.down.1 t) (h n)
  rw [hx' n t, h2]
  ring

omit hϖ

variable (E) in
/-- On a compact space a continuous function to a finite extension of `ℚ_ℓ` is a linear combination
of functions with values in any ring of integers. -/
theorem exists_eq_sum_of_mem_adicFunctions {U : Type*} [TopologicalSpace U] [CompactSpace U]
    {f : C(U, PadicAlgCl ℓ)} (hf : f ∈ adicFunctions ℓ U) : ∃ (n : ℕ) (a : Fin n → PadicAlgCl ℓ)
      (g : Fin n → C(U, PadicAlgCl ℓ)), (∀ i x, g i x ∈ integerRing ℓ E) ∧
        ∀ x, f x = ∑ i, a i * g i x := by
  obtain ⟨F, _, hF⟩ := exists_finiteDimensional ℓ ⟨f, hf⟩
  let b := Module.finBasis ℚ_[ℓ] F
  let c : C(U, Fin (Module.finrank ℚ_[ℓ] F) → ℚ_[ℓ]) := ⟨fun x ↦ b.equivFun ⟨f x, hF x⟩,
    (LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap).comp
      (f.continuous.subtype_mk _)⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : 0 < ‖c‖ + 1))
    (Padic.norm_p_lt_one (p := ℓ))
  have hℓ : (ℓ : PadicAlgCl ℓ) ^ N ≠ 0 := pow_ne_zero N (norm_pos_iff.1 (norm_prime ℓ).1)
  refine ⟨_, fun i ↦ b i / ℓ ^ N, fun i ↦ ⟨fun x ↦ algebraMap ℚ_[ℓ] _ (ℓ ^ N * c x i), ?_⟩,
    fun i x ↦ ⟨algebraMap_mem E _, ?_⟩, fun x ↦ ?_⟩
  · exact (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp
      (continuous_const.mul ((continuous_apply i).comp c.continuous))
  · refine (PadicAlgCl.norm_extends ℓ _).trans_le ?_
    rw [norm_mul, norm_pow]
    have h1 : ‖c x i‖ ≤ ‖c‖ + 1 :=
      ((norm_le_pi_norm (c x) i).trans (c.norm_coe_le_norm x)).trans (by linarith)
    exact (mul_le_mul hN.le h1 (norm_nonneg _) (by positivity)).trans
      (inv_mul_cancel₀ (by positivity)).le
  · have h1 := congrArg Subtype.val (b.sum_equivFun ⟨f x, hF x⟩)
    refine h1.symm.trans ((AddSubmonoidClass.coe_finsetSum _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ ?_))
    simp only [ContinuousMap.coe_mk, map_mul, map_pow, map_natCast]
    rw [← mul_assoc, div_mul_cancel₀ _ hℓ, mul_comm, ← Algebra.smul_def]
    rfl

end ComparisonTheorems.GeometricCanonicalBasis
