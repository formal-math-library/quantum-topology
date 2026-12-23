/-
Translation invariant operators over the round cylinder on weighted spaces.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Unperturbed
import Canon.Lemmas.InstantonFloer.TrivialConnection.Range

/-!
# Operators on weighted spaces over the round cylinder

Multiplication by `exp(ε t)` carries the space `exp(-ε t) L²` over the cylinder on the round sphere
to `L²`, and an operator `d/dt + K₀ + Z` to `d/dt + K₀ + Z - ε`.

## Main results

* `SingularInstanton.TrivialConnection.isImage_iff`: the graph of the operator in the weighted
  space.
* `SingularInstanton.TrivialConnection.bijOn_extend`: the operator is a bijection between the
  weighted spaces if the entries of `Z - ε` lie strictly between `-3` and `0`.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open MeasureTheory Metric Filter

noncomputable section

namespace SingularInstanton.TrivialConnection

/-- The spaces over the cylinder on the round sphere. -/
abbrev roundData : SobolevData := cylinderData (sphere 0 1) 1

/-- The class `u` times the weight `exp(ε t)`. -/
def weighted (ε : ℝ) (u : SectionClass) (q : ℝ × EuclideanSpace ℝ (Fin 4)) :
    ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) := Real.exp (ε * q.1) • u q

/-- The form of the round metric on the values. -/
theorem valueForm_one (x : ℍ[ℝ]) (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    valueForm 1 x v = valueInner v v := by
  simp [valueForm, valueInner, Matrix.one_apply]

/-- The weighted norm as an integral. -/
theorem normSq_roundData (ε : ℝ) (u : SectionClass) :
    roundData.normSq roundData.norm ε u =
      ∫⁻ q, ENNReal.ofReal (valueInner (weighted ε u q) (weighted ε u q)) ∂cylinderMeasure := by
  rw [SobolevData.normSq_eq]
  refine lintegral_congr fun q => congrArg ENNReal.ofReal ?_
  rw [energy_cylinderData (by exact Matrix.PosDef.one), valueAt_ofClass, valueForm_one, weighted,
    ← valueForm_one 0, ← valueForm_one 0, valueForm_smul, ← Real.exp_nat_mul]
  simp [mul_assoc]

/-- The weighted norm is equivalent to that of `L²`. -/
theorem eLpNorm_weighted_sq_le (ε : ℝ) (u : SectionClass) :
    eLpNorm (weighted ε u) 2 cylinderMeasure ^ 2 ≤ roundData.normSq roundData.norm ε u ∧
      roundData.normSq roundData.norm ε u ≤ 4 * eLpNorm (weighted ε u) 2 cylinderMeasure ^ 2 :=
  normSq_roundData ε u ▸ eLpNorm_sq_le _

/-- The class times the weight is measurable. -/
theorem aestronglyMeasurable_weighted (ε : ℝ) (u : SectionClass) :
    AEStronglyMeasurable (weighted ε u) cylinderMeasure :=
  (by fun_prop : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 4) =>
    Real.exp (ε * q.1)).aestronglyMeasurable.smul u.aestronglyMeasurable

/-- A class has finite weighted norm if it is square integrable when multiplied by the weight. -/
theorem memLp_weighted_iff {ε : ℝ} {u : SectionClass} :
    MemLp (weighted ε u) 2 cylinderMeasure ↔ roundData.normSq roundData.norm ε u < ⊤ := by
  obtain ⟨h1, h2⟩ := eLpNorm_weighted_sq_le ε u
  exact ⟨fun h => h2.trans_lt (ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top h.2)),
    fun h => ⟨aestronglyMeasurable_weighted ε u,
      (ENNReal.pow_lt_top_iff.1 (h1.trans_lt h)).resolve_right two_ne_zero⟩⟩

/-- The difference of two classes times the weight. -/
theorem weighted_sub (ε : ℝ) (u w : SectionClass) :
    weighted ε (u - w) =ᵐ[cylinderMeasure] weighted ε u - weighted ε w := by
  filter_upwards [AEEqFun.coeFn_sub u w] with q hq
  rw [weighted, hq, Pi.sub_apply, smul_sub]
  rfl

/-- Convergence in the weighted norm is convergence of the sections times the weight in `L²`. -/
theorem tendsto_normSq_iff {ε : ℝ} {a : ℕ → SectionClass} {u : SectionClass}
    {A : ℕ → Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure}
    {U : Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure}
    (hA : ∀ n, A n =ᵐ[cylinderMeasure] weighted ε (a n)) (hU : U =ᵐ[cylinderMeasure] weighted ε u) :
    Tendsto (fun n => roundData.normSq roundData.norm ε (a n - u)) atTop (𝓝 0) ↔
      Tendsto A atTop (𝓝 U) := by
  have h1 : ∀ n, edist (A n) U = eLpNorm (weighted ε (a n - u)) 2 cylinderMeasure := fun n => by
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae (((hA n).sub hU).trans (weighted_sub ε (a n) u).symm)
  have h2 := fun n => eLpNorm_weighted_sq_le ε (a n - u)
  rw [tendsto_iff_edist_tendsto_0]
  simp only [← h1] at h2
  constructor <;> intro h
  · have h3 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun n => (h2 n).1
    have h4 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp h3
    refine (h4.congr fun n => ?_).trans_eq (by simp)
    rw [Function.comp_apply, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) fun n => (h2 n).2
    have h3 := ENNReal.Tendsto.const_mul (a := 4) ((ENNReal.continuous_pow 2).tendsto 0 |>.comp h)
      (.inr (by simp))
    simpa using h3

/-- Smooth sections with compact support over the whole cylinder. -/
theorem exists_testPath_eq {φ : PairPath} (hφ : φ ∈ roundData.testSections) :
    ∃ p, testPath p = φ := by
  rw [testSections_cylinderData] at hφ
  exact ⟨(⟨_, hφ.1⟩, fun a => ⟨_, hφ.2 a⟩), rfl⟩

/-- The class in `L²` of `exp(ε t) p`. -/
theorem toL2_onPairs_expMap (ε : ℝ) (p : testSpace × (Fin 3 → testSpace)) :
    toL2 (onPairs (expMap ε) p) =ᵐ[cylinderMeasure] weighted ε (toClass (testPath p)) := by
  filter_upwards [(memLp_valueAt (onPairs (expMap ε) p)).coeFn_toLp,
    coeFn_toClass (memLp_valueAt p).1] with q h1 h2
  rw [weighted, h2]
  exact h1

/-- Every element of `L²` is a class times the weight. -/
theorem exists_weighted_eq (ε : ℝ) (U : Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure) :
    ∃ u : SectionClass, U =ᵐ[cylinderMeasure] weighted ε u := by
  have hu : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin 4) =>
      Real.exp (-ε * q.1) • U q) cylinderMeasure :=
    (by fun_prop : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 4) =>
      Real.exp (-ε * q.1)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable U)
  refine ⟨AEEqFun.mk _ hu, ?_⟩
  filter_upwards [AEEqFun.coeFn_mk _ hu] with q hq
  rw [weighted, hq, smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]

/-- The weighted space consists of the classes that are in `L²` when multiplied by the weight. -/
theorem mem_values_iff {ε : ℝ} {u : SectionClass} :
    u ∈ roundData.values ε ↔ ∃ U : Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure,
      U =ᵐ[cylinderMeasure] weighted ε u ∧
        ∀ᵐ q ∂cylinderMeasure, (U q).1.re = 0 ∧ ∀ a, ((U q).2 a).re = 0 := by
  have h0 : ∀ {x : ℍ[ℝ]} {t : ℝ}, (Real.exp (ε * t) • x).re = 0 ↔ x.re = 0 := fun {x t} => by
    rw [Quaternion.re_smul, smul_eq_zero, or_iff_right (Real.exp_pos _).ne']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(memLp_weighted_iff.2 h2).toLp, MemLp.coeFn_toLp _, ?_⟩
    filter_upwards [(memLp_weighted_iff.2 h2).coeFn_toLp, h1] with q h3 h4
    rw [h3]
    exact ⟨h0.2 h4.1, fun a => h0.2 (h4.2.1 a)⟩
  · rintro ⟨U, h1, h2⟩
    refine ⟨?_, memLp_weighted_iff.1 ((Lp.memLp U).ae_eq h1)⟩
    filter_upwards [h1, h2, SobolevData.ae_norm_eq_one] with q h3 h4 h5
    rw [h3] at h4
    exact ⟨h0.1 h4.1, fun a => h0.1 (h4.2 a), fun h => (h (mem_sphere_zero_iff_norm.2 h5)).elim⟩

section Operator

variable {D : PairPath → PairPath} {z₀ : ℝ} {z : Fin 3 → ℝ}
  (hD : ∀ p, D (testPath p) = testPath (cylinderMap z₀ z p)) {ε : ℝ}
include hD

/-- The operator in the weighted spaces is an operator in `L²` with another diagonal matrix. -/
theorem isImage_iff {u w : SectionClass} {U W : Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure}
    (hU : U =ᵐ[cylinderMeasure] weighted ε u) (hW : W =ᵐ[cylinderMeasure] weighted ε w) :
    roundData.IsImage D ε u w ↔ IsClosureImage (z₀ - ε) (fun a => z a - ε) U W := by
  have h1 : ∀ p, toL2 (cylinderMap (z₀ - ε) (fun a => z a - ε) (onPairs (expMap ε) p))
      =ᵐ[cylinderMeasure] weighted ε (toClass (D (testPath p))) := fun p => by
    have h := cylinderMap_onPairs_expMap ε (z₀ - ε) (fun a => z a - ε) p
    simp only [sub_add_cancel] at h
    rw [h, hD]
    exact toL2_onPairs_expMap ε _
  constructor
  · rintro ⟨-, -, φ, hφ, h2, h3⟩
    choose p hp using fun n => exists_testPath_eq (hφ n)
    exact ⟨fun n => onPairs (expMap ε) (p n),
      (tendsto_normSq_iff (fun n => hp n ▸ toL2_onPairs_expMap ε (p n)) hU).1 h2,
      (tendsto_normSq_iff (fun n => hp n ▸ h1 (p n)) hW).1 h3⟩
  · rintro ⟨p, h2, h3⟩
    have h6 : ∀ n, onPairs (expMap ε) (onPairs (expMap (-ε)) (p n)) = p n := fun n => by
      have h7 : ∀ f, expMap ε (expMap (-ε) f) = f := fun f => testSpace_ext fun t x _ => by
        show Real.exp (ε * t) • Real.exp (-ε * t) • f.1 t x = f.1 t x
        rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
      exact Prod.ext (h7 _) (funext fun a => h7 _)
    refine ⟨mem_values_iff.2 ⟨U, hU, ae_re_eq_zero_of_tendsto h2⟩,
      mem_values_iff.2 ⟨W, hW, ae_re_eq_zero_of_tendsto h3⟩,
      fun n => testPath (onPairs (expMap (-ε)) (p n)), fun n => ?_,
      (tendsto_normSq_iff (fun n => ?_) hU).2 h2, (tendsto_normSq_iff (fun n => ?_) hW).2 h3⟩
    · rw [testSections_cylinderData]
      exact testPath_mem _
    · have h7 := toL2_onPairs_expMap ε (onPairs (expMap (-ε)) (p n))
      rwa [h6] at h7
    · have h7 := h1 (onPairs (expMap (-ε)) (p n))
      rwa [h6] at h7

variable {δ : ℝ} (h0 : 0 < δ) (h3 : δ < 3 / 2) (hz₀ : |3 / 2 + (z₀ - ε)| ≤ 3 / 2 - δ)
  (hz : ∀ a, |3 / 2 + (z a - ε)| ≤ 3 / 2 - δ)
include h0 h3 hz₀ hz

/-- The operator is a bijection between the weighted spaces. -/
theorem bijOn_extend (hc : roundData.IsClosable D) :
    Set.BijOn (roundData.extend D ε) (roundData.domain D ε) (roundData.values ε) := by
  have hq := isQuadratic_cylinderData (V := sphere 0 1) (G := 1) isOpen_univ
    (Set.univ_inter _).symm (fun a d => contDiffOn_const) fun _ _ => Matrix.PosDef.one
  have he : ∀ {u w}, roundData.IsImage D ε u w → roundData.extend D ε u = w :=
    SobolevData.extend_eq hq hq hc.toIsTestOperator (hc.eq_zero_of_isImage ε)
  refine ⟨fun u ⟨w, h⟩ => he h ▸ h.2.1, fun u ⟨w, h⟩ u' ⟨w', h'⟩ h4 => ?_, fun w hw => ?_⟩
  · rw [he h, he h'] at h4
    subst h4
    obtain ⟨U, h5, -⟩ := mem_values_iff.1 h.1
    obtain ⟨U', h5', -⟩ := mem_values_iff.1 h'.1
    obtain ⟨W, h6, -⟩ := mem_values_iff.1 h.2.1
    have h7 := (((isImage_iff hD h5 h6).1 h).sub
      ((isImage_iff hD h5' h6).1 h')).norm_le h0 h3 hz₀ hz
    rw [sub_self, norm_zero, mul_zero] at h7
    have h8 : U = U' := sub_eq_zero.1 (norm_le_zero_iff.1 h7)
    refine AEEqFun.ext ?_
    filter_upwards [h5, h5'] with q h9 h9'
    rw [h8, h9'] at h9
    exact (smul_right_injective _ (Real.exp_pos (ε * q.1)).ne' h9).symm
  · obtain ⟨W, h4, h5⟩ := mem_values_iff.1 hw
    obtain ⟨U, h6⟩ := exists_isClosureImage h0 h3 hz₀ hz h5
    obtain ⟨u, h7⟩ := exists_weighted_eq ε U
    have h8 := (isImage_iff hD h7 h4).2 h6
    exact ⟨u, ⟨w, h8⟩, he h8⟩

end Operator

end SingularInstanton.TrivialConnection
