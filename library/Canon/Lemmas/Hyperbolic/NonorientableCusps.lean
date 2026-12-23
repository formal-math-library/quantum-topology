/-
A group of isometries of hyperbolic 3-space whose orbit space is not orientable, has finite volume
and is not compact.
-/
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.PicardVolume

/-!
# A cusped hyperbolic 3-manifold that is not orientable

The reflection `(z, t) ↦ (conj z, t)` conjugates the Picard group `SL(2, ℤ[i])` to itself.  This
file studies the group `Hyperbolic.GlideGroup.isomGroup` of the isometries `A ρᵏ`, where `ρ` is the
reflection, `k` an integer and `A` a matrix of the Picard group that is congruent to that of
`z ↦ z + k` modulo 4.  It contains the glide reflection `(z, t) ↦ (conj z + 1, t)`.

## Main results

* `Hyperbolic.GlideGroup.eq_one_of_mem_of_fixed`: only the identity fixes a point.
* `Hyperbolic.GlideGroup.finite_closedBall_inter`: the group acts properly discontinuously.
* `Hyperbolic.GlideGroup.exists_measurableSet_volume_lt_top`: a set of finite volume meets every
  orbit.
* `Hyperbolic.GlideGroup.not_compactSpace`: the orbit space is not compact.
-/

open Matrix Complex Set Metric
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic.GlideGroup

open Picard UpperHalfSpace

/-- The matrix `A` of the Picard group is congruent to that of `z ↦ z + k` modulo 4. -/
def IsCong (A : SL(2, GaussianInt)) (k : ℤ) : Prop :=
  ∃ D : Matrix (Fin 2) (Fin 2) GaussianInt, (A : Matrix (Fin 2) (Fin 2) GaussianInt) =
    !![1, (k : GaussianInt); 0, 1] + (4 : GaussianInt) • D

/-- The product of matrices congruent to those of `z ↦ z + k` and `z ↦ z + l`. -/
theorem IsCong.mul {A B : SL(2, GaussianInt)} {k l : ℤ} (hA : IsCong A k) (hB : IsCong B l) :
    IsCong (A * B) (k + l) := by
  obtain ⟨D, hD⟩ := hA
  obtain ⟨E, hE⟩ := hB
  refine ⟨!![1, (k : GaussianInt); 0, 1] * E + D * !![1, (l : GaussianInt); 0, 1] +
    (4 : GaussianInt) • (D * E), ?_⟩
  have hU : (!![1, (k : GaussianInt); 0, 1] : Matrix (Fin 2) (Fin 2) GaussianInt) *
      !![1, (l : GaussianInt); 0, 1] = !![1, ((k + l : ℤ) : GaussianInt); 0, 1] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  rw [Matrix.SpecialLinearGroup.coe_mul, hD, hE, ← hU]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
  abel

/-- The inverse of a matrix congruent to that of `z ↦ z + k`. -/
theorem IsCong.inv {A : SL(2, GaussianInt)} {k : ℤ} (hA : IsCong A k) : IsCong A⁻¹ (-k) := by
  obtain ⟨D, hD⟩ := hA
  refine ⟨D.adjugate, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_inv, hD, Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- The complex conjugate of a matrix congruent to that of `z ↦ z + k`. -/
theorem IsCong.conj {A : SL(2, GaussianInt)} {k : ℤ} (hA : IsCong A k) :
    IsCong (SpecialLinearGroup.map (starRingEnd GaussianInt) A) k := by
  obtain ⟨D, hD⟩ := hA
  refine ⟨D.map (starRingEnd GaussianInt), ?_⟩
  ext i j : 1
  have h := congrArg (starRingEnd GaussianInt) (congrFun (congrFun hD i) j)
  have h4 : (starRingEnd GaussianInt) 4 = 4 := map_ofNat _ 4
  rw [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, h]
  fin_cases i <;> fin_cases j <;> simp [h4]

/-- If the Möbius transformation of a matrix congruent to that of `z ↦ z + k` has a fixed point,
then the matrix is 1. -/
theorem IsCong.eq_one {A : SL(2, GaussianInt)} {k : ℤ} (hA : IsCong A k) {p : UpperHalfSpace}
    (hp : toSL A • p = p) : A = 1 := by
  obtain ⟨D, hD⟩ := hA
  have h00 : A 0 0 = 1 + 4 * D 0 0 := by
    have := congrFun (congrFun hD 0) 0
    simpa using this
  have h11 : A 1 1 = 1 + 4 * D 1 1 := by
    have := congrFun (congrFun hD 1) 1
    simpa using this
  rcases (exists_smul_eq_self_iff (toSL A)).1 ⟨p, hp⟩ with h | h | ⟨-, h⟩
  · exact toSL_injective (h.trans (map_one _).symm)
  · exfalso
    have h1 : (toSL A) 0 0 = -1 := by
      rw [h]
      simp
    rw [toSL_apply, h00] at h1
    have h2 : 1 + 4 * D 0 0 = -1 := by
      rw [← GaussianInt.toComplex_inj, h1]
      simp
    have h3 := congrArg Zsqrtd.re h2
    simp at h3
    omega
  · exfalso
    have h1 : (toSL A 0 0 + toSL A 1 1).re = ((2 + 4 * (D 0 0 + D 1 1).re : ℤ) : ℝ) := by
      have h4 : GaussianInt.toComplex 4 = 4 := map_ofNat _ 4
      rw [toSL_apply, toSL_apply, h00, h11]
      push_cast
      rw [GaussianInt.intCast_re]
      simp [h4]
      ring
    rw [h1, abs_lt] at h
    obtain ⟨h2, h3⟩ := h
    have h2' : -2 < 2 + 4 * (D 0 0 + D 1 1).re := by exact_mod_cast h2
    have h3' : 2 + 4 * (D 0 0 + D 1 1).re < 2 := by exact_mod_cast h3
    omega

/-- The matrix 1 is congruent to that of `z ↦ z + k` only if `k` is a multiple of 4. -/
theorem IsCong.dvd_of_one {k : ℤ} (h : IsCong 1 k) : 4 ∣ k := by
  obtain ⟨D, hD⟩ := h
  have h01 := congrArg Zsqrtd.re (congrFun (congrFun hD 0) 1)
  simp at h01
  omega

/-- Even powers of the reflection are 1. -/
theorem reflection_zpow_of_even {k : ℤ} (hk : Even k) : reflection ^ k = 1 := by
  obtain ⟨m, rfl⟩ := hk
  rw [← two_mul, zpow_mul, zpow_ofNat, pow_two, reflection_mul_reflection, one_zpow]

/-- Odd powers of the reflection are the reflection. -/
theorem reflection_zpow_of_odd {k : ℤ} (hk : Odd k) : reflection ^ k = reflection := by
  obtain ⟨m, rfl⟩ := hk
  rw [zpow_add_one, reflection_zpow_of_even (even_two_mul m), one_mul]

/-- The reflection conjugates the Möbius transformation of a matrix of the Picard group to that of
the complex conjugate matrix. -/
theorem reflection_mul_moebius_toSL (A : SL(2, GaussianInt)) :
    reflection * moebius (toSL A) =
      moebius (toSL (SpecialLinearGroup.map (starRingEnd GaussianInt) A)) * reflection := by
  have h : toSL (SpecialLinearGroup.map (starRingEnd GaussianInt) A) =
      SpecialLinearGroup.map (starRingEnd ℂ) (toSL A) := by
    ext i j
    rw [toSL_apply, SpecialLinearGroup.map_apply_coe, SpecialLinearGroup.map_apply_coe,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply,
      toSL_apply]
    exact GaussianInt.toComplex_star _
  rw [h, ← reflection_mul_moebius_mul_reflection, mul_assoc, reflection_mul_reflection, mul_one]

/-- The powers of the reflection normalise the matrices congruent to that of `z ↦ z + l`. -/
theorem exists_reflection_zpow_mul (k : ℤ) {B : SL(2, GaussianInt)} {l : ℤ} (hB : IsCong B l) :
    ∃ B', IsCong B' l ∧ reflection ^ k * moebius (toSL B) = moebius (toSL B') * reflection ^ k := by
  rcases Int.even_or_odd k with hk | hk
  · exact ⟨B, hB, by rw [reflection_zpow_of_even hk, one_mul, mul_one]⟩
  · exact ⟨_, hB.conj, by rw [reflection_zpow_of_odd hk, reflection_mul_moebius_toSL]⟩

/-- The group of the isometries `A ρᵏ`, where `ρ` is the reflection and `A` is congruent to the
matrix of `z ↦ z + k` modulo 4. -/
def isomGroup : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) where
  carrier := {f | ∃ (A : SL(2, GaussianInt)) (k : ℤ),
    IsCong A k ∧ f = moebius (toSL A) * reflection ^ k}
  mul_mem' := by
    rintro _ _ ⟨A, k, hA, rfl⟩ ⟨B, l, hB, rfl⟩
    obtain ⟨B', hB', h⟩ := exists_reflection_zpow_mul k hB
    refine ⟨A * B', k + l, hA.mul hB', ?_⟩
    rw [mul_assoc, ← mul_assoc (reflection ^ k), h, map_mul, map_mul, zpow_add]
    simp only [mul_assoc]
  one_mem' := ⟨1, 0, ⟨0, by rw [smul_zero, add_zero, Int.cast_zero]; exact Matrix.one_fin_two⟩, by
    rw [map_one, map_one, zpow_zero, one_mul]⟩
  inv_mem' := by
    rintro _ ⟨A, k, hA, rfl⟩
    obtain ⟨B', hB', h⟩ := exists_reflection_zpow_mul (-k) hA.inv
    refine ⟨B', -k, hB', ?_⟩
    rw [_root_.mul_inv_rev, ← zpow_neg, ← map_inv, ← map_inv, h]

/-- Only the identity of the group has a fixed point. -/
theorem eq_one_of_mem_of_fixed (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (hf : f ∈ isomGroup)
    (p : UpperHalfSpace) (hp : f p = p) : f = 1 := by
  obtain ⟨A, k, hA, rfl⟩ := hf
  rcases Int.even_or_odd k with hk | hk
  · rw [reflection_zpow_of_even hk, mul_one] at hp ⊢
    rw [hA.eq_one hp, map_one, map_one]
  · exfalso
    have h2 : (moebius (toSL A) * reflection ^ k) * (moebius (toSL A) * reflection ^ k) =
        moebius (toSL (A * SpecialLinearGroup.map (starRingEnd GaussianInt) A)) := by
      rw [reflection_zpow_of_odd hk, mul_assoc, ← mul_assoc reflection,
        reflection_mul_moebius_toSL, mul_assoc _ reflection, reflection_mul_reflection, mul_one,
        map_mul, map_mul]
    have h3 := hA.mul hA.conj
    have h4 : toSL (A * SpecialLinearGroup.map (starRingEnd GaussianInt) A) • p = p := by
      rw [← moebius_apply, ← h2, IsometryEquiv.mul_apply, hp, hp]
    rw [h3.eq_one h4] at h3
    have h5 := h3.dvd_of_one
    obtain ⟨m, rfl⟩ := hk
    omega

/-- The group contains the glide reflection `(z, t) ↦ (conj z + 1, t)`. -/
theorem glide_mem : glide ∈ isomGroup := by
  refine ⟨transl 1, 1, ⟨0, ?_⟩, ?_⟩
  · rw [smul_zero, add_zero, Int.cast_one]
    rfl
  · rw [zpow_one, glide_eq]
    congr 1
    refine IsometryEquiv.ext fun p => UpperHalfSpace.ext ?_ ?_
    · rw [moebius_apply, transl_smul_z, translation_apply_z, map_one]
    · rw [moebius_apply, transl_smul_t, translation_apply_t]

/-- The group acts properly discontinuously. -/
theorem finite_closedBall_inter (c : UpperHalfSpace) (r : ℝ) :
    {f : UpperHalfSpace ≃ᵢ UpperHalfSpace | f ∈ isomGroup ∧
      (f '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
  set R : ℝ := r + dist c (reflection c) with hR
  have hfin := finite_norm_le ⌊2 * Real.cosh (2 * dist basePoint c + 2 * R)⌋
  refine ((hfin.prod (toFinite {1, reflection})).image
    fun x => moebius (toSL x.1) * x.2).subset ?_
  rintro _ ⟨⟨A, k, -, rfl⟩, _, ⟨x, hx, rfl⟩, hy⟩
  have hk : reflection ^ k = 1 ∨ reflection ^ k = reflection := by
    rcases Int.even_or_odd k with hk | hk
    · exact Or.inl (reflection_zpow_of_even hk)
    · exact Or.inr (reflection_zpow_of_odd hk)
  refine ⟨(A, reflection ^ k), ⟨fun i j => ?_, hk⟩, rfl⟩
  have hsub : closedBall c r ⊆ closedBall c R := closedBall_subset_closedBall (by
    rw [hR]
    linarith [dist_nonneg (x := c) (y := reflection c)])
  have hx' : (reflection ^ k) x ∈ closedBall c R := by
    rcases hk with hk | hk
    · rw [hk]
      exact hsub hx
    · rw [hk, mem_closedBall]
      have h1 := dist_triangle (reflection x) (reflection c) c
      rw [reflection.dist_eq, dist_comm (reflection c)] at h1
      exact h1.trans (by rw [hR]; gcongr; exact hx)
  have h := normSq_entries_le_of_inter (toSL A) c R ⟨_, ⟨_, hx', rfl⟩, hsub hy⟩
  refine Int.le_floor.2 (le_trans ?_ h)
  rw [normSq_entries_eq]
  exact norm_entry_le A i j

/-- Finitely many matrices of the Picard group represent the classes modulo 4. -/
theorem exists_finite_reps :
    ∃ V : Set SL(2, GaussianInt), V.Finite ∧ ∀ g, ∃ v ∈ V, IsCong (v⁻¹ * g) 0 := by
  let κ : SL(2, GaussianInt) → Fin 2 → Fin 2 → ZMod 4 × ZMod 4 :=
    fun g i j => (((g i j).re : ZMod 4), ((g i j).im : ZMod 4))
  obtain ⟨V, -, hbij⟩ := exists_subset_bijOn univ κ
  refine ⟨V, Set.Finite.of_finite_image (toFinite _) hbij.injOn, fun g => ?_⟩
  obtain ⟨v, hv, hvg⟩ : κ g ∈ κ '' V := by
    rw [hbij.image_eq]
    exact ⟨g, mem_univ g, rfl⟩
  have hE : ∀ i j, ∃ d : GaussianInt, g i j = v i j + 4 * d := fun i j => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (congrFun (congrFun hvg i) j)
    obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
    obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2
    refine ⟨⟨a, b⟩, ?_⟩
    ext
    · simp
      push_cast at ha
      linarith
    · simp
      push_cast at hb
      linarith
  choose E hE using hE
  refine ⟨v, hv, (v⁻¹ : SL(2, GaussianInt)) * of E, ?_⟩
  have hg : (g : Matrix (Fin 2) (Fin 2) GaussianInt) = v + (4 : GaussianInt) • of E := by
    ext i j : 1
    exact hE i j
  rw [Matrix.SpecialLinearGroup.coe_mul, hg, mul_add, Matrix.mul_smul,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Int.cast_zero, ← Matrix.one_fin_two]

open MeasureTheory in
/-- A measurable set of finite volume meets every orbit of the group. -/
theorem exists_measurableSet_volume_lt_top :
    ∃ F : Set UpperHalfSpace, MeasurableSet F ∧ volume F < ⊤ ∧ ∀ p, ∃ f ∈ isomGroup, f p ∈ F := by
  obtain ⟨V, hV, hVg⟩ := exists_finite_reps
  refine ⟨⋃ v ∈ V, moebius (toSL v⁻¹) '' fundSet, ?_, ?_, fun p => ?_⟩
  · exact hV.measurableSet_biUnion fun v _ => (isClosed_smul_fundSet _).measurableSet
  · refine measure_biUnion_lt_top hV fun v _ => ?_
    rw [volume_image_isometryEquiv]
    exact volume_fundSet_lt_top
  · obtain ⟨g, hg⟩ := exists_smul_mem_fundSet p
    obtain ⟨v, hv, hvg⟩ := hVg g
    refine ⟨moebius (toSL (v⁻¹ * g)), ⟨v⁻¹ * g, 0, hvg, by rw [zpow_zero, mul_one]⟩,
      mem_biUnion hv ⟨toSL g • p, hg, ?_⟩⟩
    rw [map_mul, map_mul, IsometryEquiv.mul_apply]
    rfl

/-- A space with a complete hyperbolic structure whose group contains the glide reflection
`(z, t) ↦ (conj z + 1, t)` is not compact. -/
theorem not_compactSpace {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    (hS : glide ∈ S.Γ) : ¬ CompactSpace X := by
  intro _
  obtain ⟨K, hK, hcov⟩ := S.exists_isCompact_forall_exists_mem
  obtain ⟨ε, hε, hle⟩ := S.exists_pos_forall_le_dist_apply hK
  have h1 : ∀ p, ε ≤ dist p (glide p) := fun p => by
    obtain ⟨γ, hγ, hp⟩ := hcov p
    have h := hle (γ p) hp (γ * glide * γ⁻¹) (mul_mem (mul_mem hγ hS) (inv_mem hγ)) fun h => by
      have h2 : glide = 1 := by
        rw [mul_inv_eq_one, mul_eq_left] at h
        exact h
      have h3 := congrArg UpperHalfSpace.z (DFunLike.congr_fun h2 basePoint)
      rw [glide_apply_z, basePoint_z] at h3
      simp [basePoint_z] at h3
    rwa [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self,
      γ.dist_eq] at h
  have hc : 0 < Real.cosh ε - 1 := sub_pos.2 (Real.one_lt_cosh.2 hε.ne')
  obtain ⟨t, ht⟩ := exists_gt (max 1 (Real.cosh ε - 1)⁻¹)
  have ht1 : 1 < t := (le_max_left _ _).trans_lt ht
  have ht2 : (Real.cosh ε - 1)⁻¹ < t := (le_max_right _ _).trans_lt ht
  have h2 := Real.cosh_le_cosh.2 (abs_le_abs_of_nonneg hε.le
    (h1 (UpperHalfSpace.mk 0 t (one_pos.trans ht1))))
  rw [cosh_dist, glide_apply_z, glide_apply_t, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, map_zero,
    zero_add, zero_sub, normSq_neg, normSq_one, sub_self] at h2
  rw [inv_lt_comm₀ hc (one_pos.trans ht1)] at ht2
  have h3 : (1 + 0 ^ 2) / (2 * t * t) ≤ t⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end Hyperbolic.GlideGroup
