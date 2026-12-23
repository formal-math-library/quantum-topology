/-
The oriented orthonormal frame of two linearly independent vectors of space.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ParallelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SmoothLift

/-!
# The frame of two vectors

Two linearly independent vectors of space have an oriented orthonormal frame, which depends on them
continuously and turns with them.

## Main definitions

* `GaugeAnalysis.Marking.normalPart`: the part of the first vector orthogonal to the second one.
* `GaugeAnalysis.Marking.pairFrame`: the frame.

## Main results

* `GaugeAnalysis.Marking.isRotation_pairFrame`: it is a rotation.
* `GaugeAnalysis.Marking.pairFrame_rotate`: it turns with the vectors.
-/

open scoped Topology Quaternion
open Set InstantonWeb InstantonWeb.FlatModel FarTopology.Excision.ParallelFrame
open FurtherProofs.InstantonKnot.Official (isRotation_of_lifts)

noncomputable section

namespace GaugeAnalysis.Marking

/-- The endomorphism with the columns `u`, `v` and their vector product. -/
def columns (u v : EuclideanSpace ℝ (Fin 3)) : End3 :=
  (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight u +
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight v +
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (vecPart (imQuaternion u * imQuaternion v))

theorem columns_apply (u v x : EuclideanSpace ℝ (Fin 3)) :
    columns u v x = x 0 • u + x 1 • v + x 2 • vecPart (imQuaternion u * imQuaternion v) := rfl

/-- The product of orthogonal vectors is imaginary. -/
theorem re_imQuaternion_mul {u v : EuclideanSpace ℝ (Fin 3)} (h : inner ℝ u v = 0) :
    (imQuaternion u * imQuaternion v).re = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h
  simp only [Quaternion.re_mul, im_re, im_imI, im_imJ, im_imK]
  linarith

/-- Two endomorphisms of space agree if they agree on the axes. -/
theorem end3_ext {S T : End3}
    (h : ∀ k, S (EuclideanSpace.single k 1) = T (EuclideanSpace.single k 1)) : S = T :=
  ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun k => by
    simpa using h k)

/-- Unit vectors are square roots of `-1`. -/
theorem imQuaternion_mul_self {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    imQuaternion u * imQuaternion u = -1 := by
  have hu' := EuclideanSpace.real_norm_sq_eq u
  rw [hu, Fin.sum_univ_three] at hu'
  ext <;> simp [im_re, im_imI, im_imJ, im_imK] <;> linarith

/-- The first axis as a quaternion. -/
theorem imQuaternion_single_zero : imQuaternion (EuclideanSpace.single 0 1) = ⟨0, 1, 0, 0⟩ := by
  ext <;> simp [im_re, im_imI, im_imJ, im_imK]

/-- The second axis as a quaternion. -/
theorem imQuaternion_single_one : imQuaternion (EuclideanSpace.single 1 1) = ⟨0, 0, 1, 0⟩ := by
  ext <;> simp [im_re, im_imI, im_imJ, im_imK]

/-- Conjugation by a unit quaternion is multiplicative. -/
private theorem conj_mul_conj {p : ℍ[ℝ]} (hp : ‖p‖ = 1) (a b : ℍ[ℝ]) :
    p * a * star p * (p * b * star p) = p * (a * b) * star p :=
  calc p * a * star p * (p * b * star p) = p * a * (star p * p) * b * star p := by
        simp only [mul_assoc]
    _ = p * (a * b) * star p := by
        rw [(unit_mul_star hp).2, mul_one, mul_assoc p a b]

/-- Every square root of `-1` is a conjugate of `i` by a unit quaternion. -/
private theorem exists_conj_imI_eq {a : ℍ[ℝ]} (ha : a * a = -1) :
    ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧ p * ⟨0, 1, 0, 0⟩ * star p = a := by
  rw [← imQuaternion_single_zero]
  by_cases hne : a + imQuaternion (EuclideanSpace.single 0 1) = 0
  · have h : Quaternion.normSq (imQuaternion (EuclideanSpace.single 1 1)) = 1 := by
      simp [Quaternion.normSq_def', im_re, im_imI, im_imJ, im_imK]
    rw [Quaternion.normSq_eq_norm_mul_self] at h
    have hj : imQuaternion (EuclideanSpace.single 1 1) * imQuaternion (EuclideanSpace.single 0 1) *
        star (imQuaternion (EuclideanSpace.single 1 1)) =
          -imQuaternion (EuclideanSpace.single 0 1) := by
      ext <;> simp [im_re, im_imI, im_imJ, im_imK]
    exact ⟨imQuaternion (EuclideanSpace.single 1 1),
      by nlinarith [norm_nonneg (imQuaternion (EuclideanSpace.single 1 1))],
      hj.trans (eq_neg_of_add_eq_zero_left hne).symm⟩
  · have hi : imQuaternion (EuclideanSpace.single 0 1) *
        imQuaternion (EuclideanSpace.single 0 1) = -1 := by
      ext <;> simp [im_re, im_imI, im_imJ, im_imK]
    obtain ⟨q, hq⟩ : ∃ q : ℍ[ℝ], q = a + imQuaternion (EuclideanSpace.single 0 1) := ⟨_, rfl⟩
    rw [← hq] at hne
    have key : q * imQuaternion (EuclideanSpace.single 0 1) = a * q := by
      rw [hq, add_mul, mul_add, ha, hi, add_comm]
    have hn : ‖‖q‖⁻¹ • q‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
    have h1 : (‖q‖⁻¹ • q) * star (‖q‖⁻¹ • q) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hn]
      simp
    refine ⟨‖q‖⁻¹ • q, hn, ?_⟩
    rw [smul_mul_assoc, key, ← mul_smul_comm, mul_assoc, h1, mul_one]

/-- A rotation that carries the first axis to a given direction. -/
theorem exists_isRotation_eq {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    ∃ T : End3, IsRotation T ∧ T (EuclideanSpace.single 0 1) = u := by
  obtain ⟨p, hn, hp⟩ := exists_conj_imI_eq (imQuaternion_mul_self hu)
  have hl := liftsRotation_conjTurn hn
  exact ⟨_, isRotation_of_lifts hl,
    imQuaternion_injective ((hl.2 _).trans (imQuaternion_single_zero ▸ hp))⟩

/-- The endomorphism with orthonormal columns is a rotation. -/
theorem isRotation_columns {u v : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : inner ℝ u v = 0) : IsRotation (columns u v) := by
  obtain ⟨p, hp⟩ := Quaternion.exists_adPair_eq (r := (imQuaternion u, imQuaternion v))
    ⟨imQuaternion_mul_self hu, imQuaternion_mul_self hv, by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h
      ext <;> simp [im_re, im_imI, im_imJ, im_imK] <;> linarith⟩
  have hn : ‖(p : ℍ[ℝ])‖ = 1 := by simp
  have hl := liftsRotation_conjTurn hn
  suffices conjTurn (p : ℍ[ℝ]) = columns u v from this ▸ isRotation_of_lifts hl
  refine end3_ext fun k => imQuaternion_injective ((hl.2 _).trans ?_)
  have h2 : imQuaternion (EuclideanSpace.single 2 1) =
      imQuaternion (EuclideanSpace.single 0 1) * imQuaternion (EuclideanSpace.single 1 1) := by
    ext <;> simp [im_re, im_imI, im_imJ, im_imK]
  have e0 : (p : ℍ[ℝ]) * imQuaternion (EuclideanSpace.single 0 1) * star (p : ℍ[ℝ]) =
      imQuaternion u := imQuaternion_single_zero ▸ congrArg Prod.fst hp
  have e1 : (p : ℍ[ℝ]) * imQuaternion (EuclideanSpace.single 1 1) * star (p : ℍ[ℝ]) =
      imQuaternion v := imQuaternion_single_one ▸ congrArg Prod.snd hp
  fin_cases k
  · simpa [columns_apply] using e0
  · simpa [columns_apply] using e1
  · have e2 := conj_mul_conj hn (imQuaternion (EuclideanSpace.single 0 1))
      (imQuaternion (EuclideanSpace.single 1 1))
    rw [e0, e1, ← h2] at e2
    simpa [columns_apply, imQuaternion_vecPart (re_imQuaternion_mul h)] using e2.symm

/-- Rotations preserve the inner product. -/
theorem inner_rotate {T : End3} (hT : IsRotation T) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (T u) (T v) = inner ℝ u v :=
  (ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self T).2 hT.1 u v

/-- Rotations preserve the norm. -/
theorem norm_rotate {T : End3} (hT : IsRotation T) (u : EuclideanSpace ℝ (Fin 3)) :
    ‖T u‖ = ‖u‖ :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T).2 hT.1 u

/-- Rotations of the columns. -/
theorem columns_rotate {T : End3} (hT : IsRotation T) {u v : EuclideanSpace ℝ (Fin 3)}
    (h : inner ℝ u v = 0) : columns (T u) (T v) = T * columns u v := by
  obtain ⟨t, ht⟩ := exists_lifts hT
  have key : vecPart (imQuaternion (T u) * imQuaternion (T v)) =
      T (vecPart (imQuaternion u * imQuaternion v)) := by
    refine imQuaternion_injective ?_
    rw [imQuaternion_vecPart (re_imQuaternion_mul ((inner_rotate hT u v).trans h)), ht.2, ht.2,
      ht.2, imQuaternion_vecPart (re_imQuaternion_mul h)]
    simp only [mul_assoc]
    rw [← mul_assoc (star t) t, (unit_mul_star ht.1).2, one_mul]
  refine ContinuousLinearMap.ext fun x => ?_
  show _ = T (columns u v x)
  simp only [columns_apply, key, map_add, map_smul]

/-- The part of the first vector orthogonal to the second one. -/
def normalPart (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  p.1 - (inner ℝ p.2 p.1 / ‖p.2‖ ^ 2) • p.2

/-- The oriented orthonormal frame of two vectors: the first column is along the second vector, and
the second one along the normal part of the first one. -/
def pairFrame (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : End3 :=
  columns (‖p.2‖⁻¹ • p.2) (‖normalPart p‖⁻¹ • normalPart p)

variable {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}

/-- Two vectors are independent if the second one and the normal part of the first one are not
zero. -/
theorem linearIndependent_iff_normalPart :
    LinearIndependent ℝ ![p.1, p.2] ↔ p.2 ≠ 0 ∧ normalPart p ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · refine fun h => ⟨fun h0 => ?_, fun h0 => ?_⟩
    · simpa using (h 0 1 (by simp [h0])).2
    · exact one_ne_zero (h 1 (-(inner ℝ p.2 p.1 / ‖p.2‖ ^ 2)) (by
        rw [one_smul, neg_smul, ← sub_eq_add_neg]
        exact h0)).1
  · rintro ⟨h2, h1⟩ a b h0
    have ha : a = 0 := by
      by_contra ha
      refine h1 ?_
      have e : p.1 = -(a⁻¹ * b) • p.2 := by
        rw [neg_smul, mul_smul, eq_neg_iff_add_eq_zero, ← smul_right_inj ha, smul_add,
          smul_inv_smul₀ ha, smul_zero, h0]
      rw [normalPart, e, inner_smul_right, real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h2)), sub_self]
    subst ha
    exact ⟨rfl, (smul_eq_zero.1 (by simpa using h0)).resolve_right h2⟩

/-- The normal part is orthogonal. -/
theorem inner_normalPart (h : p.2 ≠ 0) : inner ℝ p.2 (normalPart p) = 0 := by
  rw [normalPart, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h)), sub_self]

/-- The frame is a rotation. -/
theorem isRotation_pairFrame (h : LinearIndependent ℝ ![p.1, p.2]) : IsRotation (pairFrame p) := by
  obtain ⟨h2, h1⟩ := linearIndependent_iff_normalPart.1 h
  refine isRotation_columns (norm_smul_inv_norm h2) (norm_smul_inv_norm h1) ?_
  rw [inner_smul_left, inner_smul_right, inner_normalPart h2, mul_zero, mul_zero]

/-- The normal part turns with the vectors. -/
theorem normalPart_rotate {T : End3} (hT : IsRotation T) :
    normalPart (T p.1, T p.2) = T (normalPart p) := by
  simp only [normalPart, inner_rotate hT, norm_rotate hT, map_sub, map_smul]

/-- **The frame turns with the vectors.** -/
theorem pairFrame_rotate {T : End3} (hT : IsRotation T) (h : LinearIndependent ℝ ![p.1, p.2]) :
    pairFrame (T p.1, T p.2) = T * pairFrame p := by
  obtain ⟨h2, h1⟩ := linearIndependent_iff_normalPart.1 h
  rw [pairFrame, pairFrame, ← columns_rotate hT, normalPart_rotate hT]
  · simp only [norm_rotate hT, map_smul]
  · rw [inner_smul_left, inner_smul_right, inner_normalPart h2, mul_zero, mul_zero]

/-- Independent pairs form an open set. -/
theorem isOpen_setOf_linearIndependent_pair : IsOpen
    {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | LinearIndependent ℝ ![p.1, p.2]} :=
  isOpen_setOfPred_linearIndependent.preimage (by fun_prop)

/-- The endomorphism depends continuously on its columns. -/
theorem continuous_columns : Continuous
    fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => columns q.1 q.2 := by
  have h (c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
      c.smulRight v := (ContinuousLinearMap.smulRightL ℝ _ _ c).continuous
  have h' : Continuous fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      vecPart (imQuaternion q.1 * imQuaternion q.2) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp [im_re, im_imI, im_imJ, im_imK] <;> fun_prop
  exact (((h _).comp continuous_fst).add ((h _).comp continuous_snd)).add ((h _).comp h')

/-- **The frame depends continuously on the vectors.** -/
theorem continuousOn_pairFrame : ContinuousOn pairFrame {p | LinearIndependent ℝ ![p.1, p.2]} := by
  intro p hp
  obtain ⟨h2, h1⟩ := linearIndependent_iff_normalPart.1 hp
  have hn : ContinuousAt normalPart p := by
    unfold normalPart
    fun_prop (disch := simpa using h2)
  exact (continuous_columns.continuousAt.comp (f := fun p => (‖p.2‖⁻¹ • p.2,
    ‖normalPart p‖⁻¹ • normalPart p)) (((continuousAt_snd.norm.inv₀ (by simpa using h2)).smul
      continuousAt_snd).prodMk ((hn.norm.inv₀ (by simpa using h1)).smul hn))).continuousWithinAt

end GaugeAnalysis.Marking
