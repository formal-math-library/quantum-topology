import Canon.Lemmas.Kirby.ProjectivePlaneCycles
import Canon.Lemmas.Topology.WellPointed

/-!
# The complex projective plane as a well-pointed space

The point `[0 : 1 : 0]` of the complex projective plane has a neighbourhood that contracts to it by
a deformation of the plane, which multiplies the first and the last coordinate by a real number.

## Main results

* `FurtherProofs.ReflectionComparison.isWellPointed_projectivePlane`.
-/

open Kirby Kirby.ProjectivePlane Set Topology
open scoped unitInterval

noncomputable section

namespace FurtherProofs.ReflectionComparison

/-- The point `[0 : 1 : 0]` of the projective plane. -/
def middlePoint : ProjectivePlane :=
  mk ⟨![0, 1, 0], fun h => one_ne_zero (congrFun h 1)⟩

/-- The share of the middle coordinate in the squared norm. -/
def middleShare (p : ProjectivePlane) : ℝ :=
  (pairing p (1, 1)).re

/-- The share is continuous. -/
theorem continuous_middleShare : Continuous middleShare :=
  Complex.continuous_re.comp ((continuous_apply (1, 1)).comp continuous_pairing)

/-- The share in homogeneous coordinates. -/
theorem middleShare_mk (v : { v : Fin 3 → ℂ // v ≠ 0 }) :
    middleShare (mk v) = Complex.normSq (v.1 1) / ∑ l, Complex.normSq (v.1 l) := by
  rw [middleShare, pairing_mk, Complex.div_ofReal_re, Complex.mul_conj, Complex.ofReal_re]

/-- The share is not negative. -/
theorem middleShare_nonneg (p : ProjectivePlane) : 0 ≤ middleShare p := by
  obtain ⟨v, rfl⟩ := surjective_mk p
  rw [middleShare_mk]
  exact div_nonneg (Complex.normSq_nonneg _) (Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _)

/-- The factor by which the deformation multiplies the outer coordinates. -/
def squeezeFactor (t : I) (p : ProjectivePlane) : ℝ :=
  1 - t * min 1 (2 * middleShare p)

/-- The factor lies between zero and one. -/
theorem squeezeFactor_mem (t : I) (p : ProjectivePlane) : squeezeFactor t p ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ min 1 (2 * middleShare p) :=
    le_min zero_le_one (mul_nonneg zero_le_two (middleShare_nonneg p))
  have h1 : min 1 (2 * middleShare p) ≤ 1 := min_le_left _ _
  exact ⟨sub_nonneg.2 (mul_le_one₀ t.2.2 h0 h1), sub_le_self _ (mul_nonneg t.2.1 h0)⟩

/-- The vector with the outer coordinates multiplied by a real number. -/
def squeezeVec (s : ℝ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(s : ℂ) * v 0, v 1, (s : ℂ) * v 2]

/-- The factor one changes nothing. -/
theorem squeezeVec_one (v : Fin 3 → ℂ) : squeezeVec 1 v = v := by
  funext i
  fin_cases i <;> simp [squeezeVec]

/-- The deformation keeps a vector different from zero. -/
theorem squeezeVec_ne_zero (t : I) (v : { v : Fin 3 → ℂ // v ≠ 0 }) :
    squeezeVec (squeezeFactor t (mk v)) v.1 ≠ 0 := by
  intro h
  have h1 : v.1 1 = 0 := congrFun h 1
  have hs : squeezeFactor t (mk v) = 1 := by simp [squeezeFactor, middleShare_mk, h1]
  rw [hs, squeezeVec_one] at h
  exact v.2 h

/-- The deformation of the projective plane to its middle point. -/
def squeeze (z : I × ProjectivePlane) : ProjectivePlane :=
  mk ⟨squeezeVec (squeezeFactor z.1 (mk (surjective_mk z.2).choose)) (surjective_mk z.2).choose.1,
    squeezeVec_ne_zero z.1 _⟩

/-- The deformation in homogeneous coordinates. -/
theorem squeeze_mk (t : I) (v : { v : Fin 3 → ℂ // v ≠ 0 }) :
    squeeze (t, mk v) = mk ⟨squeezeVec (squeezeFactor t (mk v)) v.1, squeezeVec_ne_zero t v⟩ := by
  have h := (surjective_mk (mk v)).choose_spec
  obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 h
  refine mk_eq_mk_iff.2 ⟨a, funext fun i => ?_⟩
  change a • squeezeVec (squeezeFactor t (mk v)) v.1 i =
    squeezeVec (squeezeFactor t (mk (surjective_mk (mk v)).choose))
      (surjective_mk (mk v)).choose.1 i
  rw [h, ← ha]
  fin_cases i <;> simp [squeezeVec] <;> ring

/-- The deformation is continuous. -/
theorem continuous_squeeze : Continuous squeeze := by
  have hq : IsQuotientMap mk := ⟨⟨rfl⟩, surjective_mk⟩
  refine hq.continuous_lift_prod_right ?_
  simp only [squeeze_mk]
  refine continuous_mk.comp (Continuous.subtype_mk ?_ _)
  have hs : Continuous fun z : I × { v : Fin 3 → ℂ // v ≠ 0 } =>
      ((squeezeFactor z.1 (mk z.2) : ℝ) : ℂ) := by
    have := continuous_middleShare.comp (continuous_mk.comp (continuous_snd (X := I)))
    refine Complex.continuous_ofReal.comp ?_
    unfold squeezeFactor
    exact continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.min (continuous_const.mul this)))
  have hv : ∀ i, Continuous fun z : I × { v : Fin 3 → ℂ // v ≠ 0 } => z.2.1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hs.mul (hv 0)
  · exact hv 1
  · exact hs.mul (hv 2)

/-- The share at the middle point is one. -/
theorem middleShare_middlePoint : middleShare middlePoint = 1 := by
  simp [middlePoint, middleShare_mk, Fin.sum_univ_three]

/-- The deformation does not decrease the share of the middle coordinate. -/
theorem middleShare_le_middleShare_squeeze (t : I) (p : ProjectivePlane) :
    middleShare p ≤ middleShare (squeeze (t, p)) := by
  obtain ⟨v, rfl⟩ := surjective_mk p
  obtain ⟨h0, h1⟩ := squeezeFactor_mem t (mk v)
  rw [squeeze_mk, middleShare_mk, middleShare_mk, Fin.sum_univ_three, Fin.sum_univ_three]
  change Complex.normSq (v.1 1) / _ ≤ Complex.normSq (v.1 1) /
    (Complex.normSq ((squeezeFactor t (mk v) : ℂ) * v.1 0) + Complex.normSq (v.1 1) +
      Complex.normSq ((squeezeFactor t (mk v) : ℂ) * v.1 2))
  generalize squeezeFactor t (mk v) = s at h0 h1
  have e : ∀ z : ℂ, Complex.normSq ((s : ℂ) * z) ≤ Complex.normSq z := fun z => by
    rw [Complex.normSq_mul, Complex.normSq_ofReal]
    exact mul_le_of_le_one_left (Complex.normSq_nonneg z) (mul_le_one₀ h1 h0 h1)
  rcases (Complex.normSq_nonneg (v.1 1)).eq_or_lt with h | h
  · rw [← h, zero_div, zero_div]
  · exact div_le_div_of_nonneg_left h.le
      (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) h)
        (Complex.normSq_nonneg _)) (add_le_add (add_le_add (e _) le_rfl) (e _))

/-- The projective plane with the base point `[0 : 1 : 0]` is well-pointed. -/
theorem isWellPointed_projectivePlane :
    (PointedTopCat.of ProjectivePlane middlePoint).IsWellPointed := by
  refine ⟨isClosed_singleton (X := ProjectivePlane), {p | 1 / 2 < middleShare p},
    ⟨squeeze, continuous_squeeze⟩, isOpen_lt continuous_const continuous_middleShare, ?_,
    fun p => ?_, fun t => ?_, fun t p hp => ?_, fun p hp => ?_⟩
  · change 1 / 2 < middleShare middlePoint
    rw [middleShare_middlePoint]
    norm_num
  · change squeeze (0, p) = p
    obtain ⟨v, rfl⟩ := surjective_mk p
    rw [squeeze_mk]
    have h : squeezeFactor 0 (mk v) = 1 := by simp [squeezeFactor]
    simp only [h, squeezeVec_one]
  · change squeeze (t, middlePoint) = middlePoint
    rw [middlePoint, squeeze_mk]
    refine congrArg mk (Subtype.ext (funext fun i => ?_))
    fin_cases i <;> simp [squeezeVec]
  · exact lt_of_lt_of_le hp (middleShare_le_middleShare_squeeze t p)
  · change squeeze (1, p) = middlePoint
    change 1 / 2 < middleShare p at hp
    obtain ⟨v, rfl⟩ := surjective_mk p
    rw [squeeze_mk]
    have h : squeezeFactor 1 (mk v) = 0 := by
      rw [squeezeFactor, min_eq_left (by linarith)]
      simp
    refine mk_eq_mk_iff.2 ⟨v.1 1, funext fun i => ?_⟩
    simp only [h]
    fin_cases i <;> simp [squeezeVec]

end FurtherProofs.ReflectionComparison
