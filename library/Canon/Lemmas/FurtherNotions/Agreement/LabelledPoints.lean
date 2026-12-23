/-
The points at infinity to which the labels of a 3-cycle send a point.
-/
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.FurtherNotions.Agreement.StrongFlattening
import Mathlib.Algebra.Polynomial.Roots

/-!
# The points at infinity of labelled 3-cycles

The labels of a 3-cycle are classes of matrices and act on the sphere at infinity as these do.  The
labels of a tetrahedron can be multiplied by a common factor on the left without a change of its
cross-ratio, and all but finitely many points are sent to four different ones by the labels of each
tetrahedron.

## Main results

* `FurtherNotions.LabelledCycle.exists_matrix`
* `FurtherNotions.LabelledCycle.isStrongFlattening_translate_iff`
* `FurtherNotions.LabelledCycle.finite_setOf_not_injective`
-/

noncomputable section

open FlattenedBloch Hyperbolic
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace FurtherNotions.LabelledCycle

/-- The class of a matrix acts on the sphere at infinity as the matrix does. -/
theorem symm_mk_smul (A : SL(2, ℂ)) (z : ℙ ℂ (Fin 2 → ℂ)) :
    (OnePoint.equivProjectivization ℂ).symm ((A : PSL(2, ℂ)) • z) =
      moebiusAtInfinity A ((OnePoint.equivProjectivization ℂ).symm z) := by
  rw [Equiv.symm_apply_eq, moebiusAtInfinity, OnePoint.equivProjectivization_smul,
    Equiv.apply_symm_apply]
  induction z using Projectivization.ind with
  | h v hv => rfl

/-- Matrices of the same class are equal up to sign. -/
theorem eq_or_eq_neg_of_mk_eq {A B : SL(2, ℂ)} (h : (A : PSL(2, ℂ)) = B) : B = A ∨ B = -A := by
  obtain ⟨r, hr, hAB⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.eq.1 h)
  rw [Fintype.card_fin, sq_eq_one_iff] at hr
  have h' : ∀ C : SL(2, ℂ), C.1 = Matrix.scalar (Fin 2) r → B = A * C := fun C hC => by
    rw [Subtype.ext (hC.trans hAB), mul_inv_cancel_left]
  rcases hr with rfl | rfl
  · exact Or.inl ((h' 1 (map_one _).symm).trans (mul_one A))
  · exact Or.inr ((h' (-1) (by simp [map_neg])).trans (by simp))

/-- **Matrices.** The labels are classes of matrices, which on the two sides of a triangle differ by
a factor on the left and signs. -/
theorem exists_matrix (K : LabelledCycle) : ∃ g : Fin K.numTet → Fin 4 → SL(2, ℂ),
    (∀ t i, (g t i : PSL(2, ℂ)) = K.label t i) ∧
    (∀ f : Fin K.numTet × Fin 4, ∃ A : SL(2, ℂ), ∀ k : Fin 3,
      A * g f.1 (f.2.succAbove k) = g (K.partner f).1 ((K.partner f).2.succAbove k) ∨
        A * g f.1 (f.2.succAbove k) = -g (K.partner f).1 ((K.partner f).2.succAbove k)) ∧
    ∀ z t i, K.idealVertex z t i =
      moebiusAtInfinity (g t i) ((OnePoint.equivProjectivization ℂ).symm z) := by
  choose g hg using fun t i => QuotientGroup.mk_surjective (K.label t i)
  refine ⟨g, hg, fun f => ?_, fun z t i => ?_⟩
  · obtain ⟨h, hh⟩ := K.exists_mul_label f
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective h
    refine ⟨A, fun k => eq_or_eq_neg_of_mk_eq ?_⟩
    rw [hg, ← hh k, ← hg]
    rfl
  · rw [← symm_mk_smul, hg]
    rfl

/-- The labelled cycle with the labels of each tetrahedron multiplied by a factor on the left. -/
def translate (K : LabelledCycle) (g : Fin K.numTet → PSL(2, ℂ)) : LabelledCycle where
  toOrderedGluing := K.toOrderedGluing
  sign := K.sign
  isOrientation := K.isOrientation
  label t i := g t * K.label t i
  label_injective t := (mul_right_injective (g t)).comp (K.label_injective t)
  exists_mul_label f :=
    (K.exists_mul_label f).elim fun h hh => ⟨g (K.partner f).1 * h * (g f.1)⁻¹, fun k => by
      rw [← hh k]
      group⟩

/-- **Representatives of the labels.** The strong flattenings do not change when the labels of each
tetrahedron are multiplied by a factor on the left. -/
theorem isStrongFlattening_translate_iff (K : LabelledCycle) (g : Fin K.numTet → PSL(2, ℂ))
    (z : ℙ ℂ (Fin 2 → ℂ)) (F : Fin K.numTet → Flattening) :
    (K.translate g).IsStrongFlattening z F ↔ K.IsStrongFlattening z F := by
  choose A hA using fun t => QuotientGroup.mk_surjective (g t)
  have hv : ∀ t : Fin K.numTet,
      (K.translate g).idealVertex z t = moebiusAtInfinity (A t) ∘ K.idealVertex z t := fun t =>
    funext fun i => by
      refine (congrArg (OnePoint.equivProjectivization ℂ).symm
        (mul_smul (g t) (K.label t i) z)).trans ?_
      rw [← hA t]
      exact symm_mk_smul _ _
  have hc : ∀ t : Fin K.numTet, PreBloch.crossRatio ((K.translate g).idealVertex z t 0)
      ((K.translate g).idealVertex z t 1) ((K.translate g).idealVertex z t 2)
      ((K.translate g).idealVertex z t 3) = PreBloch.crossRatio (K.idealVertex z t 0)
        (K.idealVertex z t 1) (K.idealVertex z t 2) (K.idealVertex z t 3) := fun t => by
    rw [hv t]
    exact crossRatio_moebiusAtInfinity _ _ _ _ _
  have hz : ∀ t : Fin K.numTet, (∃ h : Function.Injective ((K.translate g).idealVertex z t),
      (F t).z = PreBloch.shape ((K.translate g).idealVertex z t) h) ↔
        ∃ h : Function.Injective (K.idealVertex z t),
          (F t).z = PreBloch.shape (K.idealVertex z t) h := fun t =>
    ⟨fun ⟨h, e⟩ => ⟨((hv t) ▸ h).of_comp, e.trans (Subtype.ext (hc t))⟩,
      fun ⟨h, e⟩ => ⟨(hv t) ▸ (MulAction.injective _).comp h, e.trans (Subtype.ext (hc t).symm)⟩⟩
  exact ⟨
    fun h => ⟨fun t => (hz t).1 (h.shape_eq t), h.parity_eq_zero, h.edge_eq_zero, h.star_eq_zero⟩,
    fun h => ⟨fun t => (hz t).2 (h.shape_eq t), h.parity_eq_zero, h.edge_eq_zero, h.star_eq_zero⟩⟩

/-- An element of `PSL(2, ℂ)` other than one has finitely many fixed points at infinity. -/
theorem finite_setOf_smul_eq {g : PSL(2, ℂ)} (hg : g ≠ 1) :
    {z : ℙ ℂ (Fin 2 → ℂ) | g • z = z}.Finite := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  let p : Polynomial ℂ := .C (A.1 1 0) * .X ^ 2 + .C (A.1 1 1 - A.1 0 0) * .X + .C (-A.1 0 1)
  have hp : p ≠ 0 := fun hp => hg <| by
    have h₂ := congrArg (Polynomial.coeff · 2) hp
    have h₁ := congrArg (Polynomial.coeff · 1) hp
    have h₀ := congrArg (Polynomial.coeff · 0) hp
    simp [p, Polynomial.coeff_X, Polynomial.coeff_C] at h₀ h₁ h₂
    have hdet := A.2
    rw [Matrix.det_fin_two, h₀, zero_mul, sub_zero, sub_eq_zero.1 h₁] at hdet
    refine (QuotientGroup.eq_one_iff A).2 (Matrix.SpecialLinearGroup.mem_center_iff.2
      ⟨A.1 0 0, by rw [Fintype.card_fin, sq, hdet], ?_⟩)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h₀, h₂, sub_eq_zero.1 h₁]
  refine (((Set.finite_singleton OnePoint.infty).union
    ((Polynomial.finite_setOfPred_isRoot hp).image (↑))).image
      (OnePoint.equivProjectivization ℂ)).subset fun z hz => ?_
  refine ⟨(OnePoint.equivProjectivization ℂ).symm z, ?_, Equiv.apply_symm_apply _ _⟩
  have h := (symm_mk_smul A z).symm.trans (congrArg _ hz)
  generalize (OnePoint.equivProjectivization ℂ).symm z = w at h
  induction w using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe x =>
    refine Or.inr ⟨x, ?_, rfl⟩
    rw [moebiusAtInfinity, OnePoint.smul_some_eq_ite] at h
    split_ifs at h with h'
    · exact absurd h (OnePoint.infty_ne_coe x)
    · rw [OnePoint.coe_eq_coe, div_eq_iff h'] at h
      have h : A.1 0 0 * x + A.1 0 1 = x * (A.1 1 0 * x + A.1 1 1) := h
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_add,
        Polynomial.eval_C_mul, Polynomial.eval_C_mul, Polynomial.eval_X_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      linear_combination -h

/-- **All but finitely many points** are sent to four different ones by the labels of each
tetrahedron. -/
theorem finite_setOf_not_injective (K : LabelledCycle) :
    {z | ∃ t, ¬ Function.Injective (K.idealVertex z t)}.Finite := by
  refine (Set.finite_iUnion fun x : Fin K.numTet × Fin 4 × Fin 4 => ?_ :
    (⋃ x : Fin K.numTet × Fin 4 × Fin 4, {z : ℙ ℂ (Fin 2 → ℂ) | x.2.1 ≠ x.2.2 ∧
      K.label x.1 x.2.1 • z = K.label x.1 x.2.2 • z}).Finite).subset fun z => ?_
  · by_cases h : x.2.1 = x.2.2
    · simp [h]
    · refine (finite_setOf_smul_eq (g := (K.label x.1 x.2.2)⁻¹ * K.label x.1 x.2.1) fun e =>
        h (K.label_injective _ (inv_mul_eq_one.1 e).symm)).subset fun z hz => ?_
      rw [Set.mem_ofPred_eq, mul_smul, hz.2, inv_smul_smul]
  · rintro ⟨t, ht⟩
    simp only [Function.Injective, not_forall] at ht
    obtain ⟨i, j, h, hij⟩ := ht
    exact Set.mem_iUnion.2 ⟨(t, i, j), hij, (OnePoint.equivProjectivization ℂ).symm.injective h⟩

end FurtherNotions.LabelledCycle

end
