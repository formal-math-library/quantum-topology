/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CartanField
import Canon.Lemmas.KTheory.FHT.Twisting.Glue
import Canon.Lemmas.KTheory.FHT.Twisting.InvariantForm
import Canon.Lemmas.KTheory.FHT.Twisting.NormalizerValue

/-!
# The splittings over the alcove of the twisting of a datum

Over a point of the alcove the lifts of the torus split the twisting, continuously in the point.
A normaliser in the component of the point moves this splitting to its shift by the pairing of
the form with the displacement of the point.

## Main definitions

* `LieStrata.TwistingDatum.alcoveSplitting`: the splittings.

## Main results

* `LieStrata.TwistingDatum.isContinuousFamily_alcoveSplitting`: their continuity.
* `LieStrata.TwistingDatum.exists_map_alcoveSplitting`: the action of the normalisers.
-/

open Module LieAlgebra KTheory KTheory.CompactOperatorBundle Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

/-- Conjugation by the value at a conjugate of a torus point is that by the representing matrix
of the conjugate. -/
theorem StarRep.value_conj {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L]
    [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
    {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} {n : Type*} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L}
    (hF : IsCompactFrame G φ b τ) {F : LinearMap.BilinForm ℝ (ι → ℝ)} {w : ι → ℝ}
    (R : StarRep b φ τ F w) {k : Matrix n n ℂ}
    (hk : k ∈ centralizerComponent φ τ (torusPoint b φ w)) (z : ι → ℝ)
    (M : Matrix (Fin R.dim) (Fin R.dim) ℂ) :
    R.value k z * M * star (R.value k z) =
      R.rep (k * torusPoint b φ z * k.adjugate) * M *
        star (R.rep (k * torusPoint b φ z * k.adjugate)) := by
  have hkad := hF.adjugate_mem_centralizerComponent hk
  have ht := hF.torusPoint_mem_centralizerComponent w z
  have hg := mul_mem (mul_mem hk ht) hkad
  obtain ⟨z₁, h₁⟩ := R.rep_mul _ (mul_mem hk ht) _ hkad
  obtain ⟨z₂, h₂⟩ := R.rep_mul k hk _ ht
  obtain ⟨z₃, h₃⟩ := R.rep_torus z
  obtain ⟨z₄, h₄⟩ := R.rep_mul k hk _ hkad
  rw [hF.mul_adjugate (hF.centralizerComponent_le _ hk)] at h₄
  obtain ⟨z₅, h₅⟩ := R.rep_mul 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h₅
  have hk1 := R.rep_mem k hk
  -- the matrix of the adjugate is a multiple of the adjoint
  obtain ⟨e, he⟩ : ∃ e : ℂ, R.rep k.adjugate = e • star (R.rep k) := by
    have h1 : (z₄ * z₅) • (R.rep k * R.rep k.adjugate) = 1 := by
      have h6 := congrArg (· * star (R.rep 1)) h₅
      simp only [Matrix.mem_unitaryGroup_iff.1 (R.rep_mem 1 (one_mem _)), smul_mul_assoc,
        mul_assoc, mul_one] at h6
      rw [h6, h₄, smul_smul, mul_comm]
    have h2 := congrArg (fun X => star (R.rep k) * X) h1
    simp only [mul_smul_comm, ← mul_assoc, Matrix.mem_unitaryGroup_iff'.1 hk1, one_mul,
      mul_one] at h2
    have hne : z₄ * z₅ ≠ 0 := fun h => by
      rw [h, zero_smul] at h1
      have : Nonempty (Fin R.dim) := ⟨⟨0, R.dim_pos⟩⟩
      exact zero_ne_one h1
    exact ⟨(z₄ * z₅)⁻¹, by rw [← h2, smul_smul, inv_mul_cancel₀ hne, one_smul]⟩
  have hrep : R.rep (k * torusPoint b φ z * k.adjugate) = (z₁ * z₂ * z₃ * e) • R.value k z := by
    rw [h₁, h₂, h₃, he, StarRep.value]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    ring
  exact (conj_eq_conj_of_eq_smul (R.rep_mem _ hg) (R.value_mem hk z) hrep M).symm

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L}
  {F : LinearMap.BilinForm ℝ (ι → ℝ)} {hF : IsCompactFrame (matrixSubmonoid G) φ b τ}

namespace TwistingDatum

variable (D : TwistingDatum hF F)
  (hFr : ∀ α ∈ rootForms b, ∃ q : ℤ, ∀ x, F x (corootOf b τ α) = q * α x)

/-- The lifts of the torus on the fields over a point. -/
def torusUnitary (a : hF.alcoveSystem.alcove) (y : ι → ℝ) :
    unitary (StepSpace D.Index →L[ℂ] StepSpace D.Index) :=
  ⟨stepOperator (D.cutPoint a) fun j => D.amplify j ((D.rep j).lift y),
    stepOperator_mem_unitary (D.monotone_cutPoint a) (D.cutPoint_zero a).le
      (D.cutPoint_size a.2).ge fun j => D.amplify_mem ((D.rep j).lift_mem y)⟩

omit [CompactSpace G] in
/-- The lifts are strongly continuous in the point and the parameter. -/
theorem continuous_torusUnitary_apply (v : StepSpace D.Index) :
    Continuous fun q : hF.alcoveSystem.alcove × (ι → ℝ) =>
      (D.torusUnitary q.1 q.2 : StepSpace D.Index →L[ℂ] StepSpace D.Index) v :=
  continuous_stepOperator_apply (c := fun q : hF.alcoveSystem.alcove × (ι → ℝ) => D.cutPoint q.1)
    (V := fun q j => D.amplify j ((D.rep j).lift q.2))
    (fun k => (D.continuous_cutPoint k).comp (continuous_subtype_val.comp continuous_fst))
    (fun j => (D.continuous_amplify j).comp ((D.rep j).lift_continuous.comp continuous_snd)) v

omit [CompactSpace G] in
include hFr in
/-- A torus point acts on the frames by its lift. -/
theorem move_torusPoint (a : hF.alcoveSystem.alcove) (y : ι → ℝ)
    (ψ : Frame (StepSpace D.Index)) :
    D.move a a (torusPoint b φ y) ψ = ψ.conj (D.torusUnitary a y) := by
  classical
  have h := D.move_conj_eq hFr (D.adapted_self a.2) (one_mem _) y
    (u := D.torusUnitary a y) ?_ ψ
  · rwa [Matrix.adjugate_one, one_mul, mul_one] at h
  · refine stepOperator_congr fun j hj => ?_
    rw [if_pos, StarRep.value_one]
    refine D.adapted_self a.2 j fun h0 => hj ?_
    rw [D.cutPoint_succ, h0, add_zero]

omit [CompactSpace G] in
/-- The lift is a step operator. -/
theorem coe_torusUnitary (a : hF.alcoveSystem.alcove) (y : ι → ℝ) :
    (D.torusUnitary a y : StepSpace D.Index →L[ℂ] StepSpace D.Index) =
      stepOperator (D.cutPoint a) fun j => D.amplify j ((D.rep j).lift y) :=
  rfl

omit [CompactSpace G] in
/-- The lifts form a representation. -/
theorem torusUnitary_add (a : hF.alcoveSystem.alcove) (y y' : ι → ℝ) :
    D.torusUnitary a (y + y') = D.torusUnitary a y * D.torusUnitary a y' := by
  refine Subtype.ext ?_
  rw [Submonoid.coe_mul, coe_torusUnitary, coe_torusUnitary, coe_torusUnitary,
    stepOperator_mul (D.monotone_cutPoint a)]
  simp only [(D.rep _).lift_add, D.amplify_mul]

omit [CompactSpace G] in
/-- The lifts are periodic. -/
theorem torusUnitary_intCast (a : hF.alcoveSystem.alcove) (m : ι → ℤ) :
    D.torusUnitary a (fun i => (m i : ℝ)) = 1 := by
  refine Subtype.ext ?_
  rw [OneMemClass.coe_one, coe_torusUnitary]
  simp only [(D.rep _).lift_int _ fun i => ⟨m i, rfl⟩, D.amplify_one]
  exact stepOperator_one (D.cutPoint_zero a).le (D.cutPoint_size a.2).ge

omit [CompactSpace G] in
/-- The lifts over one point are strongly continuous. -/
theorem continuous_torusUnitary_right (a : hF.alcoveSystem.alcove) (v : StepSpace D.Index) :
    Continuous fun y => (D.torusUnitary a y : StepSpace D.Index →L[ℂ] StepSpace D.Index) v := by
  have h := (D.continuous_torusUnitary_apply v).comp
    ((continuous_const (y := a)).prodMk (continuous_id (X := ι → ℝ)))
  exact h

/-- The torus moves the standard frame by its lifts. -/
theorem smul_framesMk_one (a : hF.alcoveSystem.alcove) (y : ι → ℝ) :
    hF.torusElement y • D.framesMk hFr 1 a Frame.one =
      (D.twisting hFr).act (D.framesMk hFr 1 a Frame.one) (D.torusUnitary a y) := by
  have hm : toMatrix G (hF.torusElement y) ∈
      centralizerComponent φ τ (torusPoint b φ (a : ι → ℝ)) := by
    rw [hF.toMatrix_torusElement]
    exact hF.torusPoint_mem_centralizerComponent _ y
  rw [D.smul_framesMk, mul_one, D.act_twisting]
  conv_lhs => rw [← one_mul (hF.torusElement y)]
  rw [D.framesMk_mul hFr 1 a hm, hF.toMatrix_torusElement, D.move_torusPoint hFr, Frame.one_conj]

/-- **The splittings over the alcove.** -/
def alcoveSplitting (a : hF.alcoveSystem.alcove) :
    (D.twisting hFr).TorusSplitting hF.torusElement where
  frame := D.framesMk hFr 1 a Frame.one
  rep := D.torusUnitary a
  continuous_rep := D.continuous_torusUnitary_right a
  rep_add := D.torusUnitary_add a
  rep_int := D.torusUnitary_intCast a
  smul_frame := D.smul_framesMk_one hFr a

/-- The splitting over a point lies over its torus point. -/
theorem point_alcoveSplitting (a : hF.alcoveSystem.alcove) :
    (D.alcoveSplitting hFr a).point = Conjugation.mk (hF.torusElement a) :=
  one_smul G _

/-- **The splittings depend continuously on the point.** -/
theorem isContinuousFamily_alcoveSplitting :
    IsContinuousFamily fun a : hF.alcoveSystem.alcove => D.alcoveSplitting hFr a where
  continuous_frame := (D.isQuotientMap_framesMk hFr).continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  continuous_rep v := D.continuous_torusUnitary_apply v

/-- **A normaliser in the component shifts the splitting by the displacement.** -/
theorem exists_map_alcoveSplitting (hsymm : ∀ x y, F x y = F y x)
    (a : hF.alcoveSystem.alcove) {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (hA : A ∈ hF.alcoveSystem.stabilizerGroup (a : ι → ℝ)) :
    ∃ (g : G) (hg : ∀ y, hF.torusElement (A y) = g * hF.torusElement y * g⁻¹)
      (hA' : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)),
      (∀ x, toMatrix G g * torusDir b φ x * (toMatrix G g).adjugate = torusDir b φ (A x)) ∧
      ∀ μ : ι → ℤ, (∀ y, weightForm μ y = F ((a : ι → ℝ) - A a) y) →
        (TorusSplitting.map g A hg hA' (D.alcoveSplitting hFr a)).toClass =
          ((D.alcoveSplitting hFr a).shift μ).toClass := by
  obtain ⟨h, hh, hconj, hval⟩ := hF.exists_normalizer_value_eq hFr hA
  obtain ⟨g, rfl⟩ := exists_toMatrix_eq (hF.centralizerComponent_le _ hh)
  have hAW : A ∈ hF.torusNormalizer := hF.alcoveSystem.stabilizerGroup_le _ hA
  refine ⟨g, hF.torusElement_apply_eq hconj, hF.exists_symm_intCast hAW, hconj, fun μ hμ => ?_⟩
  let V := D.operator a a (toMatrix G g)
  refine (TorusSplitting.toClass_eq_iff.2 ⟨V, TorusSplitting.ext' ?_ (funext fun y => ?_)⟩).symm
  · rw [TorusSplitting.map_frame, TorusSplitting.move_frame, TorusSplitting.shift_frame]
    show g • D.framesMk hFr 1 a Frame.one = (D.twisting hFr).act (D.framesMk hFr 1 a Frame.one) V
    rw [D.smul_framesMk, mul_one, D.act_twisting]
    conv_lhs => rw [← one_mul g]
    rw [D.framesMk_mul hFr 1 a hh]
    rw [D.move_eq_conj]
    exact congrArg (D.framesMk hFr 1 a) (Frame.one_conj V)
  -- the representation
  set x : ι → ℝ := A.symm y
  have key : (V : StepSpace D.Index →L[ℂ] StepSpace D.Index) *
      (D.torusUnitary a x : StepSpace D.Index →L[ℂ] StepSpace D.Index) *
      star (V : StepSpace D.Index →L[ℂ] StepSpace D.Index) =
      Complex.exp (2 * Real.pi * Complex.I * F a (x - A x)) •
        (D.torusUnitary a y : StepSpace D.Index →L[ℂ] StepSpace D.Index) := by
    simp only [V, coe_operator, torusUnitary, star_stepOperator,
      stepOperator_mul (D.monotone_cutPoint a)]
    refine stepOperator_eq_smul fun j hj => ?_
    have hw : D.point j ∈ hF.closedFace (a : ι → ℝ) := D.adapted_self a.2 j hj
    have hk := (hF.exists_decomposition hh).choose_spec
    rw [family, dif_pos ⟨hw, hh⟩, D.star_amplify, ← D.amplify_mul, ← D.amplify_mul,
      ← D.amplify_smul, StarRep.value_conj hF (D.rep j)
        (hF.centralizerComponent_le_of_mem_closedFace hw hk.1), hk.2]
    have hv := hval hw (D.rep j) x
    rw [StarRep.value, A.apply_symm_apply] at hv
    rw [A.apply_symm_apply, hv]
  have hinv := hF.form_apply_apply hsymm hFr
    (A := A) (hF.alcoveSystem.stabilizerGroup_le _ hA) a x
  rw [A.apply_symm_apply] at hinv
  have hexp : (weightExp (-μ) y : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * F a (x - A x)) := by
    have hw : weightForm (-μ) y = F a x - F a y := by
      have h1 := hμ y
      rw [map_sub, LinearMap.sub_apply, hinv] at h1
      simp only [weightForm_apply, Pi.neg_apply, Int.cast_neg, mul_neg,
        Finset.sum_neg_distrib] at h1 ⊢
      linarith
    rw [weightExp, Circle.coe_exp, hw, A.apply_symm_apply, map_sub]
    congr 1
    push_cast
    ring
  refine Subtype.ext ?_
  rw [TorusSplitting.map_rep, TorusSplitting.move_rep, TorusSplitting.shift_rep]
  simp only [Submonoid.coe_mul, coe_weightUnitary, smul_mul_assoc, one_mul, mul_smul_comm]
  show (D.torusUnitary a x : StepSpace D.Index →L[ℂ] StepSpace D.Index) =
    (weightExp (-μ) y : ℂ) • (star (V : StepSpace D.Index →L[ℂ] StepSpace D.Index) *
      (D.torusUnitary a y : StepSpace D.Index →L[ℂ] StepSpace D.Index) * V)
  have h3 := congrArg
    (fun T => star (V : StepSpace D.Index →L[ℂ] StepSpace D.Index) * T * V) key
  simp only [mul_smul_comm, smul_mul_assoc] at h3
  rw [hexp, ← h3]
  simp only [mul_assoc]
  rw [Unitary.star_mul_self_of_mem V.2, mul_one, ← mul_assoc,
    Unitary.star_mul_self_of_mem V.2, one_mul]

end TwistingDatum

end LieStrata
