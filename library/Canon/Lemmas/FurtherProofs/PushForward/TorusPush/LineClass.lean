/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Cone
import Canon.Lemmas.KTheory.UnitaryLimit
import Canon.Lemmas.FurtherProofs.PushForward.TorusLine.Basic
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.UnitalClass

/-!
# The class of a line in a Hilbert space

A continuous family of lines in a Hilbert space over a compact space is a projection in the algebra
of fields of compact operators.  Its class is that of an idempotent matrix of functions times a
fixed line.

## Main definitions

* `KTheory.commutingFields`: the fields of compact operators that commute with given operators.
* `KTheory.lineField`: the functions times the projection on a line.

## Main results

* `KTheory.exists_ofIdem_eq_line`: the class of a family of lines.
-/

noncomputable section

open Topology InnerProductSpace Matrix
open scoped ComplexConjugate ZeroAtInfty InnerProductSpace

namespace KTheory

variable {K X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

variable (X) in
/-- The fields of compact operators that commute with given unitary operators. -/
def commutingFields (π : K → unitary (H →L[ℂ] H)) : NonUnitalSubalgebra ℂ C₀(X, H →L[ℂ] H) where
  carrier := {d | ∀ x, IsCompactOperator (d x) ∧ ∀ k, (π k : H →L[ℂ] H) * d x = d x * π k}
  add_mem' ha hb x := ⟨(ha x).1.add (hb x).1, fun k =>
    (mul_add _ _ _).trans ((congrArg₂ (· + ·) ((ha x).2 k) ((hb x).2 k)).trans
      (add_mul _ _ _).symm)⟩
  zero_mem' x := ⟨isCompactOperator_zero, fun k => (mul_zero _).trans (zero_mul _).symm⟩
  mul_mem' {a b} ha hb x := ⟨(ha x).1.comp_clm (b x), fun k => by
    change (π k : H →L[ℂ] H) * (a x * b x) = a x * b x * π k
    rw [← mul_assoc, (ha x).2, mul_assoc, (hb x).2, mul_assoc]⟩
  smul_mem' c a ha x := ⟨(ha x).1.smul c, fun k => by
    change (π k : H →L[ℂ] H) * (c • a x) = (c • a x) * π k
    rw [mul_smul_comm, (ha x).2, smul_mul_assoc]⟩

/-- Operators of rank one between eigenvectors. -/
theorem mul_rankOne_eq {u : unitary (H →L[ℂ] H)} {c : ℂ} {v w : H} (hw : w ≠ 0)
    (hv : (u : H →L[ℂ] H) v = c • v) (hw' : (u : H →L[ℂ] H) w = c • w) :
    (u : H →L[ℂ] H) * rankOne ℂ v w = rankOne ℂ v w * u := by
  ext z
  have hc : c * conj c = 1 := by
    have h := Unitary.inner_map_map u w w
    rw [hw', inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (conj c)] at h
    exact mul_right_cancel₀ (inner_self_ne_zero.2 hw) (h.trans (one_mul _).symm)
  have h : ⟪w, (u : H →L[ℂ] H) z⟫_ℂ = c * ⟪w, z⟫_ℂ := by
    rw [← Unitary.inner_map_map u w z, hw', inner_smul_left, ← mul_assoc, hc, one_mul]
  simp [mul_apply_eq_comp, hv, h, smul_smul, mul_comm]

variable {π : K → unitary (H →L[ℂ] H)}

variable (X π) in
/-- The algebra of the fields of compact operators that commute with given unitary operators. -/
def CommutingFields : Type _ := NormedSubalgebra (commutingFields X π)

namespace CommutingFields

instance : NonUnitalNormedRing (CommutingFields X π) :=
  inferInstanceAs (NonUnitalNormedRing (NormedSubalgebra (commutingFields X π)))

instance : NormedSpace ℂ (CommutingFields X π) :=
  inferInstanceAs (NormedSpace ℂ (NormedSubalgebra (commutingFields X π)))

instance : IsScalarTower ℂ (CommutingFields X π) (CommutingFields X π) :=
  inferInstanceAs (IsScalarTower ℂ (NormedSubalgebra (commutingFields X π))
    (NormedSubalgebra (commutingFields X π)))

instance : SMulCommClass ℂ (CommutingFields X π) (CommutingFields X π) :=
  inferInstanceAs (SMulCommClass ℂ (NormedSubalgebra (commutingFields X π))
    (NormedSubalgebra (commutingFields X π)))

/-- A field as a function that vanishes at infinity. -/
def incl : CommutingFields X π →ₙₐ[ℂ] C₀(X, H →L[ℂ] H) :=
  NormedSubalgebra.incl _

/-- The inclusion of the fields is continuous. -/
theorem continuous_incl : Continuous (incl (X := X) (π := π)) :=
  NormedSubalgebra.continuous_incl

/-- The value of a field at a point. -/
def eval (x : X) : CommutingFields X π →ₙₐ[ℂ] H →L[ℂ] H where
  toFun d := incl d x
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Fields with the same values are equal. -/
theorem ext {d d' : CommutingFields X π} (h : ∀ x, eval x d = eval x d') : d = d' :=
  NormedSubalgebra.ext (ZeroAtInftyContinuousMap.ext h)

/-- The values of a field are continuous. -/
theorem continuous_eval (d : CommutingFields X π) : Continuous fun x => eval x d :=
  map_continuous (incl d)

/-- The values of a field are compact operators. -/
theorem isCompactOperator_eval (d : CommutingFields X π) (x : X) : IsCompactOperator (eval x d) :=
  (d.2 x).1

/-- The values of a field commute with the given operators. -/
theorem mul_eval (d : CommutingFields X π) (x : X) (k : K) :
    (π k : H →L[ℂ] H) * eval x d = eval x d * π k :=
  (d.2 x).2 k

end CommutingFields

variable [CompactSpace X]

/-- A continuous family of compact operators that commute with given ones. -/
def CommutingFields.mk {f : X → H →L[ℂ] H} (hf : Continuous f)
    (h : ∀ x, IsCompactOperator (f x) ∧ ∀ k, (π k : H →L[ℂ] H) * f x = f x * π k) :
    CommutingFields X π :=
  ⟨⟨⟨f, hf⟩, by simp [Filter.cocompact_eq_bot]⟩, h⟩

@[simp]
theorem CommutingFields.eval_mk {f : X → H →L[ℂ] H} (hf : Continuous f)
    (h : ∀ x, IsCompactOperator (f x) ∧ ∀ k, (π k : H →L[ℂ] H) * f x = f x * π k) (x : X) :
    eval x (CommutingFields.mk hf h) = f x := rfl

variable {v₀ : H} {ν : K → ℂ} (hv₀ : ‖v₀‖ = 1) (hν : ∀ k, (π k : H →L[ℂ] H) v₀ = ν k • v₀)

variable (X) in
/-- **The functions times the projection on a line.** -/
def lineField : C(X, ℂ) →ₙₐ[ℂ] CommutingFields X π where
  toFun f := CommutingFields.mk (f := fun x => f x • rankOne ℂ v₀ v₀)
    ((map_continuous f).smul continuous_const) fun x =>
      ⟨(isCompactOperator_rankOne_apply v₀ v₀).smul _, fun k => by
        rw [mul_smul_comm, smul_mul_assoc,
          mul_rankOne_eq (norm_ne_zero_iff.1 (hv₀ ▸ one_ne_zero)) (hν k) (hν k)]⟩
  map_smul' c f := CommutingFields.ext fun x => mul_smul c (f x) _
  map_zero' := CommutingFields.ext fun _ => zero_smul ℂ _
  map_add' f g := CommutingFields.ext fun x => add_smul (f x) (g x) _
  map_mul' f g := CommutingFields.ext fun x => by
    change (f x * g x) • rankOne ℂ v₀ v₀ = (f x • rankOne ℂ v₀ v₀) * (g x • rankOne ℂ v₀ v₀)
    rw [smul_mul_smul_comm, (isIdempotentElem_rankOne_self hv₀).eq]

@[simp]
theorem eval_lineField (f : C(X, ℂ)) (x : X) :
    CommutingFields.eval x (lineField X hv₀ hν f) = f x • rankOne ℂ v₀ v₀ := rfl

/-- The functions times the projection depend continuously on the functions. -/
theorem continuous_lineField : Continuous (lineField X hv₀ hν) :=
  NormedSubalgebra.continuous_of_incl <|
    AddMonoidHomClass.continuous_of_bound (CommutingFields.incl.comp (lineField X hv₀ hν)) 1
      fun f => AlgAction.norm_zeroAtInfty_le (by positivity) fun x => by
        change ‖f x • rankOne ℂ v₀ v₀‖ ≤ 1 * ‖f‖
        rw [norm_smul, norm_rankOne, hv₀, mul_one, mul_one, one_mul]
        exact f.norm_coe_le_norm x

omit [CompleteSpace H] [TopologicalSpace X] [CompactSpace X] in
/-- Operators of rank one depend continuously on their vectors. -/
theorem continuous_rankOne {Y : Type*} [TopologicalSpace Y] {a b : Y → H} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun y => (rankOne ℂ (a y) (b y) : H →L[ℂ] H) := by
  simp only [rankOne_def']
  exact (ContinuousLinearMap.toSpanSingletonCLE.continuous.comp ha).clm_comp
    ((innerSL ℂ).continuous.comp hb)

end KTheory

namespace KTheory

open AlgAction

variable {K X H : Type} [Group K] [TopologicalSpace K] [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : K → unitary (H →L[ℂ] H)}
  {v₀ : H} {ν : K → ℂ}

/-- The class of the idempotent matrix of a family of lines in the coordinates of finitely many
vectors. -/
theorem ofUnital_lineField_eq (hv₀ : ‖v₀‖ = 1) (hν : ∀ k, (π k : H →L[ℂ] H) v₀ = ν k • v₀)
    {p : CommutingFields X π} (hp : p * p = p) {u : X → H} (hu₁ : ∀ x, ‖u x‖ = 1)
    (huν : ∀ x k, (π k : H →L[ℂ] H) (u x) = ν k • u x)
    (hup : ∀ x, CommutingFields.eval x p = rankOne ℂ (u x) (u x)) {κ : Type} [Fintype κ]
    [DecidableEq κ] (h : κ → H) {N : X → ℂ} (hN : Continuous N) (hN₀ : ∀ y, N y ≠ 0)
    (hNu : ∀ y, N y = ∑ j, conj ⟪h j, u y⟫_ℂ * ⟪h j, u y⟫_ℂ) {e : Matrix κ κ C(X, ℂ)}
    (he : IsIdempotentElem e) (heu : ∀ j k y, e j k y = ⟪h j, u y⟫_ℂ * conj ⟪h k, u y⟫_ℂ / N y) :
    ofUnital (α := trivialAction K _) (lineField X hv₀ hν) (apply_trivialAction _)
        (SpaceK.ofIdem e he) =
      ofUnital (α := trivialAction K _) (smulHom p hp) (apply_trivialAction _) (repOne K) := by
  have hv0 : v₀ ≠ 0 := norm_ne_zero_iff.1 (hv₀ ▸ one_ne_zero)
  let a : κ → X → H := fun j y => CommutingFields.eval y p (h j)
  have ha : ∀ j y, a j y = ⟪u y, h j⟫_ℂ • u y := fun j y => by
    change CommutingFields.eval y p (h j) = _
    rw [hup, rankOne_apply]
  have hac : ∀ j, Continuous (a j) := fun j =>
    (CommutingFields.continuous_eval p).clm_apply continuous_const
  have haν : ∀ j y k, (π k : H →L[ℂ] H) (a j y) = ν k • a j y := fun j y k => by
    rw [ha, map_smul, huν, smul_comm]
  let A : κ → CommutingFields X π := fun j =>
    CommutingFields.mk (f := fun y => (N y)⁻¹ • rankOne ℂ (a j y) v₀)
      ((hN.inv₀ hN₀).smul (continuous_rankOne (hac j) continuous_const)) fun y =>
        ⟨(isCompactOperator_rankOne_apply _ _).smul _, fun k => by
          rw [mul_smul_comm, smul_mul_assoc, mul_rankOne_eq hv0 (haν j y k) (hν k)]⟩
  let B : κ → CommutingFields X π := fun j =>
    CommutingFields.mk (f := fun y => rankOne ℂ v₀ (a j y))
      (continuous_rankOne continuous_const (hac j)) fun y =>
        ⟨isCompactOperator_rankOne_apply _ _, fun k => by
          by_cases h0 : a j y = 0
          · simp [h0]
          · exact mul_rankOne_eq h0 (hν k) (haν j y k)⟩
  refine ofUnital_idemClass_eq (α := trivialAction K _) (fun _ _ => rfl) (fun _ _ => rfl)
    (lineField X hv₀ hν) he hp A B ?_ ?_
  · refine CommutingFields.ext fun y => ?_
    refine (map_sum (CommutingFields.eval y) _ _).trans ?_
    have h₁ : ∀ j, CommutingFields.eval y (A j * B j) =
        ((N y)⁻¹ * (conj ⟪h j, u y⟫_ℂ * ⟪h j, u y⟫_ℂ)) • rankOne ℂ (u y) (u y) := fun j => by
        change ((N y)⁻¹ • rankOne ℂ (a j y) v₀) * rankOne ℂ v₀ (a j y) = _
        rw [ha, smul_mul_assoc, ContinuousLinearMap.mul_def, rankOne_comp_rankOne,
          inner_self_eq_norm_sq_to_K, hv₀]
        ext z
        simp [smul_smul, mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => h₁ j, ← Finset.sum_smul, ← Finset.mul_sum,
      ← hNu y, inv_mul_cancel₀ (hN₀ y), one_smul, hup]
  · refine fun j k => CommutingFields.ext fun y => ?_
    change rankOne ℂ v₀ (a j y) * ((N y)⁻¹ • rankOne ℂ (a k y) v₀) =
      e j k y • rankOne ℂ v₀ v₀
    rw [mul_smul_comm, ContinuousLinearMap.mul_def, rankOne_comp_rankOne, smul_smul, ha, ha, heu,
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₁]
    congr 1
    simp
    ring

/-- **The class of a family of lines** is that of an idempotent matrix of functions, whose image at
a point is the line in the coordinates of finitely many vectors. -/
theorem exists_ofIdem_eq_line (hv₀ : ‖v₀‖ = 1) (hν : ∀ k, (π k : H →L[ℂ] H) v₀ = ν k • v₀)
    {p : CommutingFields X π} (hp : p * p = p)
    (hu : ∀ x, ∃ u : H, ‖u‖ = 1 ∧ (∀ k, (π k : H →L[ℂ] H) u = ν k • u) ∧
      CommutingFields.eval x p = rankOne ℂ u u) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (h : κ → H) (e : Matrix κ κ C(X, ℂ))
      (he : IsIdempotentElem e),
      (∀ x u, CommutingFields.eval x p = rankOne ℂ u u → u ≠ 0 → (fun j => ⟪h j, u⟫_ℂ) ≠ 0 ∧
        ∀ v, (e.map fun f => f x) *ᵥ v = v ↔ ∃ c : ℂ, v = c • fun j => ⟪h j, u⟫_ℂ) ∧
      ofUnital (α := trivialAction K _) (lineField X hv₀ hν) (apply_trivialAction _)
          (SpaceK.ofIdem e he) =
        ofUnital (α := trivialAction K _) (smulHom p hp) (apply_trivialAction _) (repOne K) := by
  classical
  choose u hu₁ huν hup using hu
  have hpw : ∀ (h : H) y w, CommutingFields.eval y p = rankOne ℂ w w →
      CommutingFields.eval y p h = ⟪w, h⟫_ℂ • w := fun h y w hw => by rw [hw, rankOne_apply]
  have hpc : ∀ h : H, Continuous fun y => ⟪h, CommutingFields.eval y p h⟫_ℂ := fun h =>
    continuous_const.inner ((CommutingFields.continuous_eval p).clm_apply continuous_const)
  -- finitely many vectors that see all the lines
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun x => {y | ⟪u x, CommutingFields.eval y p (u x)⟫_ℂ ≠ 0})
    fun x => (isOpen_ne_fun (hpc _) continuous_const).mem_nhds
      (by simp [hpw _ _ _ (hup x), hu₁])
  let h : t → H := fun j => u j
  have hs : ∀ y w, CommutingFields.eval y p = rankOne ℂ w w → ∃ j, ⟪h j, w⟫_ℂ ≠ 0 :=
    fun y w hw => by
      obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.1 (ht.symm ▸ Set.mem_univ y :
        y ∈ ⋃ x ∈ t, {y | ⟪u x, CommutingFields.eval y p (u x)⟫_ℂ ≠ 0})
      refine ⟨⟨x, hx⟩, fun h₀ => hxy ?_⟩
      rw [hpw _ _ _ hw, inner_smul_right, show ⟪u x, w⟫_ℂ = 0 from h₀, mul_zero]
  let N : X → ℂ := fun y => ∑ j, ⟪h j, CommutingFields.eval y p (h j)⟫_ℂ
  have hN : Continuous N := continuous_finsetSum _ fun j _ => hpc (h j)
  have hNw : ∀ y w, CommutingFields.eval y p = rankOne ℂ w w →
      N y = ∑ j, conj ⟪h j, w⟫_ℂ * ⟪h j, w⟫_ℂ := fun y w hw => Finset.sum_congr rfl fun j _ => by
    rw [hpw _ _ _ hw, inner_smul_right, inner_conj_symm]
  have hN₀ : ∀ y, N y ≠ 0 := fun y => by
    obtain ⟨j, hj⟩ := hs y _ (hup y)
    rw [hNw y _ (hup y)]
    simp only [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum]
    exact Complex.ofReal_ne_zero.2 (Finset.sum_pos' (f := fun i => Complex.normSq ⟪h i, u y⟫_ℂ)
      (fun _ _ => Complex.normSq_nonneg _) ⟨j, Finset.mem_univ j, Complex.normSq_pos.2 hj⟩).ne'
  let e : Matrix t t C(X, ℂ) := Matrix.of fun j k =>
    ⟨fun y => ⟪h j, CommutingFields.eval y p (h k)⟫_ℂ / N y, (continuous_const.inner
      ((CommutingFields.continuous_eval p).clm_apply continuous_const)).div hN hN₀⟩
  have he' : ∀ y w, CommutingFields.eval y p = rankOne ℂ w w → ∀ j k,
      e j k y = ⟪h j, w⟫_ℂ * conj ⟪h k, w⟫_ℂ / N y := fun y w hw j k => by
    change ⟪h j, CommutingFields.eval y p (h k)⟫_ℂ / N y = _
    rw [hpw _ _ _ hw, inner_smul_right, inner_conj_symm, mul_comm]
  have he : IsIdempotentElem e := Matrix.ext fun j k => ContinuousMap.ext fun y => by
    have hw := hup y
    rw [Matrix.mul_apply, ContinuousMap.sum_apply]
    simp only [ContinuousMap.mul_apply, he' y _ hw]
    have h₁ : ∀ i, ⟪h j, u y⟫_ℂ * conj ⟪h i, u y⟫_ℂ / N y *
        (⟪h i, u y⟫_ℂ * conj ⟪h k, u y⟫_ℂ / N y) = conj ⟪h i, u y⟫_ℂ * ⟪h i, u y⟫_ℂ *
          (⟪h j, u y⟫_ℂ * conj ⟪h k, u y⟫_ℂ / N y ^ 2) := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => h₁ i, ← Finset.sum_mul, ← hNw y _ hw]
    field_simp [hN₀ y]
  refine ⟨t, inferInstance, inferInstance, h, e, he, fun y w hw _ => ⟨fun h₀ => ?_, fun v => ?_⟩,
    ofUnital_lineField_eq hv₀ hν hp hu₁ huν hup h hN hN₀ (fun y => hNw y _ (hup y)) he
      fun j k y => he' y _ (hup y) j k⟩
  · obtain ⟨j, hj⟩ := hs y w hw
    exact hj (congrFun h₀ j)
  · have hv : (e.map fun f => f y) *ᵥ v =
        ((∑ k, conj ⟪h k, w⟫_ℂ * v k) / N y) • fun j => ⟪h j, w⟫_ℂ := funext fun j => by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, he' y w hw, Pi.smul_apply,
        smul_eq_mul, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    refine ⟨fun hv' => ⟨_, hv'.symm.trans hv⟩, ?_⟩
    rintro ⟨c, rfl⟩
    rw [hv]
    congr 1
    have h₁ : ∑ k, conj ⟪h k, w⟫_ℂ * (c • fun j => ⟪h j, w⟫_ℂ) k = c * N y := by
      rw [hNw y w hw, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h₁, mul_div_cancel_right₀ _ (hN₀ y)]

end KTheory

end
