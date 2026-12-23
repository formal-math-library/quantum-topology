import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Complex
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.RowInstance

/-!
# The axis of direction zero in the complex of all directions

Setting to zero the variables `x(i, u)` with `u l ≠ 0` for some `l ≠ 0` carries the terms of the
complex of all directions at the multi-indices `(n, 0, …, 0)` to the slices of the one-operator
complex of rows, compatibly with the differentials and with every matrix coaction.

## Main definitions

* `GarsideBaxter.FiniteGeneration.axisHom`: the substitution.
* `GarsideBaxter.FiniteGeneration.axisValue`: the restriction of a form.
-/

noncomputable section

open MvPolynomial

namespace GarsideBaxter.FiniteGeneration

open Substitution

variable (k : Type*) [Field k] (p : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ)

/-- Keep the variables on the axis of direction zero. -/
def axisHom :
    MvPolynomial (ι × (Fin (r + 1) → Fin p)) k →ₐ[k] MvPolynomial (ι × Fin p) k :=
  aeval fun x => if ∀ l : Fin r, (x.2 l.succ : ℕ) = 0 then X (x.1, x.2 0) else 0

/-- The restriction of a form to the axis at the place `n`. -/
def axisValue (n : ℕ) : Forms k p ι (r + 1) →ₗ[k] MvPolynomial (ι × Fin p) k :=
  (axisHom k p ι r).toLinearMap ∘ₗ LinearMap.proj (Pi.single 0 n)

variable {k p ι r}

omit [Fintype ι] [DecidableEq ι] in
/-- A variable off the axis of direction zero goes to zero, one on it to that of its place. -/
theorem axisHom_X (x : ι × (Fin (r + 1) → Fin p)) :
    axisHom k p ι r (X x) =
      if ∀ l : Fin r, (x.2 l.succ : ℕ) = 0 then X (x.1, x.2 0) else 0 :=
  aeval_X _ x

omit [Fintype ι] [DecidableEq ι] in
/-- The restriction reads a form at the multi-index `(n, 0, …, 0)`. -/
theorem axisValue_apply (n : ℕ) (f : Forms k p ι (r + 1)) :
    axisValue k p ι r n f = axisHom k p ι r (f (Pi.single 0 n)) :=
  rfl

variable [Fact p.Prime] [CharP k p]

omit [CharP k p] in
/-- Direction zero restricts to the shift. -/
theorem axisHom_directionOp_zero (f : MvPolynomial (ι × (Fin (r + 1) → Fin p)) k) :
    axisHom k p ι r (directionOp k p ι 0 f) = shiftDerivation k p ι (axisHom k p ι r f) := by
  obtain ⟨g, rfl⟩ := rename_surjective _ (consVariable p ι (r := r)).surjective f
  rw [directionOp_zero_rename]
  induction g using MvPolynomial.induction_on with
  | C a => simp [axisHom]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f z hf =>
    obtain ⟨⟨i, u⟩, a⟩ := z
    have hX : axisHom k p ι r (rename (consVariable p ι)
        (shiftDerivation k p (ι × (Fin r → Fin p)) (X ((i, u), a)))) =
          shiftDerivation k p ι (axisHom k p ι r (rename (consVariable p ι) (X ((i, u), a)))) := by
      rw [shiftDerivation_X, rename_X, axisHom_X]
      simp only [consVariable, Equiv.coe_fn_mk, Fin.cons_succ, Fin.cons_zero]
      by_cases hu : ∀ l, (u l : ℕ) = 0
      · rw [if_pos hu, shiftDerivation_X]
        split_ifs with ha
        · rw [rename_X, axisHom_X]
          simp [hu]
        · simp
      · rw [if_neg hu, map_zero]
        split_ifs with ha
        · rw [rename_X, axisHom_X,
            if_neg fun h' => hu fun l => by simpa [consVariable] using h' l]
        · simp
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hf, hX]

omit [CharP k p] in
/-- The iterates of direction zero restrict to the iterates of the shift. -/
theorem axisHom_directionOp_zero_pow (s : ℕ) (f : MvPolynomial (ι × (Fin (r + 1) → Fin p)) k) :
    axisHom k p ι r ((directionOp k p ι 0 ^ s) f) =
      (shiftDerivation k p ι)^[s] (axisHom k p ι r f) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply, axisHom_directionOp_zero, ih, Function.iterate_succ_apply']

omit [CharP k p] in
/-- **The differential restricts to the maps of the row complex.** -/
theorem axisValue_differential (n : ℕ) (f : Forms k p ι (r + 1)) :
    axisValue k p ι r (n + 1) (differential k p ι (r + 1) f) =
      (shiftDerivation k p ι)^[rowStep p n] (axisValue k p ι r n f) := by
  rw [axisValue_apply, differential_apply, map_sum, Finset.sum_eq_single (0 : Fin (r + 1))
    (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Pi.single_eq_same, if_pos (Nat.succ_pos n), Nat.add_sub_cancel]
  have hs : stepSign k (0 : Fin (r + 1)) (Pi.single 0 (n + 1)) = 1 := by
    rw [stepSign, Finset.filter_eq_empty_iff.2 fun i _ => (Fin.zero_le i).not_gt,
      Finset.sum_empty, pow_zero]
  have hu : Function.update (Pi.single (0 : Fin (r + 1)) (n + 1)) 0 n =
      (Pi.single 0 n : Fin (r + 1) → ℕ) := by
    funext l
    by_cases hl : l = 0
    · subst hl; simp
    · simp [hl]
  rw [hs, one_smul, hu, axisValue_apply, rowStep, stepOp]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_pos h, if_pos (Nat.even_iff.2 h), Function.iterate_one, axisHom_directionOp_zero]
  · rw [if_neg (show ¬n % 2 = 0 by omega), if_neg fun e => by rw [Nat.even_iff] at e; omega,
      axisHom_directionOp_zero_pow]

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] [CharP k p] in
/-- A weight in direction zero and the degree restrict. -/
theorem isWeightedHomogeneous_axisHom {μ : ℕ × (Fin (r + 1) → ℕ)}
    {f : MvPolynomial (ι × (Fin (r + 1) → Fin p)) k}
    (hf : IsWeightedHomogeneous (variableWeight p ι) f μ) :
    IsWeightedHomogeneous (rowVarWeight (m := ι) (p := p)) (axisHom k p ι r f)
      (μ.1, μ.2 0) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem (weightedHomogeneousSubmodule k _ _) fun d hd => ?_
  rw [axisHom, aeval_monomial, Finsupp.prod, ← hf (mem_support_iff.1 hd), algebraMap_eq]
  have h : IsWeightedHomogeneous (rowVarWeight (m := ι) (p := p))
      (∏ x ∈ d.support, (if ∀ l : Fin r, (x.2 l.succ : ℕ) = 0 then X (x.1, x.2 0) else 0) ^ d x :
        MvPolynomial (ι × Fin p) k) (∑ x ∈ d.support, d x • ((1 : ℕ), (x.2 0 : ℕ))) := by
    refine IsWeightedHomogeneous.prod _ _ _ fun x _ => IsWeightedHomogeneous.pow ?_ _
    split_ifs
    · exact isWeightedHomogeneous_X k _ _
    · exact isWeightedHomogeneous_zero k _ _
  have e : (∑ x ∈ d.support, d x • ((1 : ℕ), (x.2 0 : ℕ))) =
      ((Finsupp.weight (variableWeight p ι) d).1, (Finsupp.weight (variableWeight p ι) d).2 0) := by
    simp [Finsupp.weight_apply, Finsupp.sum, variableWeight, Prod.fst_sum, Prod.snd_sum,
      Finset.sum_apply, Prod.ext_iff]
  rw [← e]
  have h' := (isWeightedHomogeneous_C (rowVarWeight (m := ι) (p := p)) (coeff d f)).mul h
  rwa [zero_add] at h'

variable {H O : Type*} [Ring H] [Algebra k H] [CommRing O] [Bialgebra k O]
  (c : MatrixCoaction k H O ι)

omit [Fact p.Prime] [CharP k p] in
/-- The restriction commutes with the action. -/
theorem axisHom_act (h : H) (f : MvPolynomial (ι × (Fin (r + 1) → Fin p)) k) :
    axisHom k p ι r (c.act (Fin (r + 1) → Fin p) h f) = c.act (Fin p) h (axisHom k p ι r f) := by
  refine (op_comm_algHom (axisHom k p ι r) _ (c.variableMatrix (Fin (r + 1) → Fin p))
    (AlgHom.id k O) (fun x => ?_) _ f).symm
  obtain ⟨i, u⟩ := x
  rw [axisHom_X, Fintype.sum_prod_type]
  by_cases hu : ∀ l : Fin r, (u l.succ : ℕ) = 0
  · rw [if_pos hu, subst_X, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (u 0) (fun b _ hb => by simp [c.variableMatrix_apply, hb]) (by simp),
      Finset.sum_eq_single u (fun b _ hb => by simp [c.variableMatrix_apply, hb]) (by simp),
      axisHom_X, if_pos hu, map_X]
    simp [c.variableMatrix_apply]
  · rw [if_neg hu, map_zero]
    refine (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_).symm
    by_cases hb : b = u
    · rw [axisHom_X, if_neg (by rw [hb]; exact hu), map_zero, mul_zero]
    · simp [c.variableMatrix_apply, hb]

end GarsideBaxter.FiniteGeneration
