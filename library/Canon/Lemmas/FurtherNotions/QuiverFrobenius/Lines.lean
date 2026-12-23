/-
An arrow between two lines: polynomials in one weight vector and the weights of D_q.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.NaturalAction
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardAction
import Canon.Lemmas.FurtherNotions.QuiverFrobenius.Weights
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Derivation

/-!
# An arrow between two lines

* `FurtherNotions.QuantumQuiver.Lines.action c`: the polynomials in one variable, which has weight `c`
  at the source of the arrow and `-c` at its target.
* `FurtherNotions.QuantumQuiver.Lines.entryWeight_inl`, `entryWeight_inr`: the weights of the two
  coordinates.
* `FurtherNotions.QuantumQuiver.Lines.exists_character`: a character of `D_q(Mat(Q, d))` that vanishes
  at neither coordinate.
-/

noncomputable section

namespace FurtherNotions.QuantumQuiver.Lines

open QuantumGroup SourceTargetQuiver ReductiveDatum Polynomial QuiverFrobenius

section Action

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The character of `𝔤𝔩₁` with value `c` on the unit matrix. -/
def character (c : ℂ) : (gl 1).lieAlgebra ℂ →ₗ⁅ℂ⁆ ℂ :=
  lieAlgebra.lift (gl 1) (AddMonoidHom.mk' (fun μ => μ 1 * c) fun μ ν => by simp [add_mul])
    (fun i => i.elim0) (fun i => i.elim0) (fun μ ν => by simp [Ring.lie_def, mul_comm])
    (fun _ i => i.elim0) (fun _ i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) fun i => i.elim0

theorem character_h (c : ℂ) (μ : (Fin 1 → ℤ) →+ ℤ) :
    character c (lieAlgebra.h (gl 1) ℂ μ) = μ 1 * c :=
  lieAlgebra.lift_h ..

/-- Multiples of one derivation commute. -/
theorem lie_smul_smul (a b : ℂ) (D : Derivation ℂ ℂ[X] ℂ[X]) : ⁅a • D, b • D⁆ = 0 :=
  Derivation.ext fun p => by
    rw [Derivation.commutator_apply]
    simp [smul_smul, mul_comm]

/-- The Lie algebra `𝔤𝔩₁` acts on the polynomials in `x` by the multiples of `x d/dx`. -/
def scaling (c : ℂ) : (gl 1).lieAlgebra ℂ →ₗ⁅ℂ⁆ Derivation ℂ ℂ[X] ℂ[X] where
  toFun x := character c x • mkDerivation ℂ X
  map_add' x y := by rw [map_add, add_smul]
  map_smul' r x := by rw [map_smul, smul_assoc, RingHom.id_apply]
  map_lie' {x y} := by
    rw [lie_smul_smul, LieHom.map_lie, Ring.lie_def, mul_comm, sub_self, zero_smul]

/-- The weight of the variable at a vertex: `c` at the source of the arrow, `-c` at its target. -/
def weight (c : ℂ) (v : Fin 2) : ℂ := if v = 0 then c else -c

/-- The polynomials in one variable, which has weight `c` at the source of the arrow and `-c` at
its target. -/
def action (c : ℂ) : GlModuleAlgebra (Q := oneArrow) (fun _ => 1) ℂ[X] where
  atVertex v := derivationModuleAlgebra (gl 1) (scaling (weight c v))
  commute v w _ := commute_derivationAct (Q := oneArrow) (d := fun _ => 1) (v := v) (w := w) _ _
    fun _ _ => lie_smul_smul ..

theorem act_h (c : ℂ) (v : Fin 2) (μ : (Fin 1 → ℤ) →+ ℤ) (p : ℂ[X]) (k : ℕ) :
    (((action c).atVertex v).act (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl 1) ℂ μ)) p).coeff k =
      μ 1 * (k * weight c v) * p.coeff k := by
  refine (congrArg (coeff · k) (derivationAct_ι _ (scaling (weight c v)) _ p)).trans ?_
  change ((character _ _ • mkDerivation ℂ X) p).coeff k = _
  rw [character_h, Derivation.smul_apply, mkDerivation_apply, coeff_smul, smul_eq_mul, smul_eq_mul]
  rcases k with - | k
  · simp
  · rw [coeff_mul_X, coeff_derivative]
    push_cast
    ring

/-- A polynomial is a weight vector if its monomials are, and `x ^ k` has `k` times the weight of
`x`. -/
theorem mem_weightSpace_iff {c : ℂ} {v : Fin 2} {y : Fin 1 → ℤ} {p : ℂ[X]} :
    p ∈ envelopingAlgebra.weightSpace (gl 1) ℂ ((action c).atVertex v).act y ↔
      ∀ k, p.coeff k ≠ 0 → k * weight c v = y 0 := by
  have hy : ∀ μ : (Fin 1 → ℤ) →+ ℤ, μ y = μ 1 * y 0 := fun μ => by
    rw [mul_comm, ← smul_eq_mul, ← map_zsmul]
    exact congrArg μ (funext fun i => by simp [Subsingleton.elim i 0])
  simp_rw [envelopingAlgebra.mem_weightSpace, Polynomial.ext_iff, coeff_smul, act_h, hy]
  refine ⟨fun h k hk => ?_, fun h μ k => ?_⟩
  · simpa using mul_right_cancel₀ hk (h (Pi.evalAddMonoidHom (fun _ => ℤ) 0) k)
  · rcases eq_or_ne (p.coeff k) 0 with hk | hk
    · rw [hk, mul_zero, smul_zero]
    · rw [h k hk, smul_eq_mul, Int.cast_mul]

/-- The weights are integral exactly when `c` is an integer. -/
theorem iSup_weightSpace_iff {c : ℂ} : (∀ v, ⨆ y, envelopingAlgebra.weightSpace (gl 1) ℂ
    ((action c).atVertex v).act y = ⊤) ↔ ∃ n : ℤ, n = c := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra! hc
    have hle : ⨆ y, envelopingAlgebra.weightSpace (gl 1) ℂ ((action c).atVertex (0 : Fin 2)).act y ≤
        LinearMap.ker (lcoeff ℂ 1) := iSup_le fun y p hp => by
      by_contra hp1
      exact hc (y 0) (by simpa [weight] using (mem_weightSpace_iff.1 hp 1 hp1).symm)
    have := hle (h 0 ▸ Submodule.mem_top : (X : ℂ[X]) ∈ _)
    simp at this
  · rintro ⟨n, rfl⟩ v
    refine top_le_iff.1 fun p _ => ?_
    induction p using Polynomial.induction_on' with
    | add p r hp hr => exact add_mem (hp trivial) (hr trivial)
    | monomial k a =>
      refine Submodule.mem_iSup_of_mem (fun _ => k * if v = 0 then n else -n)
        (mem_weightSpace_iff.2 fun j hj => ?_)
      obtain rfl : k = j := by_contra fun h => hj (coeff_monomial_of_ne a (Ne.symm h))
      rw [weight]
      split_ifs <;> push_cast <;> rfl

end Action

section Coordinates

variable (q : ℂˣ)

/-- The coordinate of an arrow between two lines. -/
abbrev coordinate : QuantumQuiverAlgebra q oneArrow fun _ => 1 :=
  QuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inl 0) 0 0

/-- The coordinate of the opposite arrow. -/
abbrev dualCoordinate : QuantumQuiverAlgebra q oneArrow fun _ => 1 :=
  QuantumQuiverAlgebra.gen q oneArrow (fun _ => 1) (.inr 0) 0 0

/-- The coordinate has weight `1` at the source and `-1` at the target of the arrow. -/
theorem entryWeight_inl (v : Fin 2) : entryWeight (Q := oneArrow) (d := fun _ => 1) v
    ⟨.inl 0, 0, 0⟩ = fun _ => if v = 0 then 1 else -1 := by
  rw [← Weights.entryWeight_eq]
  fin_cases v <;> simp

/-- The coordinate of the opposite arrow has the opposite weights. -/
theorem entryWeight_inr (v : Fin 2) : entryWeight (Q := oneArrow) (d := fun _ => 1) v
    ⟨.inr 0, 0, 0⟩ = fun _ => if v = 0 then -1 else 1 := by
  rw [← Weights.entryWeight_eq]
  fin_cases v <;> simp

variable {q}

/-- The values `1` and `q / (1 - q²)` respect the relations of an arrow between two lines. -/
theorem eq_of_edgeRelation (hq : (q : ℂ) ^ 2 ≠ 1) (a b : ℂ)
    (h : EdgeRelation q (!![1] : Matrix (Fin 1) (Fin 1) ℂ)
      (!![(q : ℂ) / (1 - (q : ℂ) ^ 2)] : Matrix (Fin 1) (Fin 1) ℂ) a b) : a = b := by
  have hne : (1 : ℂ) - (q : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 fun e => hq e.symm
  rcases h with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ <;>
    obtain ⟨i₁, i₂⟩ := i <;> obtain ⟨j₁, j₂⟩ := j <;>
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type]
  all_goals field_simp
  ring

/-- For `q ^ 2 ≠ 1` there is a character of `D_q` that vanishes at neither coordinate. -/
theorem exists_character (hq : (q : ℂ) ^ 2 ≠ 1) :
    ∃ χ : QuantumQuiverAlgebra q oneArrow (fun _ => 1) →ₐ[ℂ] ℂ,
      χ (coordinate q) ≠ 0 ∧ χ (dualCoordinate q) ≠ 0 := by
  let G : oneArrow.MatrixFamily (fun _ => 1) ℂ := fun x => match x with
    | .inl _ => (!![1] : Matrix (Fin 1) (Fin 1) ℂ)
    | .inr _ => (!![(q : ℂ) / (1 - (q : ℂ) ^ 2)] : Matrix (Fin 1) (Fin 1) ℂ)
  have hrel : ∀ a b, QuiverRelation q G a b → a = b := by
    rintro a b (⟨e, h, -⟩ | ⟨e, -, h⟩ | ⟨x, y, hxy, -⟩)
    · exact absurd h (show (0 : Fin 2) ≠ 1 by decide)
    · exact eq_of_edgeRelation hq a b h
    · exact absurd hxy (by simp [Fin.fin_one_eq_zero])
  have h := quiverLift_gen G ((quiverRelation_forall q G).1 hrel)
  exact ⟨_, fun e => one_ne_zero ((h (.inl 0) (0 : Fin 1) (0 : Fin 1)).symm.trans e), fun e =>
    div_ne_zero q.ne_zero (sub_ne_zero.2 fun e => hq e.symm)
      ((h (.inr 0) (0 : Fin 1) (0 : Fin 1)).symm.trans e)⟩

/-- The coordinate has the weight `1` at the source and `-1` at the target of the arrow, and no other
weights. -/
theorem eq_of_mem_weightSpace {A : Type*} [Ring A] [Algebra ℂ A]
    {G : oneArrow.MatrixFamily (fun _ => 1) A}
    {ρ : QuantumGlModuleAlgebra q (Q := oneArrow) (fun _ => 1) A} (hρ : IsStandardAction G ρ)
    (h0 : G (.inl 0) (0 : Fin 1) (0 : Fin 1) ≠ 0) (v : Fin 2) {y : Fin 1 → ℤ}
    (hy : G (.inl 0) (0 : Fin 1) (0 : Fin 1) ∈
      LusztigUq.weightSpace (gl 1) q (ρ.fullAtVertex v).act y) :
    y = fun _ => if v = 0 then 1 else -1 := by
  by_contra hne
  exact h0 (Submodule.disjoint_def.1 ((LusztigUq.iSupIndep_weightSpace _).pairwiseDisjoint hne) _ hy
    (entryWeight_inl v ▸ Weights.entry_mem_weightSpace hρ v ⟨.inl 0, 0, 0⟩))

/-- There is a standard action at a primitive third root of unity. -/
theorem exists_order_three : ∃ (q : ℂˣ) (ρ : QuantumGlModuleAlgebra q (Q := oneArrow) (fun _ => 1)
    (QuantumQuiverAlgebra q oneArrow fun _ => 1)), orderOf q = 3 ∧ (q : ℂ) ^ 2 ≠ 1 ∧
      IsStandardAction (QuantumQuiverAlgebra.gen q oneArrow fun _ => 1) ρ := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  obtain ⟨q, hq⟩ := h.isUnit (by norm_num)
  obtain ⟨ρ, hρ⟩ := exists_standardAction (q := q) (Q := oneArrow) (d := fun _ => 1)
  rw [← hq] at h
  exact ⟨q, ρ, (IsPrimitiveRoot.coe_units_iff.1 h).eq_orderOf.symm,
    h.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num), hρ⟩

end Coordinates

end FurtherNotions.QuantumQuiver.Lines

end
