/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.TwoStrandWeights
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.UnshiftedCrossings

/-!
# The weights in the closures of two strands

The closures of the unit and of the crossings of two strands are Koszul complexes.  If the action of
the two scalings is multiplied by a character, so is that on the even function `1`, whose weight is
an invariant of the object of the derived category.

## Main results

* `FurtherNotions.OblomkovRozansky.nonempty_twist_word`: the crossings, by any word.
* `FurtherNotions.OblomkovRozansky.nonempty_twist_unit`: the unit.
* `FurtherNotions.OblomkovRozansky.eigenvalueKoszul_injective`: the weight is an invariant.
-/

noncomputable section

open Braid CategoryTheory MatrixFactorization OblomkovRozansky FurtherTheory
open FurtherTheory.TwoStrands FreeTriple

namespace FurtherNotions.OblomkovRozansky

/-- The Koszul complex `[x₁₁ - x₂₂, 0]` on two strands: the multiplication by `x₁₁ - x₂₂`, from odd
to even functions, where `T_sc` acts on the even function `1` with the weight `q^a t^b`, and the
diagonal matrices in `B` by the character `(b₂₂ / b₁₁)^k`. -/
def eigenvalueKoszul (a b k : ℤ) : PeriodicComplex 2 :=
  koszulComplex eigenvalueDifference (weightCharacter_mem a b k)
    (weightCharacter_mem (a + 2) (b + 1) k) fun h p => by
      show _ * ((h • p).X 0 0 - (h • p).X 1 1) = _ * (p.X 0 0 - p.X 1 1)
      have hl := h.2.2.1.ne_zero
      have hm := h.2.2.2.ne_zero
      rw [X_smul_diag, X_smul_diag, weightCharacter_apply, weightCharacter_apply, zpow_add,
        zpow_add]
      push_cast
      field_simp

/-- The Koszul complex of the commutator of `X` and `Y` on two strands, where the even function `1`
has the weight `q^a t^b`. -/
def commutatorKoszul (a b : ℤ) : PeriodicComplex 2 :=
  koszulComplex commutatorEntry (weightCharacter_mem a b 0) (weightCharacter_mem a (b - 1) 1)
    fun h p => by
      have hY : (h • p).Y 0 1 = ((differenceCharacter h * h.2.2.2 : ℂˣ) : ℂ) * p.Y 0 1 :=
        (congrArg (fun A : strictUpper 2 => A.1 0 1) (lastStrict_smul h p)).trans
          (diagonalHom_smul_apply h (lastStrict p))
      show _ * ((h • p).Y 0 1 * ((h • p).X 0 0 - (h • p).X 1 1)) =
        _ * (p.Y 0 1 * (p.X 0 0 - p.X 1 1))
      have h₀ := (OblomkovRozansky.borelEntry 0 (h.2.1 0)).ne_zero
      have h₁ := (OblomkovRozansky.borelEntry 1 (h.2.1 0)).ne_zero
      have hl := h.2.2.1.ne_zero
      have hm := h.2.2.2.ne_zero
      rw [hY, X_smul_diag, X_smul_diag, weightCharacter_apply, weightCharacter_apply, zpow_sub]
      simp only [differenceCharacter, MonoidHom.coe_mk, OneHom.coe_mk]
      push_cast
      field_simp

/-- The closure of the matrix of the crossings, twisted by a character. -/
theorem nonempty_twist_crossing
    {X : MixedFactorization (configurationSpace 2 2) (potential 2)}
    (hX : HasCrossingMatrix 0 X) {ψ : EquivGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ}
    (hψ : (fun h => (ψ h : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2) {a b k : ℤ}
    (hk : ∀ h, closureCharacter 2 h * ψ (closureHom 2 h) =
      weightCharacter (a + 2) (b + 1) k h) :
    Nonempty ((stableQuasiIsos 2).Q.obj
        (invariantComplex (restrictToClosureObj ((characterTwist ψ hψ).obj X))) ≅
      (stableQuasiIsos 2).Q.obj (eigenvalueKoszul a b k)) := by
  obtain ⟨β, P, -⟩ := hX
  refine nonempty_closure_iso _ _ _ P hψ hk (fun h => ?_) (fun h => rfl) (fun q => ⟨?_, ?_⟩)
    (fun q => ⟨framedColumn_closurePoint q, ?_⟩) zero_le_one fun τ => ?_
  · have e : crossingWeight 0 secondRoot (strongProj _ 2 2 (closureHom 2 h)) = h.2.2.1 ^ 2 *
      h.2.2.2 * OblomkovRozansky.borelEntry 0 (h.2.1 0) *
        (OblomkovRozansky.borelEntry 0 (h.2.1 0))⁻¹ := rfl
    rw [e, mul_inv_cancel_right, weightCharacter_apply, weightCharacter_apply, zpow_add,
      zpow_add, zpow_one, zpow_ofNat, mul_right_comm, mul_mul_mul_comm]
  · exact framedX_first_closurePoint q
  · show transition (closurePoint q) 0 0 *
        (framedX (closurePoint q) 0 0 - framedX (closurePoint q) 1 1) +
      transition (closurePoint q) 1 0 * framedX (closurePoint q) 0 1 =
        q.triple.X 0 0 - q.triple.X 1 1
    simp [transition_closurePoint, framedX_closurePoint]
  · have h : transition (closurePoint q) 1 0 = 0 := by simp [transition_closurePoint]
    exact (congrArg (· * _ * _) h).trans (by simp)
  · rw [weightCharacter_torusElement, weightCharacter_torusElement, pow_zero, one_mul]

/-- The closure of a crossing of two strands, multiplied by `λ^p μ^r`. -/
theorem nonempty_twist_letter (s : Bool) (p r : ℤ) :
    Nonempty ((closureFunctor 2).obj ((homotopyClass 2).obj
      ((wordFactorization [((0 : Fin (2 - 1)), s)]).twist (scalingCharacter _ 2 2 p r))) ≅
        (stableQuasiIsos 2).Q.obj (eigenvalueKoszul (p - 3) (r - 1) (if s then 0 else 1))) := by
  refine (closureFunctor_obj _).elim fun i => Nonempty.map (i ≪≫ ·) ?_
  let ψ := copyEntry (GL (Fin 2) ℂ) (ℓ := 2) 0 (leftStrand (n := 2) 0) *
    (copyEntry (GL (Fin 2) ℂ) 1 (rightStrand (n := 2) 0))⁻¹
  let φ := (scaleCharacter (GL (Fin 2) ℂ) 2 2 * muCharacter _ 2 2).comp (strongProj _ 2 2)
  let R := equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2
  let c := scalingCharacter (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2 p r
  have hψ : (fun h => (ψ h : ℂ)) ∈ R := (positiveCharacter (n := 2) 0).regular
  have hφ : (fun h => (φ h : ℂ)) ∈ R := (mul_mem scaleCharacter_mem muCharacter_mem).2.1
  have hmul : ∀ {a b : EquivGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ}, (fun h => (a h : ℂ)) ∈ R →
      (fun h => (b h : ℂ)) ∈ R → (fun h => ((a * b) h : ℂ)) ∈ R := fun ha hb => by
    convert mul_mem ha hb using 1
    exact funext fun h => Units.val_mul _ _
  obtain ⟨X, hX, hN⟩ := exists_shift_eq_negativeCrossingFactorization (n := 2) 0
  cases s
  · have e : (negativeCrossingFactorization (n := 2) 0).twist c =
        (characterTwist (c.char * φ) (hmul c.regular hφ)).obj X := by
      rw [← characterTwist_characterTwist _ c.regular hφ, ← hN]
      rfl
    have := nonempty_twist_crossing hX (hmul c.regular hφ) (a := p - 3) (b := r - 1)
      (k := 1) fun h => by
        have hl := h.2.2.1.ne_zero
        have hm := h.2.2.2.ne_zero
        have e' : (c.char * φ) (closureHom 2 h) =
          h.2.2.1 ^ p * h.2.2.2 ^ r * (h.2.2.1 * h.2.2.2) := rfl
        rw [e', closureCharacter_two, weightCharacter_apply, weightCharacter_apply, sub_add_cancel,
          show p - 3 + 2 = p + -1 by ring, zpow_add]
        refine Units.ext ?_
        push_cast
        field_simp
    rw [← e] at this
    exact this
  · have e : (positiveCrossingFactorization (n := 2) 0).twist c =
        (characterTwist (c.char * (ψ * φ)) (hmul c.regular (hmul hψ hφ))).obj X := by
      rw [← characterTwist_characterTwist _ c.regular (hmul hψ hφ),
        ← characterTwist_characterTwist _ hψ hφ, ← twist_negativeCrossingFactorization, ← hN]
      rfl
    have := nonempty_twist_crossing hX (hmul c.regular (hmul hψ hφ)) (a := p - 3) (b := r - 1)
      (k := 0) fun h => by
        have hl := h.2.2.1.ne_zero
        have hm := h.2.2.2.ne_zero
        have h₀ := (OblomkovRozansky.borelEntry 0 (h.2.1 0)).ne_zero
        have h₁ := (OblomkovRozansky.borelEntry 1 (h.2.1 0)).ne_zero
        have e' : (c.char * (ψ * φ)) (closureHom 2 h) = h.2.2.1 ^ p * h.2.2.2 ^ r *
          (OblomkovRozansky.borelEntry 0 (h.2.1 0) * (OblomkovRozansky.borelEntry 1 (h.2.1 0))⁻¹ *
            (h.2.2.1 * h.2.2.2)) := rfl
        rw [e', closureCharacter_two, weightCharacter_apply, weightCharacter_apply, sub_add_cancel,
          show p - 3 + 2 = p + -1 by ring, zpow_add]
        refine Units.ext ?_
        push_cast
        field_simp
    rw [← e] at this
    exact this

/-- The closure of the product of the letters of any word of `σ^±1`, multiplied by `λ^p μ^r`. -/
theorem nonempty_twist_word (s : Bool) (p r : ℤ) {w : List (Fin (2 - 1) × Bool)}
    (h : BraidGroup.mk 2 (FreeGroup.mk w) =
      BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), s)])) :
    Nonempty ((closureFunctor 2).obj ((homotopyClass 2).obj
      ((wordFactorization w).twist (scalingCharacter _ 2 2 p r))) ≅
        (stableQuasiIsos 2).Q.obj (eigenvalueKoszul (p - 3) (r - 1) (if s then 0 else 1))) := by
  obtain ⟨a⟩ := nonempty_wordFactorization_congr h
  obtain ⟨b⟩ := nonempty_twist_letter s p r
  exact ⟨(closureFunctor 2).mapIso ((EquivariantFactorization.twistHomotopyFunctor
    (scalingCharacter _ 2 2 p r)).mapIso a) ≪≫ b⟩

/-- The closure of the unit of two strands, multiplied by `λ^p μ^r`. -/
theorem nonempty_twist_unit (p r : ℤ) :
    Nonempty ((closureFunctor 2).obj ((homotopyClass 2).obj
      ((unitMatrixFactorization 2).twist (scalingCharacter _ 2 2 p r))) ≅
        (stableQuasiIsos 2).Q.obj (commutatorKoszul (p - 2) r)) := by
  refine (closureFunctor_obj _).elim fun i => Nonempty.map (i ≪≫ ·) ?_
  obtain ⟨β, P, -⟩ := hasUnitMatrix_unitMatrixFactorization 2
  have hβ : ∀ z, framedX z 1 0 * framedColumn 0 1 z + β secondRoot z * transition z 1 0 =
      potential 2 z := fun z => by
    have h := P.sum_mul z
    rw [univ_root_pair, Finset.sum_pair (by decide)] at h
    exact h
  let s := scalingCharacter (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2 p r
  refine nonempty_closure_iso (ψ := s.char) _ _ _ P s.regular (fun h => ?_) (fun h => ?_)
    (fun h => rfl) (fun q => ⟨framedX_first_closurePoint q,
      column_closurePoint (P.left_mem secondRoot) hβ q⟩)
    (fun q => ⟨framedColumn_closurePoint q, ?_⟩) le_rfl fun τ => ?_
  · have e' : s.char (closureHom 2 h) = h.2.2.1 ^ p * h.2.2.2 ^ r := rfl
    rw [e', closureCharacter_two, weightCharacter_apply, weightCharacter_apply, zpow_sub, zpow_sub]
    refine Units.ext ?_
    push_cast
    field_simp
  · have e : unitWeight secondRoot (strongProj _ 2 2 (closureHom 2 h)) =
      h.2.2.2⁻¹ * OblomkovRozansky.borelEntry 1 (h.2.1 0) *
        (OblomkovRozansky.borelEntry 0 (h.2.1 0))⁻¹ := rfl
    have hm := h.2.2.2.ne_zero
    have hb := (OblomkovRozansky.borelEntry 0 (h.2.1 0)).ne_zero
    rw [e, weightCharacter_apply, weightCharacter_apply, zpow_sub h.2.2.2]
    refine Units.ext ?_
    push_cast
    field_simp
  · exact (congrFun₂ (transition_closurePoint q) 1 0).trans (by simp)
  · rw [weightCharacter_torusElement, weightCharacter_torusElement]
    simp

/-- **The weight is an invariant** of the object of the derived category. -/
theorem eigenvalueKoszul_injective {a b k a' b' k' : ℤ}
    (e : (stableQuasiIsos 2).Q.obj (eigenvalueKoszul a b k) ≅
      (stableQuasiIsos 2).Q.obj (eigenvalueKoszul a' b' k')) :
    a - 2 * k = a' - 2 * k' ∧ b = b' := by
  have key : ∀ t u : ℂˣ, t ^ (a - 2 * k) * u ^ b = t ^ (a' - 2 * k') * u ^ b' := fun t u => by
    have h := (weight_eq_of_iso eigenvalueDifference_ne_zero e blockTriple_mem (sub_self _)).2
      ((), fun _ => borelDiag ![t, t⁻¹], t, u)
      (FreeTriple.ext
        (show (blockElement t • blockTriple).X = _ from congrArg _ (blockElement_smul t))
        (show _ • (_ * (0 : Matrix (Fin 2) (Fin 2) ℂ) * _) = 0 by simp)
        (show (blockElement t • blockTriple).v = _ from congrArg _ (blockElement_smul t)))
    have hb : ∀ x y z : ℤ, weightCharacter x y z ((), fun _ => borelDiag ![t, t⁻¹], t, u) =
        weightCharacter x y z (blockElement t) * u ^ y := fun x y z => by
      have e : blockElement t = ((), fun _ => borelDiag ![t, t⁻¹], t, 1) := rfl
      rw [e, weightCharacter_apply, weightCharacter_apply, one_zpow, mul_one, mul_right_comm]
    rw [hb, hb, weightCharacter_blockElement, weightCharacter_blockElement] at h
    exact h
  have two : ∀ k l : ℤ, (Units.mk0 (2 : ℂ) two_ne_zero) ^ k = Units.mk0 2 two_ne_zero ^ l → k = l :=
    fun k l h => by
      have h' := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) h
      simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow, Complex.norm_ofNat] at h'
      exact zpow_right_injective₀ two_pos (by norm_num) h'
  exact ⟨two _ _ (by simpa using key (Units.mk0 2 two_ne_zero) 1),
    two _ _ (by simpa using key 1 (Units.mk0 2 two_ne_zero))⟩

end FurtherNotions.OblomkovRozansky

end
