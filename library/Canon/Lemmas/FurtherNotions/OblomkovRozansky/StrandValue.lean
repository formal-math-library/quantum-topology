/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Twist
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.UnshiftedCrossings
import Canon.Lemmas.FurtherNotions.KnorrerMatrix.AnyValue
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.InclusionValue
import Canon.OblomkovRozansky.KoszulMatrices.StrandCrossing.ReducedCrossing

/-!
# Crossings of two strands among several

A factorization on the reduced space of two strands gives one for `n` strands, through the inclusion
functor and the Knörrer functor.  The crossing of two strands gives the positive crossing, with
another action of the two scalings, and its twist gives the negative crossing.

## Main definitions

* `FurtherNotions.OblomkovRozansky.strandImage`: the factorization for `n` strands.

## Main results

* `FurtherNotions.OblomkovRozansky.nonempty_strandImage_twist`: twists go to twists.
* `FurtherNotions.OblomkovRozansky.nonempty_strandImage_reducedCrossing`: the crossing.
* `FurtherNotions.OblomkovRozansky.nonempty_strandImage_inverse`: its twist.
* `FurtherNotions.OblomkovRozansky.nonempty_strandImage_letter`: the crossing of a letter.
* `FurtherNotions.OblomkovRozansky.nonempty_straightStrands_iso`: the straight strands.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization EquivariantFactorization OblomkovRozansky
open FurtherTheory FurtherNotions.KnorrerMatrix

namespace FurtherNotions.OblomkovRozansky

/-! ### Twists -/

section Twist

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {m ℓ : ℕ} {S : BorelSpace G R₀ m ℓ}
  {F : S.Point → ℂ} (X : MixedFactorization S F)

/-- The twist depends on the character only. -/
theorem characterTwist_eq {χ : EquivGroup G m ℓ →* ℂˣ} (hχ) {ξ : TwistCharacter R₀ m ℓ}
    (h : ∀ g, χ g = ξ.char g) : (characterTwist χ hχ).obj X = X.twist ξ := by
  obtain rfl : χ = ξ.char := MonoidHom.ext h
  rfl

/-- Two twists by characters of the scalings add up. -/
theorem twist_twist (p r p' r' : ℤ) : (X.twist (scalingCharacter _ m ℓ p r)).twist
    (scalingCharacter _ m ℓ p' r') = X.twist (scalingCharacter _ m ℓ (p' + p) (r' + r)) :=
  twist_twist_of_mul X fun g => Units.ext (scalingCharacter_add p' r' p r g).symm

/-- The twist of an isomorphism up to homotopy by a character of the scalings. -/
def _root_.FurtherTheory.twistIso {X Y : MixedFactorization S F} (p r : ℤ)
    (e : (Quotient.functor homotopic).obj X ≅ (Quotient.functor homotopic).obj Y) :
    (Quotient.functor homotopic).obj (X.twist (scalingCharacter _ m ℓ p r)) ≅
      (Quotient.functor homotopic).obj (Y.twist (scalingCharacter _ m ℓ p r)) :=
  (twistHomotopyFunctor _).mapIso e

/-- The shift of the degree is a twist by a character of the scalings. -/
theorem degreeShift_obj (p r : ℤ) :
    (degreeShift p r).obj X = X.twist (scalingCharacter R₀ m ℓ (-p) (-r)) := by
  refine characterTwist_eq X _ fun g => ?_
  show (g.2.2.1 ^ p * g.2.2.2 ^ r)⁻¹ = g.2.2.1 ^ (-p) * g.2.2.2 ^ (-r)
  rw [mul_inv, zpow_neg, zpow_neg]

end Twist

/-! ### The matrix of the crossing of two strands -/

/-- The weight of the generator of the crossing of two strands. -/
def generatorWeight (s : StrongGroup Unit 2 2) : ℂˣ :=
  (crossingCharacter (strongIncl Unit 2 2 s))⁻¹

/-- The inverse of this weight is the character of the crossing. -/
theorem generatorWeight_strongProj (h : EquivGroup Unit 2 2) :
    (generatorWeight (strongProj Unit 2 2 h))⁻¹ = crossingCharacter h := by
  simp only [generatorWeight, inv_inv, crossingCharacter, MonoidHom.mul_apply, MonoidHom.inv_apply,
    MonoidHom.comp_apply, strongProj_strongIncl, copyEntry_strongIncl]
  rfl

/-- The presentation of the crossing of two strands by its matrix. -/
def crossingPresentation : KoszulPresentation (fun _ : Root 2 1 => crossingLeft)
    (fun _ => crossingRight) (weightAction fun _ => generatorWeight) reducedCrossing :=
  .ofDiff (LinearEquiv.refl ℂ _)
    (fun h v => by
      have e : weightAction (fun _ : Root 2 1 => generatorWeight) h = crossingAction h :=
        congrArg (LinearMap.mulLeft ℂ) (funext fun _ =>
          congrArg Units.val (generatorWeight_strongProj h))
      rw [e]
      rfl)
    (fun _ => rfl) (strictKoszul_diff crossingAction_rational _ _ _ _ _)

variable {n : ℕ} (i : Fin (n - 1))

/-- The two strands of a crossing are strands of the braid. -/
theorem strands_le : (i : ℕ) + 2 ≤ n := by
  omega

/-- The two columns of the row of a crossing on the reduced space: the first one at `true`, the
second one at `false`. -/
def ownColumns (s : Bool) : (reducedSpace n).ring :=
  if s then ⟨_, (onSlice_mem (crossingColumn_mem i)).1⟩
  else ⟨_, (onSlice_mem (crossingRow_mem i (crossingRoot i))).1⟩

/-- On the points with a block the first column is that of the crossing of two strands. -/
theorem crossingLeft_blockPoint (z : (blockSpace i 2 n).Point) :
    crossingLeft (blockPoint (strands_le i) z) = (ownColumns i true).1 z.1 := by
  have h : ((blockPoint (strands_le i) z).g.val.det)⁻¹ =
      ((blockPoint (strands_le i) z).g⁻¹).val.det := by
    rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  refine (div_eq_mul_inv _ _).trans (Eq.trans ?_ (onSlice_crossingColumn i z.1).symm)
  rw [h, Matrix.det_fin_two]
  rfl

/-- So is the second column. -/
theorem crossingRight_blockPoint (z : (blockSpace i 2 n).Point) :
    crossingRight (blockPoint (strands_le i) z) = (ownColumns i false).1 z.1 :=
  (onSlice_crossingRow i z.1).symm

/-- The two columns are independent on the points with a block: at the points where
`X = x E_pp`, `g = 1 + E_qp` and `Y = y E_pq` for the strands `p` and `q` they are `y` and `x`. -/
theorem linearIndependent_ownColumns :
    LinearIndependent ℂ fun s (z : (blockSpace i 2 n).Point) => (ownColumns i s).1 z.1 := by
  have hlt := leftStrand_lt_rightStrand i
  generalize hp : leftStrand i = p at hlt
  generalize hq : rightStrand i = q at hlt
  let e : Matrix (Fin n) (Fin n) ℂ := Matrix.single q p 1
  let g : GL (Fin n) ℂ := ⟨1 + e, 1 - e, by simp [e, mul_sub, add_mul, hlt.ne],
    by simp [e, sub_mul, mul_add, hlt.ne]⟩
  have hg : (1 + e).BlockTriangular (blockLabel i 2) := by
    refine blockTriangular_one.add fun j k h => Matrix.single_apply_of_ne _ _ _ _ _ fun e => h.ne ?_
    rw [← e.1, ← e.2, ← hp, ← hq]
    simp [blockLabel, leftStrand, rightStrand]
  let z (x y : ℂ) : (blockSpace i 2 n).Point :=
    ⟨ReducedPoint.mk (Matrix.single p p x) g (Matrix.single p q y)
      (fun j k h => Matrix.single_apply_of_ne _ _ _ _ _ fun e => h.ne (e.2.symm.trans e.1))
      fun j k h => Matrix.single_apply_of_ne _ _ _ _ _ fun e => hlt.not_ge (e.1 ▸ e.2 ▸ h), hg⟩
  have ht x y : (ownColumns i true).1 (z x y).1 = y := by
    refine (onSlice_crossingColumn i (z x y).1).trans ?_
    rw [hp, hq]
    show (1 + e) q p * Matrix.single p q y p q *
      ((1 - e) p p * (1 - e) q q - (1 - e) p q * (1 - e) q p) = y
    simp [e, hlt.ne, hlt.ne']
  have hf x y : (ownColumns i false).1 (z x y).1 = x := by
    refine (onSlice_crossingRow i (z x y).1).trans ?_
    rw [hp, hq]
    show (1 + e) p p * (Matrix.single p p x p p - Matrix.single p p x q q) +
      (1 + e) q p * Matrix.single p p x p q = x
    simp [e, hlt.ne, hlt.ne']
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have h := congrFun hc (z (if s then 0 else 1) (if s then 1 else 0))
  rw [Fintype.sum_bool] at h
  cases s <;> simpa [ht, hf] using h

/-- The inclusion functor takes the crossing of two strands to a factorization with the rows of a
crossing. -/
theorem exists_inclusion_reducedCrossing :
    ∃ (K : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)
      (A B : Root n 1 → ReducedPoint n → ℂ) (w : Root n 1 → StrongGroup Unit n 2 → ℂˣ),
      Nonempty ((inclusionFunctor (strands_le i)).obj ((Quotient.functor _).obj reducedCrossing) ≅
        (Quotient.functor _).obj K) ∧
      Nonempty (KoszulPresentation A B (weightAction w) K) ∧
      ∀ k, if k.row = leftStrand i ∧ k.col = rightStrand i then
        A k = onSlice (crossingColumn i) ∧ B k = onSlice (crossingRow i (crossingRoot i))
      else A k = fun z => z.g.val k.col k.row := by
  obtain ⟨K, A, B, w, e, P, h₁, h₂, h₃⟩ := exists_inclusion_value (strands_le i)
    crossingPresentation (ownColumns i) (fun s => by
      cases s
      · exact ⟨_, hasWeight_onSlice (hasWeight_crossingRow i (crossingRoot i))⟩
      · exact ⟨_, hasWeight_onSlice (hasWeight_crossingColumn i)⟩) (linearIndependent_ownColumns i)
  refine ⟨K, A, B, w, e, P, fun k => ?_⟩
  split_ifs with hk
  · let c : Root 2 1 := ⟨0, 0, 1, zero_lt_one⟩
    obtain rfl : k = blockRoot (strands_le i) c := Root.ext (Subsingleton.elim _ _) hk.1 hk.2
    exact ⟨h₂ true c (crossingLeft_blockPoint i), h₃ false c (crossingRight_blockPoint i)⟩
  · refine h₁ k fun hr => hk ?_
    rw [mem_range_blockRoot] at hr
    have := k.row_lt_col
    exact ⟨Fin.ext (by simp [leftStrand]; omega), Fin.ext (by simp [rightStrand]; omega)⟩

/-! ### Images -/

/-- The factorization for `n` strands that a factorization for two strands gives, placed at the
strands `i` and `i + 1`. -/
abbrev strandImage (K : MixedFactorization (reducedSpace 2) fun z => -reducedPotential 2 z) :
    MixedFactorization (configurationSpace n 2) (potential n) :=
  (degreeShift (n * (n - 1)) 0).obj ((knorrerFunctor n).obj
    ((inclusionFunctor (strands_le i)).obj ((Quotient.functor _).obj K))).as

/-- Twists go to twists. -/
theorem nonempty_strandImage_twist
    (K : MixedFactorization (reducedSpace 2) fun z => -reducedPotential 2 z)
    {χ : EquivGroup Unit 2 2 →* ℂˣ} (hχ)
    {ξ : TwistCharacter (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2}
    (h : ∀ g, ξ.char g = χ (blockHom Unit 2 (strands_le i) (1, g.2))) :
    Nonempty ((homotopyClass n).obj (strandImage i ((characterTwist χ hχ).obj K)) ≅
      (homotopyClass n).obj ((strandImage i K).twist ξ)) := by
  let ψ := χ.comp (blockHom Unit 2 (strands_le i))
  have hψ := comp_blockHom_mem (strands_le i) hχ
  let X := (Quotient.functor homotopic).obj K
  obtain ⟨a⟩ := nonempty_inclusion_twist (strands_le i) hχ (ψ := ψ) hψ (fun _ => rfl) X
  obtain ⟨b⟩ := nonempty_knorrer_twist (χ := ψ) hψ ξ.regular h
    ((inclusionFunctor (strands_le i)).obj X)
  rw [strandImage, strandImage, degreeShift_obj, degreeShift_obj, twist_comm _ _ ξ]
  exact ⟨twistIso _ _ ((knorrerFunctor n).mapIso a ≪≫ b)⟩

/-- Shifts of the degree go to shifts of the degree. -/
theorem nonempty_strandImage_degreeShift
    (K : MixedFactorization (reducedSpace 2) fun z => -reducedPotential 2 z) (p r : ℤ) :
    Nonempty ((homotopyClass n).obj (strandImage i ((degreeShift p r).obj K)) ≅
      (homotopyClass n).obj ((strandImage i K).twist (scalingCharacter _ n 2 (-p) (-r)))) := by
  rw [degreeShift_obj]
  exact nonempty_strandImage_twist i K (scalingCharacter unitFunctions 2 2 (-p) (-r)).regular
    fun _ => rfl

/-- The difference `n - 1` of natural numbers may be taken in the integers when multiplied by `n`.
-/
theorem cast_mul_pred (n : ℕ) : ((n * (n - 1) : ℕ) : ℤ) = n * (n - 1) := by
  cases n <;> simp

/-- The crossing of two strands goes to the positive crossing, with another action of the
scalings. -/
theorem nonempty_strandImage_reducedCrossing :
    Nonempty ((homotopyClass n).obj (strandImage i reducedCrossing) ≅ (homotopyClass n).obj
      ((positiveCrossingFactorization i).twist (scalingCharacter _ n 2 1 1))) := by
  obtain ⟨K, A, B, w, ⟨e⟩, ⟨P⟩, h⟩ := exists_inclusion_reducedCrossing i
  obtain ⟨f⟩ := nonempty_crossing_value_iso i (K := K) (β := B) (w := w) (by
    refine cast (congrArg₂ (fun a b => KoszulPresentation a b (weightAction w) K) ?_ ?_) P <;>
      funext k z <;> have hk := h k <;> split_ifs at hk ⊢
    · exact (congrFun hk.1 z).trans (onSlice_crossingColumn i z)
    · exact congrFun hk z
    · exact (congrFun hk.2 z).trans (onSlice_crossingRow i z)
    · rfl)
  rw [characterTwist_eq (ξ := scalingCharacter _ n 2 (n * (n - 1) + 1) 1) _ _ fun g => by
    rw [scalingCharacter_char, zpow_one, ← cast_mul_pred, ← Nat.cast_succ, zpow_natCast]
    rfl] at f
  have h := twist_twist (positiveCrossingFactorization i) (n * (n - 1) + 1) 1 (-(n * (n - 1))) 0
  rw [neg_add_cancel_left, zero_add] at h
  rw [strandImage, degreeShift_obj, neg_zero, ← h]
  exact ⟨twistIso _ _ ((knorrerFunctor n).mapIso e ≪≫ f)⟩

/-- The twist of the crossing of two strands by `(-χ₁, χ₂)` goes to the negative crossing, with
another action of the scalings. -/
theorem nonempty_strandImage_inverse (hχ) :
    Nonempty ((homotopyClass n).obj (strandImage i ((characterTwist
        ((copyEntry Unit 0 0)⁻¹ * copyEntry Unit 1 1) hχ).obj reducedCrossing)) ≅
      (homotopyClass n).obj
        ((negativeCrossingFactorization i).twist (scalingCharacter _ n 2 1 1))) := by
  let ξ : TwistCharacter (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 := twistCharacter
    ((copyEntry _ 0 (leftStrand i))⁻¹ * copyEntry _ 1 (rightStrand i))
      (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))
  obtain ⟨a⟩ := nonempty_strandImage_twist i reducedCrossing hχ (ξ := ξ) fun g => rfl
  obtain ⟨b⟩ := nonempty_strandImage_reducedCrossing i
  have c := a ≪≫ (twistHomotopyFunctor ξ).mapIso b
  have e : (positiveCrossingFactorization i).twist ξ = negativeCrossingFactorization i := rfl
  rw [← e, ← twist_comm]
  exact ⟨c⟩

/-- For a letter, the crossing of two strands or its twist by `(-χ₁, χ₂)` goes to the factorization
of the letter. -/
theorem nonempty_strandImage_letter (s : Bool) (hχ) :
    Nonempty ((homotopyClass n).obj ((degreeShift (n * (n - 1) + 1) 1).obj ((knorrerFunctor n).obj
        ((inclusionFunctor (strands_le i)).obj ((Quotient.functor _).obj (if s then reducedCrossing
          else (characterTwist ((copyEntry Unit 0 0)⁻¹ * copyEntry Unit 1 1) hχ).obj
            reducedCrossing)))).as) ≅
      (homotopyClass n).obj (letterFactorization (i, s))) := by
  have h (K) (Y : MixedFactorization (configurationSpace n 2) (potential n))
      (e : (homotopyClass n).obj (strandImage i K) ≅
        (homotopyClass n).obj (Y.twist (scalingCharacter _ n 2 1 1))) :
      Nonempty ((homotopyClass n).obj ((degreeShift (n * (n - 1) + 1) 1).obj ((knorrerFunctor n).obj
        ((inclusionFunctor (strands_le i)).obj ((Quotient.functor _).obj K))).as) ≅
          (homotopyClass n).obj Y) := by
    have f := twistIso (-1) (-1) e
    rw [strandImage, degreeShift_obj, twist_twist, twist_twist, ← neg_add, neg_zero, add_zero,
      neg_add_cancel, add_comm 1] at f
    rw [degreeShift_obj]
    exact ⟨f ≪≫ ((homotopyClass n).mapIso (twistZero Y).iso).symm⟩
  cases s with
  | true => exact (nonempty_strandImage_reducedCrossing i).elim (h _ _)
  | false => exact (nonempty_strandImage_inverse i hχ).elim (h _ _)

/-! ### Straight strands -/

/-- The straight strands are the unit of convolution, with another action of the scalings. -/
theorem nonempty_straightStrands_iso (n : ℕ) :
    Nonempty ((homotopyClass n).obj (straightStrands n) ≅ (homotopyClass n).obj
      ((unitMatrixFactorization n).twist (scalingCharacter _ n 2 (n * (n - 1)) 0))) := by
  obtain ⟨K, A, B, w, ⟨e⟩, ⟨P⟩, h, -⟩ := exists_inclusion_value (n := n) (a := 0) n.zero_le
    noStrandsPresentation (κ := Empty) isEmptyElim isEmptyElim linearIndependent_empty_type
  obtain rfl : A = fun k z => z.g.val k.col k.row := funext fun k => h k fun ⟨k, _⟩ => isEmptyElim k
  obtain ⟨f⟩ := nonempty_unit_value_iso P
  rw [characterTwist_eq (ξ := scalingCharacter _ n 2 (n * (n - 1)) 0) _ _ fun g => by
    rw [scalingCharacter_char, zpow_zero, mul_one, ← cast_mul_pred, zpow_natCast]
    rfl] at f
  obtain ⟨u⟩ := nonempty_inclusion_noStrands n
  exact ⟨(knorrerFunctor n).mapIso (u.symm ≪≫ e) ≪≫ f⟩

end FurtherNotions.OblomkovRozansky

end
