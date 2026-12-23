/-
Cocycles on which the Hermitian cup product is positive.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Handle
import Canon.Lemmas.FurtherProofs.LaszloCone.ComplexForm

/-!
# Positive cocycles

The cup product of the adjoint of a cocycle with the cocycle, times `i`, is a Hermitian form.  For a
projection `P` that commutes with the tuple we look for cocycles that map the range of `P` to its
complement and on which the form is positive.  The matrices that commute with the tuple give such
cocycles.  If there are none but zero, a cocycle that moves a single handle is either positive or
close to a positive one.

## Main definitions

* `LaszloCone.leftValue`: the left translated values of a velocity.
* `LaszloCone.twinVelocity`: the velocity with the matrices `φ i` and `-i φ i` at handle `i`.

## Main results

* `LaszloCone.cup_eq_sum`: the cup product of a cocycle that keeps every commutator.
* `LaszloCone.exists_positive_cocycle`: there is a positive cocycle.
* `LaszloCone.exists_positive_cocycles`: there are more of them than matrices that commute with the
  tuple and map the range of `P` to its complement.
-/

open Matrix FlatConnection FurtherTheory.Faithful Goldman Module
open scoped ComplexOrder RealInnerProductSpace commutatorElement

noncomputable section

namespace LaszloCone

variable {g n : ℕ} {a : Tuple g n} {u v : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}

/-! ### Velocities that keep every commutator -/

variable (a u) in
/-- The left translated values of a velocity at the words. -/
def leftValue (w : FreeGroup (Fin g × Fin 2)) : Matrix (Fin n) (Fin n) ℂ :=
  leftTranslated (wordAd a) (freeCocycle a u) w

/-- The left translated value at a product. -/
theorem leftValue_mul (x y : FreeGroup (Fin g × Fin 2)) :
    leftValue a u (x * y) = wordAd a y⁻¹ (leftValue a u x) + leftValue a u y :=
  leftTranslated_mul (freeCocycle_mul u) x y

/-- The left translated value vanishes where the value does. -/
theorem leftValue_eq_zero_iff {w : FreeGroup (Fin g × Fin 2)} :
    leftValue a u w = 0 ↔ freeCocycle a u w = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [leftValue, leftTranslated, h, map_zero]⟩
  have := congrArg (wordAd a w) h
  simpa [leftValue, leftTranslated] using this

/-- The velocity keeps the commutator of two words that it moves alike in both orders. -/
theorem freeCocycle_commutator_eq_zero {x y : FreeGroup (Fin g × Fin 2)}
    (h : leftValue a u (x * y) = leftValue a u (y * x)) : freeCocycle a u ⁅x, y⁆ = 0 := by
  rw [← leftValue_eq_zero_iff]
  have h1 := leftValue_mul (a := a) (u := u) ⁅x, y⁆ (y * x)
  rw [show ⁅x, y⁆ * (y * x) = x * y by simp [commutatorElement_def, mul_assoc], h,
    right_eq_add] at h1
  have := congrArg (wordAd a (y * x)) h1
  simpa [← Module.End.mul_apply, ← map_mul] using this

section Handles

variable (hu : ∀ i : Fin g, freeCocycle a u ⁅handleA i, handleB i⁆ = 0)
include hu

/-- A velocity that keeps every commutator keeps their products. -/
theorem freeCocycle_commutatorPrefix_eq_zero {k : ℕ} (hk : k ≤ g) :
    freeCocycle a u (commutatorPrefix handleA handleB k) = 0 := by
  induction k with
  | zero => rw [commutatorPrefix_zero, cocycle_one (freeCocycle_mul u)]
  | succ k ih =>
    rw [commutatorPrefix_succ handleA handleB ⟨k, hk⟩, freeCocycle_mul, ih (Nat.le_of_succ_le hk),
      hu, map_zero, add_zero]

/-- A velocity that keeps every commutator is a cocycle. -/
theorem mem_cocycles_of_commutators : u ∈ cocycles a := by
  rw [mem_cocycles, ← handleWord_self, mk_handleWord le_rfl]
  exact freeCocycle_commutatorPrefix_eq_zero hu le_rfl

/-- The cup product of a velocity that keeps every commutator. -/
theorem cup_eq_sum : cup a u v = ∑ i, (traceForm n (leftValue a u (handleA i)) (v (i, 1)) -
    traceForm n (leftValue a u (handleB i)) (v (i, 0))) := by
  rw [cup_apply, handleSum_cup traceForm_wordAd (freeCocycle_mul u) (freeCocycle_mul v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 := leftValue_eq_zero_iff.2 (freeCocycle_commutatorPrefix_eq_zero hu i.2.le)
  have h1 : ∀ x, leftValue a u (commutatorPrefix handleA handleB i * x) = leftValue a u x :=
    fun x => by rw [leftValue_mul, h0, map_zero, zero_add]
  have h2 : leftValue a u (handleA i * handleB i * (handleA i)⁻¹) = leftValue a u (handleB i) := by
    rw [show handleA i * handleB i * (handleA i)⁻¹ = ⁅handleA i, handleB i⁆ * handleB i by
      simp [commutatorElement_def], leftValue_mul, leftValue_eq_zero_iff.2 (hu i), map_zero,
      zero_add]
  change traceForm n (leftValue a u _ - leftValue a u _) (freeCocycle a v (FreeGroup.of (i, 0))) +
    traceForm n (leftValue a u _ - leftValue a u _) (freeCocycle a v (FreeGroup.of (i, 1))) = _
  rw [h1, h1, h1, h0, h2, leftValue_eq_zero_iff.2 (hu i), freeCocycle_of, freeCocycle_of, zero_sub,
    sub_zero, map_neg, LinearMap.neg_apply]
  ring

end Handles

/-! ### Velocities fixed by their handles -/

/-- The left translated values of the adjoint velocity. -/
theorem leftValue_star (w : FreeGroup (Fin g × Fin 2)) :
    leftValue a (fun x => star (u x)) w = star (leftValue a u w) := by
  rw [leftValue, leftTranslated, freeCocycle_star, wordAd_star]
  rfl

/-- The left translated values at the generators. -/
theorem leftValue_of (x : Fin g × Fin 2) :
    leftValue a u (FreeGroup.of x) = wordAd a (FreeGroup.of x)⁻¹ (u x) := by
  rw [leftValue, leftTranslated, freeCocycle_of]

/-- The velocity with the matrix `φ i` at the first generator of a handle and `-i φ i` at the
second one. -/
def twinVelocity :
    (Fin g → Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ] Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.pi fun s => (if s.2 = 0 then 1 else -Complex.I) • LinearMap.proj s.1

/-- **Matrices fixed by the handles give positive cocycles.** -/
theorem twinVelocity_spec {φ : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i k, wordAd a (FreeGroup.of (i, k)) (φ i) = φ i) : twinVelocity φ ∈ cocycles a ∧
      (φ ≠ 0 → 0 <
        (Complex.I * cup a (fun x => star (twinVelocity φ x)) (twinVelocity φ)).re) := by
  have h' : ∀ i k, wordAd a (FreeGroup.of (i, k))⁻¹ (φ i) = φ i := fun i k => by
    conv_lhs => rw [← h i k]
    simp
  have h0 : ∀ i, leftValue a (twinVelocity φ) (handleA i) = φ i := fun i => by
    rw [handleA, leftValue_of]
    simp [twinVelocity, h']
  have h1 : ∀ i, leftValue a (twinVelocity φ) (handleB i) = -Complex.I • φ i := fun i => by
    rw [handleB, leftValue_of]
    simp [twinVelocity, h']
  have hu : ∀ i, freeCocycle a (twinVelocity φ) ⁅handleA i, handleB i⁆ = 0 := fun i => by
    refine freeCocycle_commutator_eq_zero ?_
    rw [leftValue_mul, leftValue_mul, h0, h1]
    simp [handleA, handleB, h', add_comm]
  refine ⟨mem_cocycles_of_commutators hu, fun hφ => ?_⟩
  have hc : Complex.I * cup a (fun x => star (twinVelocity φ x)) (twinVelocity φ) =
      2 * ∑ i, Matrix.trace (star (φ i) * φ i) := by
    rw [cup_eq_sum fun i => by rw [freeCocycle_star, hu, star_zero], Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [leftValue_star, leftValue_star, h0, h1, traceForm_apply, traceForm_apply]
    simp [twinVelocity]
    linear_combination (-2 * Matrix.trace (star (φ i) * φ i)) * Complex.I_mul_I
  have hn : ∀ i, 0 ≤ Matrix.trace (star (φ i) * φ i) := fun i =>
    (posSemidef_conjTranspose_mul_self (φ i)).trace_nonneg
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hφ
  rw [hc]
  exact (Complex.pos_iff.1 (mul_pos two_pos (Finset.sum_pos' (fun i _ => hn i)
    ⟨i, Finset.mem_univ i, (hn i).lt_of_ne fun h =>
      hi (trace_conjTranspose_mul_self_eq_zero_iff.1 h.symm)⟩))).1

/-! ### Velocities of one handle -/

variable {P : Matrix (Fin n) (Fin n) ℂ}

/-- The inner product of the matrices that map the range of `P` to its complement. -/
@[reducible] def cornerCore (P : Matrix (Fin n) (Fin n) ℂ) :
    InnerProductSpace.Core ℝ (lowerPart (∅ : Set (Matrix (Fin n) (Fin n) ℂ)) P) where
  inner X Y := (Matrix.trace (star X.1 * Y.1)).re
  conj_inner_symm X Y := by
    rw [← star_star X.1, ← star_mul, star_star, star_eq_conjTranspose, trace_conjTranspose]
    simp
  re_inner_nonneg X := (Complex.nonneg_iff.1 (posSemidef_conjTranspose_mul_self X.1).trace_nonneg).1
  add_left X Y Z := by simp [add_mul]
  smul_left X Y r := by simp
  definite X h := by
    have h1 := Complex.nonneg_iff.1 (posSemidef_conjTranspose_mul_self X.1).trace_nonneg
    exact Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext h h1.2.symm))

/-- The conjugations preserve the matrices that map the range of `P` to its complement. -/
theorem wordAd_mem_lowerPart (hPa : P ∈ Subalgebra.centralizer ℂ (letters a))
    (w : FreeGroup (Fin g × Fin 2)) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lowerPart ∅ P) :
    wordAd a w X ∈ lowerPart ∅ P :=
  ⟨fun _ h => h.elim, by rw [← wordAd_sandwich (sub_mem (one_mem _) hPa) hPa, hX.2]⟩

/-- There are such matrices other than zero. -/
theorem exists_mem_lowerPart (hP : IsStarProjection P) (h0 : P ≠ 0) (h1 : P ≠ 1) :
    ∃ X ∈ lowerPart (∅ : Set (Matrix (Fin n) (Fin n) ℂ)) P, X ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, (1 - P) *ᵥ v ≠ 0 := by
    by_contra! h
    exact h1 (sub_eq_zero.1 (ext_of_mulVec_single fun i => by rw [h, zero_mulVec])).symm
  obtain ⟨w, hw⟩ : ∃ w, w ᵥ* P ≠ 0 := by
    by_contra! h
    exact h0 (ext_of_single_vecMul fun i => by rw [h, vecMul_zero])
  refine ⟨vecMulVec ((1 - P) *ᵥ v) (w ᵥ* P), ⟨fun _ h => h.elim, ?_⟩, vecMulVec_ne_zero hv hw⟩
  rw [mul_vecMulVec, vecMulVec_mul, mulVec_mulVec, vecMul_vecMul, hP.one_sub.isIdempotentElem.eq,
    hP.isIdempotentElem.eq]

/-- **A velocity of one handle on which the form is not negative.** -/
theorem exists_handle_velocity (hP : IsStarProjection P)
    (hPa : P ∈ Subalgebra.centralizer ℂ (letters a)) (h0 : P ≠ 0) (h1 : P ≠ 1) (i : Fin g) :
    ∃ u ∈ cocycles a, u ≠ 0 ∧ sandwich (1 - P) P u = u ∧ (∀ j ≠ i, ∀ k, u (j, k) = 0) ∧
      0 ≤ (Complex.I * cup a (fun x => star (u x)) u).re := by
  let W := lowerPart (∅ : Set (Matrix (Fin n) (Fin n) ℂ)) P
  let _ : NormedAddCommGroup W := (cornerCore P).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ W := InnerProductSpace.ofCore _
  have hin : ∀ X Y : W, ⟪X, Y⟫ = (Matrix.trace (star X.1 * Y.1)).re := fun _ _ => rfl
  let J : W →ₗ[ℝ] W := (Complex.I • (LinearMap.id : W →ₗ[ℂ] W)).restrictScalars ℝ
  let r : FreeGroup (Fin g × Fin 2) → W →ₗ[ℝ] W := fun w =>
    ((wordAd a w).restrict fun X => wordAd_mem_lowerPart hPa w).restrictScalars ℝ
  have hr : ∀ w, Relator.IsUnitary J (r w) := fun w => by
    refine ⟨fun X Y => ?_, fun X => Subtype.ext (map_smul (wordAd a w) Complex.I X.1).symm⟩
    have h := traceForm_wordAd (a := a) w (star X.1) Y.1
    rw [wordAd_star] at h
    exact congrArg Complex.re h
  have hJ : ∀ X Y : W, ⟪J X, Y⟫ = -⟪X, J Y⟫ := fun X Y => by
    rw [hin, hin]
    simp [J]
  have : Nontrivial W := by
    obtain ⟨X, hX, hX0⟩ := exists_mem_lowerPart hP h0 h1
    exact ⟨⟨X, hX⟩, 0, fun h => hX0 (congrArg Subtype.val h)⟩
  obtain ⟨⟨x, y⟩, hxy, hd, hf⟩ := Relator.exists_handle_pair hJ (hr (handleA i)⁻¹)
    (hr (handleB i)⁻¹)
  let u : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ := fun s =>
    if s.1 = i then if s.2 = 0 then r (handleA i) x else r (handleB i) y else 0
  have hA : ∀ j, leftValue a u (handleA j) = if j = i then x.1 else 0 := fun j => by
    rw [handleA, leftValue_of]
    rcases eq_or_ne j i with rfl | h
    · simp [u, r, handleA]
    · simp [u, h]
  have hB : ∀ j, leftValue a u (handleB j) = if j = i then y.1 else 0 := fun j => by
    rw [handleB, leftValue_of]
    rcases eq_or_ne j i with rfl | h
    · simp [u, r, handleB]
    · simp [u, h]
  have hd' : r (handleB i)⁻¹ x + y = r (handleA i)⁻¹ y + x := by
    rw [Relator.defect] at hd
    exact (sub_eq_zero.1 ((sub_sub _ _ _).symm.trans hd)).trans (add_comm _ _)
  have hu : ∀ j, freeCocycle a u ⁅handleA j, handleB j⁆ = 0 := fun j => by
    refine freeCocycle_commutator_eq_zero ?_
    rw [leftValue_mul, leftValue_mul, hA, hB]
    rcases eq_or_ne j i with rfl | h
    · rw [if_pos rfl, if_pos rfl]
      exact congrArg Subtype.val hd'
    · simp [h]
  have hx : u (i, 0) = r (handleA i) x := by simp [u]
  have hy : u (i, 1) = r (handleB i) y := by simp [u]
  refine ⟨u, mem_cocycles_of_commutators hu, fun h => hxy ?_, funext fun s => ?_,
    fun j hj k => if_neg hj, ?_⟩
  · have h0 : ∀ w, leftValue a u w = 0 := fun w => by simp [h, leftValue, leftTranslated]
    have h1 := hA i
    have h2 := hB i
    rw [h0, if_pos rfl] at h1 h2
    exact Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm)
  · rw [sandwich_apply]
    simp only [u]
    split_ifs
    exacts [(r (handleA i) x).2.2, (r (handleB i) y).2.2, by simp]
  · have hc : cup a (fun x => star (u x)) u = Matrix.trace (star x.1 * (r (handleB i) y).1) -
        Matrix.trace (star y.1 * (r (handleA i) x).1) := by
      rw [cup_eq_sum fun i => by rw [freeCocycle_star, hu, star_zero], Finset.sum_eq_single i
        (fun j _ hj => by simp [u, hj]) fun h => absurd (Finset.mem_univ i) h, leftValue_star,
        leftValue_star, hA, hB, if_pos rfl, if_pos rfl, hx, hy]
      rfl
    have hc' : (Complex.I * cup a (fun x => star (u x)) u).re =
        ⟪x, J (r (handleB i) y)⟫ - ⟪y, J (r (handleA i) x)⟫ := by
      rw [hc, hin, hin]
      simp [J]
      ring
    have hinv : ∀ w X, r w⁻¹ (r w X) = X := fun w X => Subtype.ext (by simp [r])
    have hJc : ∀ X Y : W, ⟪X, J Y⟫ = -⟪Y, J X⟫ := fun X Y => by rw [real_inner_comm, hJ]
    have hJ0 : ∀ X : W, ⟪X, J X⟫ = 0 := fun X => by linarith [hJc X X]
    rw [hc', ← (hr (handleB i)⁻¹).inner x, ← (hr (handleA i)⁻¹).inner y, ← (hr _).comm,
      ← (hr _).comm, hinv, hinv]
    simp only [Relator.handleForm, hd', add_sub_cancel_right, map_add, inner_add_right,
      inner_neg_left, hJ0] at hf
    linarith [hJc y (r (handleB i)⁻¹ x), hJc x (r (handleA i)⁻¹ y)]

/-! ### The radical -/

/-- **A cocycle on which a form without positive values is not negative is in the radical.** -/
theorem cup_eq_zero_of_nonneg {S : Submodule ℂ (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ)}
    (hS : S ≤ cocycles a) (h : ∀ w ∈ S, (Complex.I * cup a (fun x => star (w x)) w).re ≤ 0)
    (hu : u ∈ S) (h0 : 0 ≤ (Complex.I * cup a (fun x => star (u x)) u).re) (hv : v ∈ S) :
    cup a (fun x => star (u x)) v = 0 := by
  have key : ∀ v ∈ S, (Complex.I * cup a (fun x => star (u x)) v).re = 0 := fun v hv => by
    have hs : (Complex.I * cup a (fun x => star (v x)) u).re =
        (Complex.I * cup a (fun x => star (u x)) v).re := by
      have h1 := cup_star (a := a) (u := fun x => star (u x)) (v := v)
      simp only [star_star] at h1
      rw [cup_swap (hS hu), h1]
      simp
    have hq : ∀ t : ℝ, 0 ≤ -(Complex.I * cup a (fun x => star (v x)) v).re * (t * t) +
        -(2 * (Complex.I * cup a (fun x => star (u x)) v).re) * t +
          -(Complex.I * cup a (fun x => star (u x)) u).re := fun t => by
      have h2 := h _ (S.add_mem hu (S.smul_mem (t : ℂ) hv))
      have e : (fun x => star ((u + (t : ℂ) • v) x)) =
          (fun x => star (u x)) + (t : ℂ) • fun x => star (v x) := by
        ext
        simp
      rw [e] at h2
      simp at h2 hs ⊢
      rw [hs] at h2
      linarith
    have h3 := discrim_le_zero hq
    have h4 := h u hu
    rw [discrim, h4.antisymm h0] at h3
    nlinarith
  have h1 := key v hv
  have h2 := key _ (S.smul_mem Complex.I hv)
  rw [map_smul] at h2
  refine Complex.ext ?_ ?_
  · simpa using h2
  · simpa using h1

/-- The velocity of matrices that map the range of `P` to its complement. -/
theorem sandwich_twinVelocity {φ : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i, (1 - P) * φ i * P = φ i) :
    sandwich (1 - P) P (twinVelocity φ) = twinVelocity φ := funext fun s => by
  rw [sandwich_apply]
  simp only [twinVelocity, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    mul_smul_comm, smul_mul_assoc, h]

/-- **There is a positive cocycle.** -/
theorem exists_positive_cocycle (hg : 2 ≤ g) (hP : IsStarProjection P)
    (hPa : P ∈ Subalgebra.centralizer ℂ (letters a)) (h0 : P ≠ 0) (h1 : P ≠ 1) :
    ∃ u ∈ cocycles a, sandwich (1 - P) P u = u ∧
      0 < (Complex.I * cup a (fun x => star (u x)) u).re := by
  by_contra! h
  have hP1 := hP.one_sub.isIdempotentElem.eq
  have hP2 := hP.isIdempotentElem.eq
  have hQa : 1 - P ∈ Subalgebra.centralizer ℂ (letters a) := sub_mem (one_mem _) hPa
  obtain ⟨u, hu, hu0, hs, hui, hc⟩ := exists_handle_velocity (a := a) hP hPa h0 h1 ⟨1, hg⟩
  have hs' : sandwich P (1 - P) (fun x => star (u x)) = fun x => star (u x) := funext fun x => by
    conv_rhs => rw [← hs]
    rw [sandwich_apply, sandwich_apply, star_mul, star_mul, hP.isSelfAdjoint.star_eq,
      hP.one_sub.isSelfAdjoint.star_eq, mul_assoc]
  obtain ⟨Z, hZ⟩ := exists_coboundary_of_cup (u := fun x => star (u x)) fun v hv => by
    rw [← hs', cup_sandwich hPa hQa]
    refine cup_eq_zero_of_nonneg (S := cocycles a ⊓ LinearMap.eqLocus (sandwich (1 - P) P)
      LinearMap.id) inf_le_left (fun w hw => h w hw.1 hw.2) ⟨hu, hs⟩ hc
      ⟨sandwich_mem_cocycles hQa hPa hv, funext fun x => ?_⟩
    show (1 - P) * ((1 - P) * v x * P) * P = (1 - P) * v x * P
    rw [mul_assoc, mul_assoc _ P, hP2, ← mul_assoc, ← mul_assoc, hP1]
  set Y := P * Z * (1 - P) with hY
  have hu' : ∀ x, star (u x) = Y - wordAd a (FreeGroup.of x) Y := fun x => by
    rw [← congrFun hs' x, sandwich_apply, congrFun hZ x, mul_sub P, sub_mul (P * Z), hY,
      wordAd_sandwich hPa hQa]
  let φ : Fin g → Matrix (Fin n) (Fin n) ℂ := Pi.single ⟨0, by omega⟩ (star Y)
  have hφ : ∀ i, φ i = 0 ∨ i = ⟨0, by omega⟩ ∧ φ i = star Y := fun i => by
    rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hi
    · exact .inr ⟨rfl, Pi.single_eq_same _ _⟩
    · exact .inl (Pi.single_eq_of_ne hi _)
  obtain ⟨h2, h3⟩ := twinVelocity_spec (a := a) (φ := φ) fun i k => by
    rcases hφ i with h4 | ⟨rfl, h4⟩
    · rw [h4, map_zero]
    · have h5 := hu' (⟨0, by omega⟩, k)
      rw [hui _ (by simp) k, star_zero] at h5
      rw [h4, wordAd_star, ← sub_eq_zero.1 h5.symm]
  refine (h _ h2 (sandwich_twinVelocity fun i => ?_)).not_gt (h3 fun h4 => hu0 (funext fun x => ?_))
  · rcases hφ i with h4 | ⟨-, h4⟩
    · rw [h4, mul_zero, zero_mul]
    · have h5 : star Y = (1 - P) * star Z * P := by
        rw [hY, star_mul, star_mul, hP.isSelfAdjoint.star_eq, hP.one_sub.isSelfAdjoint.star_eq,
          mul_assoc]
      rw [h4, h5, mul_assoc, mul_assoc _ P, hP2, ← mul_assoc, ← mul_assoc, hP1]
  · have h5 : star Y = 0 := Pi.single_eq_zero_iff.1 h4
    have h6 := hu' x
    rw [star_eq_zero.1 h5, map_zero, sub_zero] at h6
    exact star_eq_zero.1 h6

/-- **Enough positive cocycles.** -/
theorem exists_positive_cocycles (hg : 2 ≤ g) (hP : IsStarProjection P)
    (hPa : P ∈ Subalgebra.centralizer ℂ (letters a)) (h0 : P ≠ 0) (h1 : P ≠ 1) :
    ∃ U : Submodule ℂ (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ), U ≤ cocycles a ∧
      (∀ u ∈ U, sandwich (1 - P) P u = u) ∧
      (∀ u ∈ U, u ≠ 0 → 0 < (Complex.I * cup a (fun x => star (u x)) u).re) ∧
      finrank ℂ (lowerPart (letters a) P) < finrank ℂ U := by
  by_cases hl : lowerPart (letters a) P = ⊥
  · -- a single positive cocycle is enough
    obtain ⟨u, hu, hs, hc⟩ := exists_positive_cocycle (a := a) hg hP hPa h0 h1
    have hu0 : u ≠ 0 := fun h => by simp [h] at hc
    refine ⟨Submodule.span ℂ {u}, (Submodule.span_singleton_le_iff_mem _ _).2 hu, fun v hv => ?_,
      fun v hv hv0 => ?_, by rw [hl, finrank_bot, finrank_span_singleton hu0]; exact one_pos⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [map_smul, hs]
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      have e : (fun x => star ((c • u) x)) = star c • fun x => star (u x) := by
        ext
        simp
      have hc0 : 0 < Complex.normSq c := Complex.normSq_pos.2 fun h => hv0 (by rw [h, zero_smul])
      have e' : Complex.I * cup a (fun x => star ((c • u) x)) (c • u) =
          (Complex.normSq c : ℂ) * (Complex.I * cup a (fun x => star (u x)) u) := by
        rw [e, ← Complex.mul_conj]
        simp
        ring
      rw [e', Complex.re_ofReal_mul]
      exact mul_pos hc0 hc
  · let Φ : (Fin g → lowerPart (letters a) P) →ₗ[ℂ] Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
      twinVelocity ∘ₗ LinearMap.pi fun i => (lowerPart (letters a) P).subtype ∘ₗ LinearMap.proj i
    have hΦ : Function.Injective Φ := fun φ ψ h => funext fun i => Subtype.ext (by
      simpa [Φ, twinVelocity] using congrFun h (i, 0))
    have hfix : ∀ (φ : Fin g → lowerPart (letters a) P) i k,
        wordAd a (FreeGroup.of (i, k)) (φ i).1 = (φ i).1 := fun φ i k => by
      rw [wordAd_apply, (commute_lift (φ i).2.1 _).eq, mul_assoc, su_mul_star, mul_one]
    refine ⟨LinearMap.range Φ, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨φ, rfl⟩
      exact (twinVelocity_spec (hfix φ)).1
    · rintro _ ⟨φ, rfl⟩
      exact sandwich_twinVelocity fun i => (φ i).2.2
    · rintro _ ⟨φ, rfl⟩ h
      exact (twinVelocity_spec (hfix φ)).2 fun h' =>
        h ((congrArg twinVelocity h').trans (map_zero _))
    · rw [LinearMap.finrank_range_of_inj hΦ, finrank_pi_fintype]
      have := Submodule.nontrivial_iff_ne_bot.2 hl
      simpa using lt_mul_of_one_lt_left (finrank_pos (R := ℂ) (M := lowerPart (letters a) P)) hg

end LaszloCone

end
