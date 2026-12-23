/-
The induction on linking matrices for systems of framed states.
-/
import Canon.Lemmas.HenningsSmall.Difference
import Canon.Lemmas.HenningsSmall.QuadraticValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Int.Basic

/-!
# Values of framed states as multiples of the determinant

A system of states has, for each state `W`, a symmetric integer matrix `B W` and values
`val W g` at the changes `g` of framings, affine in every framing on the classes modulo `ℓ`.  A
component that is linked with no other one multiplies the difference by its framing, and the system
has handle slides and insertions of `ℓ s` full twists that depend polynomially on `s`.  Then

`ℓ ^ n val W g = det (B W + diag g) Δ (val W) g`,

`Δ` being the iterated difference with the step `ℓ` in all `n` framings.  The proof is an induction
on the number of components that are linked with others: the rows of a linking matrix are emptied
by slides and twists, after slides have made a diagonal entry have the greatest common divisor of
all entries with `ℓ`.

## Main definitions

* `HenningsSmall.DetSystem`: the system.

## Main results

* `HenningsSmall.DetSystem.det_identity`: the identity.
-/

open Finset Matrix Polynomial

namespace HenningsSmall

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entries of a congruence by a transvection. -/
theorem transvection_congr_apply {i j : ι} (M : Matrix ι ι ℤ) (a b : ι) :
    (Matrix.transvection i j (1 : ℤ) * M * (Matrix.transvection i j (1 : ℤ))ᵀ) a b =
      M a b + (if a = i then M j b else 0) +
        (if b = i then M a j + (if a = i then M j j else 0) else 0) := by
  have hT : ∀ (N : Matrix ι ι ℤ) (a b : ι),
      (Matrix.transvection i j (1 : ℤ) * N) a b = N a b + (if a = i then N j b else 0) := by
    intro N a b
    split_ifs with h
    · subst h; simp
    · simp [h]
  have hTt : (Matrix.transvection i j (1 : ℤ))ᵀ = Matrix.transvection j i 1 := by
    simp [Matrix.transvection]
  rw [hTt]
  by_cases hb : b = i
  · subst hb
    rw [Matrix.mul_transvection_apply_same, hT, hT, one_mul, if_pos rfl]
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hb, hT, if_neg hb, add_zero]

/-- A diagonal change that is zero at the pivot commutes with a congruence by a transvection. -/
theorem transvection_congr_add_diagonal {i j : ι} (M : Matrix ι ι ℤ) {u : ι → ℤ} (hu : u j = 0) :
    Matrix.transvection i j 1 * (M + Matrix.diagonal u) * (Matrix.transvection i j 1)ᵀ =
      Matrix.transvection i j 1 * M * (Matrix.transvection i j 1)ᵀ + Matrix.diagonal u := by
  have hrow : ∀ b, Matrix.diagonal u j b = 0 := fun b => by
    rcases eq_or_ne j b with rfl | h <;> simp [*]
  have hcol : ∀ a, Matrix.diagonal u a j = 0 := fun a => by
    rcases eq_or_ne a j with rfl | h <;> simp [*]
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.add_apply, transvection_congr_apply, hrow, hcol, add_zero]
  ring

omit [Fintype ι] in
/-- The diagonal entry at the pivot, moved into a single entry. -/
theorem add_diagonal_eq_single_add {j : ι} (M : Matrix ι ι ℤ) (g : ι → ℤ) :
    M + Matrix.diagonal g =
      M + Matrix.single j j (g j) + Matrix.diagonal (Function.update g j 0) := by
  refine Matrix.ext fun a b => ?_
  rcases eq_or_ne a b with rfl | h
  · rcases eq_or_ne a j with rfl | ha
    · simp
    · simp [ha, Ne.symm ha]
  · simp [h, Matrix.single_apply]
    exact fun e e' => absurd (e.symm.trans e') h

/-- The value of a form after a congruence by a transvection. -/
theorem formValue_transvection_congr {i j : ι} (M : Matrix ι ι ℤ) (x y : ι → ℕ)
    (hy : ∀ c, x c = y c + if c = j then y i else 0) :
    formValue (Matrix.transvection i j 1 * M * (Matrix.transvection i j 1)ᵀ) y = formValue M x := by
  have hx : (Matrix.transvection i j (1 : ℤ))ᵀ *ᵥ (fun c => (y c : ℤ)) = fun c => (x c : ℤ) := by
    rw [show (Matrix.transvection i j (1 : ℤ))ᵀ = 1 + Matrix.single j i 1 by
      simp [Matrix.transvection], Matrix.add_mulVec, Matrix.one_mulVec]
    funext c
    rw [hy c]
    rcases eq_or_ne c j with rfl | h
    · simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
    · simp [Matrix.mulVec, dotProduct, h, h.symm]
  rw [formValue, formValue, ← Matrix.mulVec_mulVec, hx, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec, ← Matrix.mulVec_transpose, hx]

/-- A system of states with framings, closed under slides and twists. -/
structure DetSystem (k : Type*) [Field k] (ι : Type*) [Fintype ι] [DecidableEq ι] (ℓ : ℕ)
    (α : Type*) where
  /-- The linking matrix of a state. -/
  B : α → Matrix ι ι ℤ
  /-- The value of a state at changes of the framings. -/
  val : α → (ι → ℤ) → k
  isSymm : ∀ W, (B W).IsSymm
  affine : ∀ W, IsAffineStep (ℓ : ℤ) (val W)
  key : ∀ W c g, (∀ d, d ≠ c → B W c d = 0) →
    (ℓ : k) * val W g =
      ((B W c c + g c : ℤ) : k) * (val W (g + Pi.single c (ℓ : ℤ)) - val W g)
  slide : ∀ W i j, i ≠ j → ∀ σ : ℤ, ∃ W',
    B W' = Matrix.transvection i j 1 * (B W + Matrix.single j j σ) *
      (Matrix.transvection i j 1)ᵀ ∧
    ∀ h : ι → ℤ, h j = 0 → val W' h = val W (h + Pi.single j σ)
  twist : ∀ W i j, i ≠ j → ∃ Ws : ℕ → α,
    (∀ s : ℕ, B (Ws s) = B W + ((ℓ : ℤ) * s) • (Matrix.single i j 1 + Matrix.single j i 1)) ∧
    ∀ g, val (Ws 0) g = val W g ∧ ∃ P : k[X], ∀ s : ℕ, val (Ws s) g = P.eval (s : k)

namespace DetSystem

variable {k : Type*} [Field k] {ℓ : ℕ} {α : Type*} (D : DetSystem k ι ℓ α)

/-- The identity at a state and framings. -/
def Identity (W : α) (g : ι → ℤ) : Prop :=
  (ℓ : k) ^ Fintype.card ι * D.val W g =
    minorDet k (D.B W) ∅ g * diffSet (ℓ : ℤ) univ (D.val W) g

/-- The identity with the framing of one component left out of the differences. -/
def PivotIdentity (j : ι) (W : α) (g : ι → ℤ) : Prop :=
  (ℓ : k) ^ (univ.erase j).card * ((D.B W j j + g j : ℤ) : k) * D.val W g =
    minorDet k (D.B W) ∅ g * diffSet (ℓ : ℤ) (univ.erase j) (D.val W) g

/-- Only components in `A` are linked with others. -/
def Supported (A : Finset ι) (W : α) : Prop := ∀ c ∉ A, ∀ d, d ≠ c → D.B W c d = 0

omit [Fintype ι] in
/-- Steps at other components do not change the diagonal entry. -/
theorem stepVec_apply_of_notMem {S : Finset ι} {j : ι} (hj : j ∉ S) (g : ι → ℤ) :
    (g + stepVec (ℓ : ℤ) S) j = g j := by simp [stepVec, hj]

/-- With no component linked with another one the identity is the iterated key. -/
theorem identity_of_supported_empty {W : α} (hW : D.Supported ∅ W) (g : ι → ℤ) :
    D.Identity W g := by
  have main : ∀ R : Finset ι, ∀ h, (ℓ : k) ^ R.card * D.val W h =
      (∏ c ∈ R, ((D.B W c c + h c : ℤ) : k)) * diffSet (ℓ : ℤ) R (D.val W) h := by
    intro R
    induction R using Finset.induction with
    | empty => simp
    | @insert c R hc ih =>
      intro h
      have hkey : ∀ g', (ℓ : k) * D.val W g' =
          ((D.B W c c + g' c : ℤ) : k) * diffOne (ℓ : ℤ) c (D.val W) g' := fun g' =>
        D.key W c g' (hW c (notMem_empty c))
      have hR : (ℓ : k) * diffSet (ℓ : ℤ) R (D.val W) h =
          ((D.B W c c + h c : ℤ) : k) * diffSet (ℓ : ℤ) (insert c R) (D.val W) h := by
        rw [diffSet_insert _ hc, ← diffSet_const_mul _ (a := fun _ => (ℓ : k)) (fun _ _ => rfl),
          ← diffSet_const_mul _ (a := fun g' => ((D.B W c c + g' c : ℤ) : k))
            (fun S hS => by rw [stepVec_apply_of_notMem fun hm => hc (hS hm)])]
        exact diffSet_congr _ fun S _ => hkey _
      rw [card_insert_of_notMem hc, prod_insert hc, pow_succ']
      linear_combination (ℓ : k) * ih h + (∏ c ∈ R, ((D.B W c c + h c : ℤ) : k)) * hR
  have hdiag : D.B W + Matrix.diagonal g = Matrix.diagonal fun c => D.B W c c + g c := by
    ext a b
    rcases eq_or_ne a b with rfl | h
    · simp
    · simp [h, hW a (notMem_empty a) b h.symm]
  rw [Identity, minorDet_empty, hdiag, Matrix.det_diagonal, Int.cast_prod, ← card_univ]
  exact main univ g

/-- The identity on the steps at the other components gives the identity with one component left
out. -/
theorem pivotIdentity_of_identity [CharZero k] (hℓ : ℓ ≠ 0) {j : ι} {W : α} {g : ι → ℤ}
    (h : ∀ S ⊆ univ.erase j, D.Identity W (g + stepVec (ℓ : ℤ) S)) : D.PivotIdentity j W g := by
  set T := diffSet (ℓ : ℤ) univ (D.val W) g with hT
  have hO : (ℓ : k) ^ Fintype.card ι * diffSet (ℓ : ℤ) (univ.erase j) (D.val W) g =
      T * ((ℓ : k) ^ (univ.erase j).card * ((D.B W j j + g j : ℤ) : k)) := by
    have hm := diffSet_minorDet (k := k) (ℓ : ℤ) (D.B W)
      (disjoint_empty_right (univ.erase j)) g
    rw [empty_union, minorDet_erase_one, Int.cast_natCast] at hm
    rw [← hm, ← diffSet_const_mul _ (a := fun _ => T) (fun _ _ => rfl),
      ← diffSet_const_mul _ (a := fun _ => (ℓ : k) ^ Fintype.card ι) (fun _ _ => rfl)]
    refine diffSet_congr _ fun S hS => ?_
    have hS' := h S hS
    rw [Identity, (D.affine W).diffSet_add_stepVec _ (subset_univ S)] at hS'
    rw [hS', ← hT, mul_comm]
  have h0 := h ∅ (empty_subset _)
  rw [stepVec_empty, add_zero, Identity, ← hT] at h0
  have hcard : Fintype.card ι = (univ.erase j).card + 1 := by
    rw [← card_univ, card_erase_add_one (mem_univ j)]
  rw [hcard] at hO h0
  refine mul_left_cancel₀ (pow_ne_zero ((univ.erase j).card + 1) (Nat.cast_ne_zero.2 hℓ)) ?_
  linear_combination ((ℓ : k) ^ (univ.erase j).card * ((D.B W j j + g j : ℤ) : k)) * h0 -
    minorDet k (D.B W) ∅ g * hO

/-- What the identity at infinitely many framings of one component says at this framing and at the
framing zero. -/
theorem pivot_specialise [CharZero k] (hℓ : ℓ ≠ 0) {j : ι} {W : α} {h : ι → ℤ}
    (hinf : {t : ℤ | D.PivotIdentity j W (h + Pi.single j (t * ℓ))}.Infinite) :
    D.PivotIdentity j W h ∧
      minorDet k (D.B W) ∅ (h + Pi.single j (-(D.B W j j + h j))) *
        ((ℓ : k) * diffSet (ℓ : ℤ) (univ.erase j) (D.val W) h -
          ((D.B W j j + h j : ℤ) : k) * diffSet (ℓ : ℤ) univ (D.val W) h) = 0 := by
  set O := univ.erase j with hO
  set f : k := ((D.B W j j + h j : ℤ) : k) with hf
  set v := D.val W h
  set v₁ := diffOne (ℓ : ℤ) j (D.val W) h
  set d := minorDet k (D.B W) ∅ h
  set d₁ := minorDet k (D.B W) {j} h
  set P₀ := diffSet (ℓ : ℤ) O (D.val W) h
  set T := diffSet (ℓ : ℤ) univ (D.val W) h
  let p : k[X] := C ((ℓ : k) ^ O.card) * (C f + C (ℓ : k) * X) * (C v + C v₁ * X) -
    (C d + C ((ℓ : k) * d₁) * X) * (C P₀ + C T * X)
  have hroot : ∀ t : ℤ, p.eval (t : k) = 0 ↔ D.PivotIdentity j W (h + Pi.single j (t * ℓ)) := by
    intro t
    have h1 : diffOne (ℓ : ℤ) j (diffSet (ℓ : ℤ) O (D.val W)) h = T := by
      rw [← diffSet_insert' _ (notMem_erase j univ), insert_erase (mem_univ j)]
    have h2 : minorDet k (D.B W) ∅ (h + Pi.single j (t * (ℓ : ℤ))) = d + (t : k) * (ℓ * d₁) := by
      rw [minorDet_add_single _ (notMem_empty j), show insert j (∅ : Finset ι) = {j} from rfl]
      push_cast
      ring
    have h3 : ((D.B W j j + (h + Pi.single j (t * (ℓ : ℤ)) : ι → ℤ) j : ℤ) : k) = f + t * ℓ := by
      rw [hf]; simp; ring
    rw [PivotIdentity, h2, h3, (D.affine W).apply_add_single _ j h t,
      ((D.affine W).diffSet (L := (ℓ : ℤ)) O).apply_add_single _ j h t, h1]
    simp only [p, eval_sub, eval_mul, eval_add, eval_C, eval_X]
    constructor <;> intro e <;> linear_combination e
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p ?_
    refine (hinf.image (Int.cast_injective (α := k)).injOn).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (hroot t).2 ht
  refine ⟨by simpa using (hroot 0).1 (by simp [hp]), ?_⟩
  have h0 := congrArg (fun r : k[X] => r.eval (-f / ℓ)) hp
  simp only [p, eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_zero] at h0
  have hℓk : (ℓ : k) ≠ 0 := Nat.cast_ne_zero.2 hℓ
  rw [minorDet_add_single _ (notMem_empty j), show insert j (∅ : Finset ι) = {j} from rfl]
  push_cast
  rw [show -(((D.B W j j : ℤ) : k) + ((h j : ℤ) : k)) = -f by rw [hf]; push_cast; ring]
  field_simp at h0
  linear_combination -h0

/-- The identity follows from the identity with a linked component left out at infinitely many
framings of it. -/
theorem identity_of_pivot [CharZero k] (hℓ : ℓ ≠ 0) {j c : ι} (hcj : c ≠ j) {W : α}
    (hjc : D.B W j c ≠ 0) {g : ι → ℤ}
    (H : ∀ h : ι → ℤ, (∀ i, (ℓ : ℤ) ∣ h i - g i) →
      {t : ℤ | D.PivotIdentity j W (h + Pi.single j (t * ℓ))}.Infinite) :
    D.Identity W g := by
  have hℓk : (ℓ : k) ≠ 0 := Nat.cast_ne_zero.2 hℓ
  -- the combination that must vanish
  have hT0 : ∀ h : ι → ℤ, (∀ i, (ℓ : ℤ) ∣ h i - g i) →
      (ℓ : k) * diffSet (ℓ : ℤ) (univ.erase j) (D.val W) h =
        ((D.B W j j + h j : ℤ) : k) * diffSet (ℓ : ℤ) univ (D.val W) h := by
    intro h hh
    by_contra hne
    set R := (univ.erase j).erase c
    set g' := h + Pi.single j (-(D.B W j j + h j))
    have hq : ∀ S ⊆ R, minorDet k (D.B W) ∅ (g' + stepVec (ℓ : ℤ) S) = 0 := fun S hS => by
      have hSO : S ⊆ univ.erase j := hS.trans (erase_subset _ _)
      have hjS : j ∉ S := fun hm => notMem_erase j univ (hSO hm)
      have hmem : ∀ i, (ℓ : ℤ) ∣ (h + stepVec (ℓ : ℤ) S) i - g i := fun i => by
        rw [Pi.add_apply, add_sub_right_comm]
        exact dvd_add (hh i) (by rw [stepVec]; split_ifs <;> simp)
      have e := (D.pivot_specialise hℓ (H _ hmem)).2
      rw [stepVec_apply_of_notMem hjS, (D.affine W).diffSet_add_stepVec _ hSO,
        (D.affine W).diffSet_add_stepVec _ (subset_univ S)] at e
      rw [show g' + stepVec (ℓ : ℤ) S =
        h + stepVec (ℓ : ℤ) S + Pi.single j (-(D.B W j j + h j)) from add_right_comm _ _ _]
      exact (mul_eq_zero.1 e).resolve_right (sub_ne_zero.2 hne)
    have hΔ := diffSet_minorDet (k := k) (ℓ : ℤ) (D.B W) (disjoint_empty_right R) g'
    rw [empty_union, minorDet_erase_two _ hcj.symm, diffSet,
      sum_eq_zero fun S hS => by rw [hq S (mem_powerset.1 hS), mul_zero]] at hΔ
    rw [show D.B W j j + g' j = 0 by simp [g'], zero_mul, zero_sub, (D.isSymm W).apply j c,
      eq_comm, mul_eq_zero] at hΔ
    rcases hΔ with hΔ | hΔ
    · exact pow_ne_zero _ (by simpa using hℓk) hΔ
    · simp [hjc] at hΔ
  have hcard : Fintype.card ι = (univ.erase j).card + 1 := by
    rw [← card_univ, card_erase_add_one (mem_univ j)]
  -- the identity times the framing
  have main : ∀ h : ι → ℤ, (∀ i, (ℓ : ℤ) ∣ h i - g i) → ((D.B W j j + h j : ℤ) : k) ≠ 0 →
      D.Identity W h := by
    intro h hh hf
    have h1 := (D.pivot_specialise hℓ (H h hh)).1
    rw [PivotIdentity] at h1
    rw [Identity, hcard]
    refine mul_left_cancel₀ hf ?_
    linear_combination (ℓ : k) * h1 + minorDet k (D.B W) ∅ h * hT0 h hh
  rcases ne_or_eq ((D.B W j j + g j : ℤ) : k) 0 with hf | hf
  · exact main g (fun i => by simp) hf
  · have hstep : ∀ t : ℤ, t ≠ 0 → D.Identity W (g + Pi.single j (t * ℓ)) := fun t ht => by
      refine main _ (fun i => ?_) ?_
      · rw [Pi.add_apply, add_sub_cancel_left]
        rcases eq_or_ne i j with rfl | hi <;> simp [*]
      · rw [Pi.add_apply, Pi.single_eq_same, ← add_assoc, Int.cast_add, hf, zero_add,
          Int.cast_mul, Int.cast_natCast]
        exact mul_ne_zero (Int.cast_ne_zero.2 ht) hℓk
    have e : ∀ t : ℤ, t ≠ 0 → (ℓ : k) ^ Fintype.card ι *
          (D.val W g + t * diffOne (ℓ : ℤ) j (D.val W) g) =
        (minorDet k (D.B W) ∅ g + (t * ℓ : ℤ) * minorDet k (D.B W) {j} g) *
          diffSet (ℓ : ℤ) univ (D.val W) g := fun t ht => by
      have := hstep t ht
      rwa [Identity, (D.affine W).apply_add_single _ j g t, minorDet_add_single _ (notMem_empty j),
        (D.affine W).diffSet_add_single _ (mem_univ j), show insert j (∅ : Finset ι) = {j} from rfl]
        at this
    have e1 := e 1 (by norm_num)
    have e2 := e 2 (by norm_num)
    rw [Identity]
    push_cast at e1 e2
    linear_combination 2 * e1 - e2

/-- Slides move the identity with one component left out. -/
theorem pivotIdentity_slide {W W' : α} {i j : ι} (hij : i ≠ j) {g : ι → ℤ}
    (hB : D.B W' = Matrix.transvection i j 1 * (D.B W + Matrix.single j j (g j)) *
      (Matrix.transvection i j 1)ᵀ)
    (hv : ∀ h : ι → ℤ, h j = 0 → D.val W' h = D.val W (h + Pi.single j (g j))) :
    D.PivotIdentity j W' (Function.update g j 0) ↔ D.PivotIdentity j W g := by
  have hval : ∀ S ⊆ univ.erase j, D.val W' (Function.update g j 0 + stepVec (ℓ : ℤ) S) =
      D.val W (g + stepVec (ℓ : ℤ) S) := fun S hS => by
    have hjS : j ∉ S := fun hm => notMem_erase j univ (hS hm)
    rw [hv _ (by simp [stepVec, hjS])]
    congr 1
    funext c
    rcases eq_or_ne c j with rfl | hc <;> simp [stepVec, *]
  have hdet : minorDet k (D.B W') ∅ (Function.update g j 0) = minorDet k (D.B W) ∅ g := by
    rw [minorDet_empty, minorDet_empty]
    congr 1
    have hmat : D.B W' + Matrix.diagonal (Function.update g j 0) =
        Matrix.transvection i j 1 * (D.B W + Matrix.diagonal g) *
          (Matrix.transvection i j 1)ᵀ := by
      rw [add_diagonal_eq_single_add (j := j) (D.B W) g,
        transvection_congr_add_diagonal _ (Function.update_self ..), ← hB]
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_transvection_of_ne _ _ hij, one_mul, mul_one]
  have hf : D.B W' j j + Function.update g j 0 j = D.B W j j + g j := by
    simp [hB, transvection_congr_apply, hij.symm]
  have h0 := hval ∅ (empty_subset _)
  rw [stepVec_empty, add_zero, add_zero] at h0
  rw [PivotIdentity, PivotIdentity, hdet, hf, h0, diffSet_congr _ hval]

/-- A slide inside `A` keeps the other components unlinked. -/
theorem supported_slide {A : Finset ι} {W W' : α} {i j : ι} (hi : i ∈ A) (hj : j ∈ A)
    (hW : D.Supported A W) {σ : ℤ}
    (hB : D.B W' = Matrix.transvection i j 1 * (D.B W + Matrix.single j j σ) *
      (Matrix.transvection i j 1)ᵀ) : D.Supported A W' := by
  intro a ha b hb
  have hai : a ≠ i := fun e => ha (e ▸ hi)
  have haj : a ≠ j := fun e => ha (e ▸ hj)
  rw [hB, transvection_congr_apply]
  simp [hai, haj.symm, hW a ha b hb, hW a ha j haj.symm]

/-- A component with no linking leaves the set. -/
theorem supported_erase {A : Finset ι} {W : α} (hW : D.Supported A W) {c : ι}
    (hc : ∀ d, d ≠ c → D.B W c d = 0) : D.Supported (A.erase c) W := by
  intro a ha
  rcases eq_or_ne a c with rfl | h
  · exact hc
  · exact hW a fun hm => ha (mem_erase.2 ⟨h, hm⟩)

/-- The identity at all states with fewer linked components. -/
def Below (A : Finset ι) : Prop := ∀ A' ⊂ A, ∀ W, D.Supported A' W → ∀ g, D.Identity W g

/-- A linked component with negative framing that divides its linking numbers with non-positive
quotients: slides empty its row. -/
theorem pivotIdentity_of_quotients [CharZero k] (hℓ : ℓ ≠ 0) {A : Finset ι} (hA : D.Below A)
    {j : ι} (hj : j ∈ A) (r : ℕ) : ∀ (W : α) (g : ι → ℤ), D.Supported A W →
      D.B W j j + g j < 0 → (∀ c ∈ A.erase j, ∃ N : ℕ, D.B W j c = N * -(D.B W j j + g j)) →
      (∑ c ∈ A.erase j, (D.B W j c).natAbs) ≤ r → D.PivotIdentity j W g := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro W g hW hf hq hr
  by_cases hall : ∀ c ∈ A.erase j, D.B W j c = 0
  · refine D.pivotIdentity_of_identity hℓ fun S _ =>
      hA _ (erase_ssubset hj) W (D.supported_erase hW fun d hd => ?_) _
    by_cases hdA : d ∈ A
    · exact hall d (mem_erase.2 ⟨hd, hdA⟩)
    · rw [← (D.isSymm W).apply j d]; exact hW d hdA j hd.symm
  push Not at hall
  obtain ⟨c, hc, hbc⟩ := hall
  have hcj := (mem_erase.1 hc).1
  obtain ⟨W', hB, hv⟩ := D.slide W c j hcj (g j)
  rw [← D.pivotIdentity_slide hcj hB hv]
  have hrow : ∀ e, D.B W' j e = D.B W j e + (if j = e then g j else 0) +
      if e = c then D.B W j j + g j else 0 := fun e => by
    rw [hB, transvection_congr_apply]
    simp [Matrix.single_apply, hcj.symm]
  have hf' : D.B W' j j + Function.update g j 0 j = D.B W j j + g j := by
    simp [hrow, hcj.symm]
  have hne : ∀ e ∈ (A.erase j).erase c, D.B W' j e = D.B W j e := fun e he => by
    simp only [mem_erase] at he
    rw [hrow, if_neg (Ne.symm he.2.1), if_neg he.1, add_zero, add_zero]
  have hce : D.B W' j c = D.B W j c + (D.B W j j + g j) := by
    rw [hrow, if_neg hcj.symm, if_pos rfl, add_zero]
  obtain ⟨N, hN⟩ := hq c hc
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 => hbc (by simp [hN, h0])
  have hless : (D.B W' j c).natAbs < (D.B W j c).natAbs := by
    have h1 : D.B W' j c = N * -(D.B W j j + g j) := by rw [hce, hN]; push_cast; ring
    rw [h1, hN, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.mul_lt_mul_of_pos_right N.lt_succ_self (by omega)
  have hsum : (∑ e ∈ A.erase j, (D.B W' j e).natAbs) < r := by
    refine lt_of_lt_of_le ?_ hr
    rw [← add_sum_erase _ _ hc, ← add_sum_erase _ _ hc, sum_congr rfl fun e he => by rw [hne e he]]
    omega
  refine ih _ hsum W' _ (D.supported_slide (mem_erase.1 hc).2 hj hW hB) (hf' ▸ hf)
    (fun e he => ?_) le_rfl
  rw [hf']
  rcases eq_or_ne e c with rfl | hec
  · exact ⟨N, by rw [hce, hN]; push_cast; ring⟩
  · rw [hne e (mem_erase.2 ⟨hec, he⟩)]; exact hq e he

/-- A negative framing whose greatest common divisor with `ℓ` divides the linking numbers of its
component: twists make the quotients non-positive integers. -/
theorem pivotIdentity_of_gcd [CharZero k] (hℓ : ℓ ≠ 0) {A : Finset ι} (hA : D.Below A) {j : ι}
    (hj : j ∈ A) (R : Finset ι) : R ⊆ A.erase j → ∀ (W : α) (g : ι → ℤ), D.Supported A W →
      D.B W j j + g j < 0 →
      (∀ c ∈ A.erase j, (Int.gcd (D.B W j j + g j) ℓ : ℤ) ∣ D.B W j c) →
      (∀ c ∈ A.erase j, c ∉ R → ∃ N : ℕ, D.B W j c = N * -(D.B W j j + g j)) →
      D.PivotIdentity j W g := by
  induction R using Finset.induction with
  | empty =>
    exact fun _ W g hW hf _ hq => D.pivotIdentity_of_quotients hℓ hA hj _ W g hW hf
      (fun c hc => hq c hc (notMem_empty c)) le_rfl
  | @insert c R hc ih =>
    intro hR W g hW hf hdvd hq
    have hcA := hR (mem_insert_self c R)
    have hjc : j ≠ c := (mem_erase.1 hcA).1.symm
    obtain ⟨Ws, hBs, hvs⟩ := D.twist W j c hjc
    have hjj : ∀ s, D.B (Ws s) j j = D.B W j j := fun s => by
      simp [hBs, hjc.symm]
    have hje : ∀ s e, e ≠ c → D.B (Ws s) j e = D.B W j e := fun s e he => by
      simp [hBs, he.symm, hjc.symm]
    have hjcs : ∀ s : ℕ, D.B (Ws s) j c = D.B W j c + ℓ * s := fun s => by
      simp [hBs, hjc.symm]
    have hsup : ∀ s, D.Supported A (Ws s) := fun s a ha b hb => by
      have h1 : a ≠ j := fun e => ha (e ▸ hj)
      have h2 : a ≠ c := fun e => ha (e ▸ (mem_erase.1 hcA).2)
      simp [hBs, h1.symm, h2.symm, hW a ha b hb]
    set f := D.B W j j + g j with hfdef
    -- the good twists
    set good := {s : ℕ | ∃ N : ℕ, D.B W j c + ℓ * s = N * -f}
    have hgood : good.Infinite := by
      refine Set.infinite_of_forall_exists_gt fun b => ?_
      obtain ⟨e, he⟩ := hdvd c hcA
      set u := Int.gcdA f ℓ
      set v := Int.gcdB f ℓ
      have hbz : D.B W j c = f * (u * e) + ℓ * (v * e) := by
        rw [he, Int.gcd_eq_gcd_ab]; ring
      set a : ℤ := |u * e| + |v * e| + b + 1
      have hℓ1 : (1 : ℤ) ≤ ℓ := by exact_mod_cast Nat.pos_of_ne_zero hℓ
      have ha : 0 ≤ a := by positivity
      have hN : 0 ≤ -(u * e) + ℓ * a := by
        have := le_abs_self (u * e)
        have : a ≤ ℓ * a := le_mul_of_one_le_left ha hℓ1
        have := abs_nonneg (v * e)
        omega
      have hs : (b : ℤ) < -(v * e) + a * -f := by
        have := le_abs_self (v * e)
        have : a ≤ a * -f := le_mul_of_one_le_right ha (by omega)
        have := abs_nonneg (u * e)
        omega
      refine ⟨(-(v * e) + a * -f).toNat, ⟨(-(u * e) + ℓ * a).toNat, ?_⟩, by omega⟩
      rw [Int.toNat_of_nonneg hN, Int.toNat_of_nonneg (le_of_lt (lt_of_le_of_lt b.cast_nonneg hs)),
        hbz]
      ring
    have hmain : ∀ s ∈ good, D.PivotIdentity j (Ws s) g := fun s hs => by
      refine ih ((subset_insert c R).trans hR) (Ws s) g (hsup s) (by rwa [hjj])
        (fun e he => ?_) fun e he heR => ?_
      · rw [hjj]
        rcases eq_or_ne e c with rfl | hec
        · rw [hjcs]
          exact dvd_add (hdvd _ he) ((Int.gcd_dvd_right _ _).mul_right _)
        · rw [hje s e hec]; exact hdvd e he
      · rw [hjj]
        rcases eq_or_ne e c with rfl | hec
        · obtain ⟨N, hN⟩ := hs
          exact ⟨N, by rw [hjcs, hN]⟩
        · rw [hje s e hec]
          exact hq e he fun hm => (mem_insert.1 hm).elim hec heR
    -- both sides are polynomials in the twist
    choose P hP using fun h => (hvs h).2
    let M₀ : Matrix ι ι k[X] := (D.B W + Matrix.diagonal g).map fun z => C (z : k)
    let M₁ : Matrix ι ι k[X] :=
      (Matrix.single j c (1 : ℤ) + Matrix.single c j 1).map fun z => C ((ℓ : k) * z) * X
    let p : k[X] := C ((ℓ : k) ^ (univ.erase j).card * (f : k)) * P g -
      (M₀ + M₁).det * ∑ S ∈ (univ.erase j).powerset,
        C ((-1 : k) ^ ((univ.erase j).card - S.card)) * P (g + stepVec (ℓ : ℤ) S)
    have hdet : ∀ s : ℕ, (M₀ + M₁).det.eval (s : k) = minorDet k (D.B (Ws s)) ∅ g := fun s => by
      rw [minorDet_empty, ← coe_evalRingHom, RingHom.map_det, ← eq_intCast (Int.castRingHom k),
        RingHom.map_det]
      congr 1
      refine Matrix.ext fun a b => ?_
      simp only [M₀, M₁, hBs, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, coe_evalRingHom, Int.coe_castRingHom, eval_add, eval_mul,
        eval_C, eval_X]
      push_cast
      ring
    have hroot : ∀ s : ℕ, p.eval (s : k) = 0 ↔ D.PivotIdentity j (Ws s) g := fun s => by
      rw [PivotIdentity, hjj, ← sub_eq_zero (b := minorDet k _ _ _ * _)]
      simp only [p, eval_sub, eval_mul, eval_C, eval_finsetSum, hdet, ← hP, diffSet, ← hfdef]
    have hp : p = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot p ?_
      refine (hgood.image (Nat.cast_injective (R := k)).injOn).mono ?_
      rintro _ ⟨s, hs, rfl⟩
      exact (hroot s).2 (hmain s hs)
    have h0 := (hroot 0).1 (by simp [hp])
    have hB0 : D.B (Ws 0) = D.B W := by simp [hBs]
    have hv0 : D.val (Ws 0) = D.val W := funext fun h => (hvs h).1
    rwa [PivotIdentity, hB0, hv0] at h0

/-- Framings in one class modulo `ℓ` have the same condition on the form. -/
theorem gcd_form_dvd_of_class {A : Finset ι} {M : Matrix ι ι ℤ} {g h : ι → ℤ} {x : ι → ℕ}
    (hx : ∀ a ∈ A, ∀ b ∈ A, (Int.gcd (formValue (M + Matrix.diagonal g) x) ℓ : ℤ) ∣
      (M + Matrix.diagonal g) a b) (hgh : ∀ i, (ℓ : ℤ) ∣ h i - g i) :
    ∀ a ∈ A, ∀ b ∈ A, (Int.gcd (formValue (M + Matrix.diagonal h) x) ℓ : ℤ) ∣
      (M + Matrix.diagonal h) a b := by
  intro a ha b hb
  set d : ℤ := (Int.gcd (formValue (M + Matrix.diagonal h) x) ℓ : ℤ)
  have hdl : d ∣ (ℓ : ℤ) := Int.gcd_dvd_right _ _
  have hQ : d ∣ formValue (M + Matrix.diagonal h) x - formValue (M + Matrix.diagonal g) x := by
    rw [formValue, formValue, ← dotProduct_sub, ← Matrix.sub_mulVec, add_sub_add_left_eq_sub,
      Matrix.diagonal_sub, dotProduct]
    exact dvd_sum fun i _ => (((hdl.trans (hgh i)).mul_right _).trans
      (by rw [mulVec_diagonal])).mul_left _
  have hg : d ∣ formValue (M + Matrix.diagonal g) x := by
    have := dvd_sub (Int.gcd_dvd_left (formValue (M + Matrix.diagonal h) x) (ℓ : ℤ)) hQ
    rwa [sub_sub_cancel] at this
  have hdg : d ∣ (M + Matrix.diagonal g) a b := (Int.dvd_coe_gcd hg hdl).trans (hx a ha b hb)
  rcases eq_or_ne a b with rfl | hab
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_eq] at hdg ⊢
    have := dvd_add hdg (hdl.trans (hgh a))
    rwa [add_add_sub_cancel] at this
  · simpa [hab] using hdg

/-- The induction on a vector on which the form has the content of the linking matrix. -/
theorem identity_of_vector [CharZero k] (hℓ : ℓ ≠ 0) {A : Finset ι} (hA : D.Below A) {j : ι}
    (hj : j ∈ A) (r : ℕ) : ∀ (x : ι → ℕ) (W : α) (g : ι → ℤ), D.Supported A W → x j = 1 →
      (∀ c ∉ A, x c = 0) → (∑ c ∈ univ.erase j, x c) ≤ r →
      (∀ a ∈ A, ∀ b ∈ A, (Int.gcd (formValue (D.B W + Matrix.diagonal g) x) ℓ : ℤ) ∣
        (D.B W + Matrix.diagonal g) a b) →
      D.Identity W g := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro x W g hW hxj hxA hr hx
  by_cases hiso : ∃ c ∈ A, ∀ d, d ≠ c → D.B W c d = 0
  · obtain ⟨c, hc, hrow⟩ := hiso
    exact hA _ (erase_ssubset hc) W (D.supported_erase hW hrow) g
  push Not at hiso
  by_cases hzero : ∀ c, c ≠ j → x c = 0
  · -- the diagonal entry at `j` has the content
    obtain ⟨c, hcj, hjc⟩ := hiso j hj
    refine D.identity_of_pivot hℓ hcj hjc fun h hh => ?_
    have hval : ∀ h' : ι → ℤ,
        formValue (D.B W + Matrix.diagonal h') x = D.B W j j + h' j := fun h' => by
      rw [formValue_eq_sum _ (A := {j}) (fun c hc => hzero c (by simpa using hc))]
      simp [hxj]
    refine Set.Infinite.mono (s := Set.Iio (-|D.B W j j + h j|)) (fun t ht => ?_)
      (Set.Iio_infinite _)
    rw [Set.mem_Iio] at ht
    set g' := h + Pi.single j (t * (ℓ : ℤ))
    have hg' : ∀ i, (ℓ : ℤ) ∣ g' i - g i := fun i => by
      simp only [g', Pi.add_apply, add_sub_right_comm]
      refine dvd_add (hh i) ?_
      rcases eq_or_ne i j with rfl | hi <;> simp [*]
    refine D.pivotIdentity_of_gcd hℓ hA hj (A.erase j) subset_rfl W g' hW ?_ (fun e he => ?_)
      fun e he hne => absurd he hne
    · have hℓ1 : (1 : ℤ) ≤ ℓ := by exact_mod_cast Nat.pos_of_ne_zero hℓ
      have : t * (ℓ : ℤ) ≤ t :=
        mul_le_of_one_le_right (by have := abs_nonneg (D.B W j j + h j); omega) hℓ1
      have := le_abs_self (D.B W j j + h j)
      simp [g']
      omega
    · have := gcd_form_dvd_of_class hx hg' j hj e (mem_erase.1 he).2
      rw [hval] at this
      simpa [(mem_erase.1 he).1.symm] using this
  -- lower the vector by a slide
  push Not at hzero
  obtain ⟨c, hcj, hxc⟩ := hzero
  have hcA : c ∈ A := by_contra fun h => hxc (hxA c h)
  obtain ⟨d, hdc, hcd⟩ := hiso c hcA
  refine D.identity_of_pivot hℓ hdc hcd fun h hh => Set.infinite_univ.mono fun t _ => ?_
  set g' := h + Pi.single c (t * (ℓ : ℤ))
  obtain ⟨W', hB, hv⟩ := D.slide W j c hcj.symm (g' c)
  show D.PivotIdentity c W g'
  rw [← D.pivotIdentity_slide hcj.symm hB hv]
  refine D.pivotIdentity_of_identity hℓ fun S hS => ?_
  set x' := Function.update x c (x c - 1) with hx'
  have hcS : c ∉ S := fun hm => notMem_erase c univ (hS hm)
  have hg' : ∀ i, (ℓ : ℤ) ∣ (g' + stepVec (ℓ : ℤ) S) i - g i := fun i => by
    simp only [g', Pi.add_apply, add_assoc, add_sub_right_comm]
    refine dvd_add (hh i) (dvd_add ?_ (by rw [stepVec]; split_ifs <;> simp))
    rcases eq_or_ne i c with rfl | hi <;> simp [*]
  have hmat : D.B W' + Matrix.diagonal (Function.update g' c 0 + stepVec (ℓ : ℤ) S) =
      Matrix.transvection j c 1 * (D.B W + Matrix.diagonal (g' + stepVec (ℓ : ℤ) S)) *
        (Matrix.transvection j c 1)ᵀ := by
    have hupd : Function.update (g' + stepVec (ℓ : ℤ) S) c 0 =
        Function.update g' c 0 + stepVec (ℓ : ℤ) S := funext fun e => by
      rcases eq_or_ne e c with rfl | he <;> simp [stepVec, *]
    rw [add_diagonal_eq_single_add (j := c) (D.B W) (g' + stepVec (ℓ : ℤ) S),
      transvection_congr_add_diagonal _ (Function.update_self ..),
      stepVec_apply_of_notMem hcS, hupd, ← hB]
  refine ih (∑ e ∈ univ.erase j, x' e) ?_ x' W' _ (D.supported_slide hj hcA hW hB)
    (by simp [hx', hcj.symm, hxj]) (fun e he => ?_) le_rfl ?_
  · refine lt_of_lt_of_le (sum_lt_sum (fun e _ => ?_) ⟨c, mem_erase.2 ⟨hcj, mem_univ c⟩, ?_⟩) hr
    · rcases eq_or_ne e c with rfl | he <;> simp [*]
    · simp [hx']; omega
  · have : e ≠ c := fun h => he (h ▸ hcA)
    simp [hx', this, hxA e he]
  · have hform := formValue_transvection_congr (i := j) (j := c)
      (D.B W + Matrix.diagonal (g' + stepVec (ℓ : ℤ) S)) x x' fun e => by
      rcases eq_or_ne e c with rfl | he
      · simp [hx', hcj.symm, hxj]; omega
      · simp [hx', he]
    have hdv := gcd_form_dvd_of_class hx hg'
    intro a ha b hb
    rw [hmat, hform, transvection_congr_apply]
    refine dvd_add (dvd_add (hdv a ha b hb) ?_) ?_
    · split_ifs
      · exact hdv c hcA b hb
      · exact dvd_zero _
    · split_ifs
      · exact dvd_add (hdv a ha c hcA) (hdv c hcA c hcA)
      · exact dvd_add (hdv a ha c hcA) (dvd_zero _)
      · exact dvd_zero _

/-- **The value of a state is the multiple by the determinant.** For every state and all framings,
`ℓ ^ n val W g` is `det (B W + diag g)` times the iterated difference of the values with the step
`ℓ` in all `n` framings. -/
theorem det_identity [CharZero k] (hℓ : Odd ℓ) (W : α) (g : ι → ℤ) :
    (ℓ : k) ^ Fintype.card ι * D.val W g =
      ((D.B W + Matrix.diagonal g).det : k) *
        ∑ S ∈ (univ : Finset ι).powerset, (-1 : k) ^ (Fintype.card ι - S.card) *
          D.val W (g + stepVec (ℓ : ℤ) S) := by
  have main : ∀ A : Finset ι, ∀ W, D.Supported A W → ∀ g, D.Identity W g := by
    intro A
    induction A using Finset.strongInduction with
    | H A ih =>
    intro W hW g
    rcases A.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact D.identity_of_supported_empty hW g
    · obtain ⟨x, hxj, hxA, hx⟩ := exists_gcd_form_dvd
        ((D.isSymm W).add (Matrix.isSymm_diagonal g)) hj hℓ
      exact D.identity_of_vector hℓ.pos.ne' ih hj _ x W g hW hxj hxA le_rfl hx
  have h := main univ W (fun c hc => absurd (mem_univ c) hc) g
  rwa [Identity, minorDet_empty, diffSet, card_univ] at h

end DetSystem

end HenningsSmall
