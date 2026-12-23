import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.GluedRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PositiveRun

/-!
# The calculus of runs of mutations

A statement about points of the torus holds generically when, in every field of characteristic
zero, it holds at the points with non-zero coordinates outside the zeros of one non-zero
polynomial with rational coefficients. A run of mutations with a relabelling maps the positive
points onto the positive points, so what holds generically holds generically after a run. This
makes generic identities between runs composable and invertible.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.HoldsGenerically`: a statement that holds generically.

## Main statements

* `GarsideBaxter.DonaldsonThomas.HoldsGenerically.comp_run`: a generic statement after a run.
* `GarsideBaxter.DonaldsonThomas.xMutationRun_append_relabel`: two runs are one run.
* `GarsideBaxter.DonaldsonThomas.holdsGenerically_run_inverse`: a run is inverted by a run.
* `GarsideBaxter.DonaldsonThomas.HoldsGenerically.comp_along`, `HoldsGenerically.symm_along`:
  relations that follow runs, composed and inverted.
-/

namespace GarsideBaxter.DonaldsonThomas

open Cluster MvPolynomial

variable {I J : Type*}

/-- A statement about points holds generically: in every field of characteristic zero it holds at
the points with non-zero coordinates outside the zeros of one non-zero polynomial. -/
def HoldsGenerically (P : ∀ (K : Type) [Field K] [CharZero K], (I → K) → Prop) : Prop :=
  ∃ q : MvPolynomial I ℚ, q ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : I → K),
    (∀ i, x i ≠ 0) → aeval x q ≠ 0 → P K x

namespace HoldsGenerically

variable {P Q : ∀ (K : Type) [Field K] [CharZero K], (I → K) → Prop}

/-- A weaker statement holds generically as well. -/
theorem mono (h : HoldsGenerically P)
    (hPQ : ∀ (K : Type) [Field K] [CharZero K] (x : I → K), (∀ i, x i ≠ 0) → P K x → Q K x) :
    HoldsGenerically Q := by
  obtain ⟨q, hq, h⟩ := h
  exact ⟨q, hq, fun K _ _ x hx hqx => hPQ K x hx (h K x hx hqx)⟩

/-- Two generic statements hold generically together. -/
theorem and (hP : HoldsGenerically P) (hQ : HoldsGenerically Q) :
    HoldsGenerically fun K _ _ x => P K x ∧ Q K x := by
  obtain ⟨p, hp, hP⟩ := hP
  obtain ⟨q, hq, hQ⟩ := hQ
  refine ⟨p * q, mul_ne_zero hp hq, fun K _ _ x hx h => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at h
  exact ⟨hP K x hx h.1, hQ K x hx h.2⟩

/-- Finitely many generic statements hold generically together. -/
theorem forall_finite {ι : Type*} [Finite ι]
    {P : ι → ∀ (K : Type) [Field K] [CharZero K], (I → K) → Prop}
    (h : ∀ i, HoldsGenerically (P i)) : HoldsGenerically fun K _ _ x => ∀ i, P i K x := by
  cases nonempty_fintype ι
  choose q hq h using h
  refine ⟨∏ i, q i, Finset.prod_ne_zero_iff.2 fun i _ => hq i,
    fun K _ _ x hx hqx i => h i K x hx ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hqx
  exact hqx i (Finset.mem_univ i)

end HoldsGenerically

/-- A polynomial in positive rational functions is a quotient of polynomials whose denominator
is positive at the positive points. -/
private theorem exists_aeval_eq_div {g : J → ∀ (K : Type) [Field K] [CharZero K], (I → K) → K}
    (hg : ∀ j, IsPositiveRational (g j)) (p : MvPolynomial J ℚ) :
    ∃ N D : MvPolynomial I ℚ, (∀ x : I → ℝ, (∀ i, 0 < x i) → 0 < aeval x D) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : I → K), aeval x D ≠ 0 →
        aeval (fun j => g j K x) p = aeval x N / aeval x D := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 1, fun _ _ => by simp, fun K _ _ x _ => by simp⟩
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨N, D, hD, h⟩ := h₁
    obtain ⟨N', D', hD', h'⟩ := h₂
    refine ⟨N * D' + D * N', D * D', fun x hx => ?_, fun K _ _ x hx => ?_⟩
    · rw [map_mul]
      exact mul_pos (hD x hx) (hD' x hx)
    · rw [map_mul, mul_ne_zero_iff] at hx
      simp only [map_add, map_mul, h K x hx.1, h' K x hx.2]
      rw [div_add_div _ _ hx.1 hx.2]
  | mul_X p₁ j h₁ =>
    obtain ⟨N, D, hD, h⟩ := h₁
    obtain ⟨q, N', D', hpos, hval⟩ := hg j
    refine ⟨N * (q * N'), D * (q * D'), fun x hx => ?_, fun K _ _ x hx => ?_⟩
    · simp only [map_mul]
      exact mul_pos (hD x hx) (mul_pos (hpos x hx).1 (hpos x hx).2.2)
    · simp only [map_mul, mul_ne_zero_iff] at hx
      simp only [map_mul, aeval_X, h K x hx.1, (hval K x hx.2.1).2.2]
      rw [div_mul_div_comm, mul_left_comm (aeval x N), mul_left_comm (aeval x D),
        mul_div_mul_left _ _ hx.2.1]

variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
/-- A relabelled run is positive rational. -/
private theorem isPositiveRational_relabelled (ε : Matrix I I ℤ) (ks : List I) (e : J → I)
    (j : J) : IsPositiveRational fun _ _ _ x => xMutationRun ε ks x (e j) :=
  isPositiveRational_run ks ε (fun a _ _ _ x => x a) IsPositiveRational.coord (e j)

/-- Two runs, the second in the names of the seed after the first, are one run. -/
theorem xMutationRun_append_relabel {K : Type*} [Field K] {ε : Matrix I I ℤ} {ε' : Matrix J J ℤ}
    {ks : List I} {e : J ≃ I} (hε : ∀ a b, ks.foldl (matrixMutation id) ε (e a) (e b) = ε' a b)
    (ls : List J) (x : I → K) (j : J) :
    xMutationRun ε (ks ++ ls.map e) x (e j) =
      xMutationRun ε' ls (fun a => xMutationRun ε ks x (e a)) j := by
  rw [xMutationRun_append, xMutationRun_injective e.injective ls hε]

omit [DecidableEq I] [DecidableEq J] in
/-- A statement that holds generically holds generically after positive rational functions whose
values at the positive points are all the positive points. -/
theorem HoldsGenerically.comp_positiveRational [Finite J]
    {P : ∀ (K : Type) [Field K] [CharZero K], (J → K) → Prop} (h : HoldsGenerically P)
    {g : J → ∀ (K : Type) [Field K] [CharZero K], (I → K) → K}
    (hg : ∀ j, IsPositiveRational (g j))
    (hsurj : ∀ y : J → ℝ, (∀ j, 0 < y j) →
      ∃ x : I → ℝ, (∀ i, 0 < x i) ∧ ∀ j, g j ℝ x = y j) :
    HoldsGenerically fun K _ _ x => (∀ j, g j K x ≠ 0) ∧ P K fun j => g j K x := by
  cases nonempty_fintype J
  obtain ⟨q, hq, hP⟩ := h
  choose q' N' D' hpos hval using hg
  obtain ⟨N, D, hD, hqval⟩ :=
    exists_aeval_eq_div (g := g) (fun j => ⟨q' j, N' j, D' j, hpos j, hval j⟩) q
  obtain ⟨y, hy, hqy⟩ :=
    exists_mem_aeval_ne_zero hq (fun _ => Set.Ioi (0 : ℝ)) fun _ => Set.Ioi_infinite 0
  obtain ⟨x₀, hx₀, hgx₀⟩ := hsurj y hy
  have hN : aeval x₀ N ≠ 0 := fun h0 => hqy (by
    have := hqval ℝ x₀ (hD x₀ hx₀).ne'
    rw [h0, zero_div, funext hgx₀] at this
    exact this)
  refine ⟨(∏ j, q' j) * (D * N), fun h0 => ?_, fun K _ _ x hx hqx => ?_⟩
  · have h1 : 0 < ∏ j, aeval x₀ (q' j) := Finset.prod_pos fun j _ => (hpos j x₀ hx₀).1
    have := congrArg (aeval x₀) h0
    rw [map_zero, map_mul, map_mul, map_prod] at this
    exact mul_ne_zero h1.ne' (mul_ne_zero (hD x₀ hx₀).ne' hN) this
  · rw [map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
      Finset.prod_ne_zero_iff] at hqx
    have hne : ∀ j, g j K x ≠ 0 := fun j => by
      obtain ⟨h2, h3, h4⟩ := hval j K x (hqx.1 j (Finset.mem_univ j))
      exact h4.trans_ne (div_ne_zero h2 h3)
    refine ⟨hne, hP K _ hne ?_⟩
    rw [hqval K x hqx.2.1]
    exact div_ne_zero hqx.2.2 hqx.2.1

omit [DecidableEq J] in
/-- **A statement that holds generically holds generically after a run.** -/
theorem HoldsGenerically.comp_run [Finite J]
    {P : ∀ (K : Type) [Field K] [CharZero K], (J → K) → Prop} (h : HoldsGenerically P)
    (ε : Matrix I I ℤ) (ks : List I) (e : J ≃ I) :
    HoldsGenerically fun K _ _ x =>
      (∀ j, xMutationRun ε ks x (e j) ≠ 0) ∧ P K fun j => xMutationRun ε ks x (e j) := by
  refine h.comp_positiveRational (isPositiveRational_relabelled ε ks e) fun y hy => ?_
  -- a positive point that the run sends to `y`
  have hy' : ∀ i, 0 < y (e.symm i) := fun i => hy _
  refine ⟨xMutationRun (ks.foldl (matrixMutation id) ε) ks.reverse fun i => y (e.symm i),
    xMutationRun_pos _ _ hy', fun j => ?_⟩
  have := congrFun (xMutationRun_reverse ks.reverse (ks.foldl (matrixMutation id) ε) hy') (e j)
  rw [List.reverse_reverse] at this
  rwa [foldl_matrixMutation_reverse, e.symm_apply_apply] at this

/-- **A run is inverted by a run**: in the names of the last seed, the reversed list leads back
generically. -/
theorem holdsGenerically_run_inverse [Finite I] {ε : Matrix I I ℤ} {ε' : Matrix J J ℤ}
    {ks : List I} {e : J ≃ I} (hε : ∀ a b, ks.foldl (matrixMutation id) ε (e a) (e b) = ε' a b) :
    HoldsGenerically fun _ _ _ x => ∀ i,
      xMutationRun ε' (ks.reverse.map e.symm) (fun a => xMutationRun ε ks x (e a)) (e.symm i) =
        x i := by
  refine HoldsGenerically.forall_finite fun i => ?_
  have hrw : ∀ {K : Type} [Field K] (x : I → K),
      xMutationRun ε' (ks.reverse.map e.symm) (fun a => xMutationRun ε ks x (e a)) (e.symm i) =
        xMutationRun ε (ks ++ ks.reverse) x i := fun {K} _ x => by
    rw [← xMutationRun_append_relabel hε]
    simp [List.map_map, Function.comp_def]
  obtain ⟨q, hq, hval⟩ := IsPositiveRational.exists_eq_of_pos
    (isPositiveRational_run (ks ++ ks.reverse) ε (fun a _ _ _ x => x a) IsPositiveRational.coord i)
    (IsPositiveRational.coord i) fun x hx => by
      rw [xMutationRun_append, xMutationRun_reverse ks ε hx]
  exact ⟨q, hq, fun K _ _ x _ hqx => (hrw x).trans (hval K x hqx)⟩

namespace HoldsGenerically

variable {ε : Matrix I I ℤ} {ε' : Matrix J J ℤ} {ks : List I} {e : J ≃ I}
  {R : ∀ (K : Type) [Field K] [CharZero K], (I → K) → (J → K) → Prop}

/-- **Composition of runs**: relations that follow two runs in turn, composed, follow the joint
run. -/
theorem comp_along [Finite J] {L : Type*}
    {R' : ∀ (K : Type) [Field K] [CharZero K], (J → K) → (L → K) → Prop}
    {R'' : ∀ (K : Type) [Field K] [CharZero K], (I → K) → (L → K) → Prop}
    {ls : List J} {e' : L ≃ J}
    (hε : ∀ a b, ks.foldl (matrixMutation id) ε (e a) (e b) = ε' a b)
    (h : HoldsGenerically fun K _ _ x => R K x fun j => xMutationRun ε ks x (e j))
    (h' : HoldsGenerically fun K _ _ y => R' K y fun l => xMutationRun ε' ls y (e' l))
    (hcomp : ∀ (K : Type) [Field K] [CharZero K] (x : I → K) (y : J → K) (z : L → K),
      (∀ i, x i ≠ 0) → (∀ j, y j ≠ 0) → R K x y → R' K y z → R'' K x z) :
    HoldsGenerically fun K _ _ x =>
      R'' K x fun l => xMutationRun ε (ks ++ ls.map e) x ((e'.trans e) l) := by
  refine (h.and (h'.comp_run ε ks e)).mono fun K _ _ x hx hR => ?_
  refine hcomp K x _ _ hx hR.2.1 hR.1 ?_
  simpa [xMutationRun_append_relabel hε] using hR.2.2

/-- **The inverse of a run**: the converse relation follows the run made backwards. -/
theorem symm_along [Finite I] [Finite J]
    {R' : ∀ (K : Type) [Field K] [CharZero K], (J → K) → (I → K) → Prop}
    (hε : ∀ a b, ks.foldl (matrixMutation id) ε (e a) (e b) = ε' a b)
    (h : HoldsGenerically fun K _ _ x => R K x fun j => xMutationRun ε ks x (e j))
    (hsymm : ∀ (K : Type) [Field K] [CharZero K] (x : I → K) (y : J → K), (∀ i, x i ≠ 0) →
      R K x y → R' K y x) :
    HoldsGenerically fun K _ _ y =>
      R' K y fun i => xMutationRun ε' (ks.reverse.map e.symm) y (e.symm i) := by
  refine ((h.comp_run ε' (ks.reverse.map e.symm) e.symm).and
    (holdsGenerically_run_inverse (ε' := ε) (ks := ks.reverse.map e.symm) (e := e.symm)
      (ε := ε') fun a b => ?_)).mono fun K _ _ y _ hy => ?_
  · rw [foldl_matrixMutation_injective e.symm.injective ks.reverse
      (ε' := ks.foldl (matrixMutation id) ε) fun c d => by rw [← hε]; simp,
      foldl_matrixMutation_reverse]
  have hrun : (fun j => xMutationRun ε ks
      (fun i => xMutationRun ε' (ks.reverse.map e.symm) y (e.symm i)) (e j)) = y :=
    funext fun j => by
    simpa [List.map_map, Function.comp_def, List.map_reverse] using hy.2 j
  have := hsymm K _ _ hy.1.1 hy.1.2
  rwa [hrun] at this

end HoldsGenerically

end GarsideBaxter.DonaldsonThomas
