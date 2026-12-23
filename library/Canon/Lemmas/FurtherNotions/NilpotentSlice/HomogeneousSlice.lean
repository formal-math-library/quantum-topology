import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Homogeneous slices at a nilpotent matrix with equal Jordan blocks

Let `N` be the matrix of blocks with identities just above the diagonal.  A complement of the
commutators with `N` that is graded by the block diagonals is the direction of a homogeneous slice
through `N`.  Every matrix that differs from `N` on and below the diagonal only is conjugate to one
point of the slice by one lower unitriangular matrix, and both depend polynomially on it.  So two
homogeneous slices through `N` are isomorphic by a map that moves points within their orbits and
respects the contracting action.

## Main results

* `FurtherNotions.NilpotentSlice.exists_conj`, `FurtherNotions.NilpotentSlice.conj_unique`.
* `FurtherNotions.NilpotentSlice.exists_isomorphism`.
-/

open Matrix Finset

namespace FurtherNotions.NilpotentSlice

variable {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}

/-- The square complex matrices made of `n × n` blocks with the index set `β`. -/
abbrev Blocks (n : ℕ) (β : Type*) : Type _ := Matrix (Fin n × β) (Fin n × β) ℂ

/-- The nilpotent matrix whose blocks just above the diagonal are identities. -/
def shift (n : ℕ) (β : Type*) [DecidableEq β] : Blocks n β :=
  Matrix.of fun p q => if p.1.val + 1 = q.1.val ∧ p.2 = q.2 then 1 else 0

omit [Fintype β] in
theorem shift_apply (p q : Fin n × β) :
    shift n β p q = if p.1.val + 1 = q.1.val ∧ p.2 = q.2 then 1 else 0 := rfl

section Lower

/-- The matrices that vanish above the `k`-th block diagonal, counted downwards. -/
def lower (n : ℕ) (β : Type*) (k : ℕ) : Submodule ℂ (Blocks n β) where
  carrier := {M | ∀ p q, p.1.val < q.1.val + k → M p q = 0}
  add_mem' := fun ha hb p q h => by rw [Matrix.add_apply, ha p q h, hb p q h, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ ha p q h => by rw [Matrix.smul_apply, ha p q h, smul_zero]

omit [Fintype β] [DecidableEq β] in
theorem lower_anti {k l : ℕ} (h : k ≤ l) : lower n β l ≤ lower n β k :=
  fun _ hM p q hp => hM p q (by omega)

omit [Fintype β] [DecidableEq β] in
theorem eq_zero_of_mem_lower {M : Blocks n β} (h : M ∈ lower n β n) : M = 0 :=
  Matrix.ext fun p q => h p q (by omega)

omit [DecidableEq β] in
theorem mul_mem_lower {k l : ℕ} {A B : Blocks n β} (hA : A ∈ lower n β k) (hB : B ∈ lower n β l) :
    A * B ∈ lower n β (k + l) := by
  intro p q h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rcases Nat.lt_or_ge p.1.val (r.1.val + k) with hp | hp
  · rw [hA p r hp, zero_mul]
  · rw [hB r q (by omega), mul_zero]

theorem shift_mul_mem_lower {k : ℕ} {A : Blocks n β} (hA : A ∈ lower n β (k + 1)) :
    shift n β * A ∈ lower n β k := by
  intro p q h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : p.1.val + 1 = r.1.val ∧ p.2 = r.2
  · rw [hA r q (by omega), mul_zero]
  · rw [shift_apply, if_neg hr, zero_mul]

theorem mul_shift_mem_lower {k : ℕ} {A : Blocks n β} (hA : A ∈ lower n β (k + 1)) :
    A * shift n β ∈ lower n β k := by
  intro p q h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : r.1.val + 1 = q.1.val ∧ r.2 = q.2
  · rw [hA p r (by omega), zero_mul]
  · rw [shift_apply, if_neg hr, mul_zero]

/-- The part of a matrix from the `k`-th block diagonal downwards. -/
def lowerPart (k : ℕ) : Blocks n β →ₗ[ℂ] Blocks n β where
  toFun M := Matrix.of fun p q => if q.1.val + k ≤ p.1.val then M p q else 0
  map_add' A B := by ext p q; by_cases h : q.1.val + k ≤ p.1.val <;> simp [h]
  map_smul' c A := by ext p q; by_cases h : q.1.val + k ≤ p.1.val <;> simp [h]

omit [Fintype β] [DecidableEq β] in
theorem lowerPart_apply (k : ℕ) (M : Blocks n β) (p q : Fin n × β) :
    lowerPart k M p q = if q.1.val + k ≤ p.1.val then M p q else 0 := rfl

omit [Fintype β] [DecidableEq β] in
theorem lowerPart_mem_lower (k : ℕ) (M : Blocks n β) : lowerPart k M ∈ lower n β k :=
  fun p q h => by rw [lowerPart_apply, if_neg (by omega)]

omit [Fintype β] [DecidableEq β] in
theorem lowerPart_eq_self {k : ℕ} {M : Blocks n β} (h : M ∈ lower n β k) : lowerPart k M = M := by
  ext p q
  rw [lowerPart_apply]
  split
  · rfl
  · exact (h p q (by omega)).symm

/-- Commutators with the nilpotent matrix respect the block diagonals. -/
theorem lowerPart_commutator (k : ℕ) (u : Blocks n β) :
    lowerPart k (u * shift n β - shift n β * u) =
      lowerPart (k + 1) u * shift n β - shift n β * lowerPart (k + 1) u := by
  ext p q
  simp only [lowerPart_apply, Matrix.sub_apply, Matrix.mul_apply]
  have h1 : ∀ r : Fin n × β, (if r.1.val + (k + 1) ≤ p.1.val then u p r else 0) * shift n β r q =
      if q.1.val + k ≤ p.1.val then u p r * shift n β r q else 0 := by
    intro r
    by_cases hr : r.1.val + 1 = q.1.val ∧ r.2 = q.2
    · by_cases hk : q.1.val + k ≤ p.1.val
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk, if_neg (by omega), zero_mul]
    · rw [shift_apply, if_neg hr]; simp
  have h2 : ∀ r : Fin n × β, shift n β p r * (if q.1.val + (k + 1) ≤ r.1.val then u r q else 0) =
      if q.1.val + k ≤ p.1.val then shift n β p r * u r q else 0 := by
    intro r
    by_cases hr : p.1.val + 1 = r.1.val ∧ p.2 = r.2
    · by_cases hk : q.1.val + k ≤ p.1.val
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk, if_neg (by omega), mul_zero]
    · rw [shift_apply, if_neg hr]; simp
  rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_congr rfl fun r _ => h2 r]
  split <;> simp

theorem mul_shift_apply (u : Blocks n β) (p : Fin n × β) (j : Fin n) (b : β)
    (hj : j.val + 1 < n) : (u * shift n β) p (⟨j.val + 1, hj⟩, b) = u p (j, b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, b)]
  · simp [shift_apply]
  · rintro ⟨i, a⟩ - hne
    rw [shift_apply, if_neg, mul_zero]
    rintro ⟨h, rfl⟩
    exact hne (Prod.ext (Fin.ext (by simpa using h)) rfl)
  · exact fun h => absurd (Finset.mem_univ _) h

theorem shift_mul_apply (u : Blocks n β) (i : Fin n) (a : β) (q : Fin n × β)
    (hi : i.val + 1 < n) : (shift n β * u) (i, a) q = u (⟨i.val + 1, hi⟩, a) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨i.val + 1, hi⟩, a)]
  · simp [shift_apply]
  · rintro ⟨j, b⟩ - hne
    rw [shift_apply, if_neg, zero_mul]
    rintro ⟨h, rfl⟩
    exact hne (Prod.ext (Fin.ext (by simpa using h.symm)) rfl)
  · exact fun h => absurd (Finset.mem_univ _) h

theorem shift_mul_last (u : Blocks n β) (i : Fin n) (a : β) (q : Fin n × β)
    (hi : n ≤ i.val + 1) : (shift n β * u) (i, a) q = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [shift_apply, if_neg, zero_mul]
  rintro ⟨h, -⟩
  have := r.1.isLt
  simp only at h
  omega

/-- Below the diagonal only zero commutes with the nilpotent matrix. -/
theorem eq_zero_of_commutator_eq_zero {u : Blocks n β} (hu : u ∈ lower n β 1)
    (h : u * shift n β - shift n β * u = 0) : u = 0 := by
  have key : ∀ (d : ℕ) (i j : Fin n) a b, n ≤ i.val + d → u (i, a) (j, b) = 0 := by
    intro d
    induction d with
    | zero => exact fun i j a b hd => absurd i.isLt (by omega)
    | succ d ih =>
      intro i j a b hd
      rcases Nat.lt_or_ge i.val (j.val + 1) with hij | hij
      · exact hu _ _ hij
      have hj : j.val + 1 < n := by have := i.isLt; omega
      have h1 := congrFun (congrFun h (i, a)) (⟨j.val + 1, hj⟩, b)
      rw [Matrix.sub_apply, mul_shift_apply, Matrix.zero_apply, sub_eq_zero] at h1
      rw [h1]
      rcases Nat.lt_or_ge (i.val + 1) n with hi | hi
      · rw [shift_mul_apply _ _ _ _ hi]
        exact ih _ _ _ _ (by simp only; omega)
      · exact shift_mul_last _ _ _ _ hi
  ext ⟨i, a⟩ ⟨j, b⟩
  exact key n i j a b (by omega)

end Lower

section Polynomial

/-- The entries of the value are polynomials in the entries of the argument. -/
def IsPolynomialMap (f : Blocks n β → Blocks n β) : Prop :=
  ∀ p q, ∃ F : MvPolynomial ((Fin n × β) × (Fin n × β)) ℂ,
    ∀ M, f M p q = MvPolynomial.eval (fun e => M e.1 e.2) F

omit [Fintype β] [DecidableEq β] in
theorem isPolynomialMap_id : IsPolynomialMap (fun M : Blocks n β => M) :=
  fun p q => ⟨MvPolynomial.X (p, q), fun M => by simp⟩

omit [Fintype β] [DecidableEq β] in
theorem isPolynomialMap_const (A : Blocks n β) : IsPolynomialMap fun _ : Blocks n β => A :=
  fun p q => ⟨MvPolynomial.C (A p q), fun M => by simp⟩

variable {f g : Blocks n β → Blocks n β}

omit [Fintype β] [DecidableEq β] in
theorem IsPolynomialMap.add (hf : IsPolynomialMap f) (hg : IsPolynomialMap g) :
    IsPolynomialMap fun M => f M + g M := fun p q => by
  obtain ⟨F, hF⟩ := hf p q
  obtain ⟨G, hG⟩ := hg p q
  exact ⟨F + G, fun M => by rw [map_add, ← hF, ← hG]; rfl⟩

omit [Fintype β] [DecidableEq β] in
theorem IsPolynomialMap.sub (hf : IsPolynomialMap f) (hg : IsPolynomialMap g) :
    IsPolynomialMap fun M => f M - g M := fun p q => by
  obtain ⟨F, hF⟩ := hf p q
  obtain ⟨G, hG⟩ := hg p q
  exact ⟨F - G, fun M => by rw [map_sub, ← hF, ← hG]; rfl⟩

omit [DecidableEq β] in
theorem IsPolynomialMap.mul (hf : IsPolynomialMap f) (hg : IsPolynomialMap g) :
    IsPolynomialMap fun M => f M * g M := fun p q => by
  choose F hF using hf
  choose G hG using hg
  exact ⟨∑ r, F p r * G r q, fun M => by simp [Matrix.mul_apply, hF, hG]⟩

theorem IsPolynomialMap.linear (L : Blocks n β →ₗ[ℂ] Blocks n β) (hf : IsPolynomialMap f) :
    IsPolynomialMap fun M => L (f M) := fun p q => by
  choose F hF using hf
  refine ⟨∑ i, ∑ j, MvPolynomial.C (L (Matrix.single i j 1) p q) * F i j, fun M => ?_⟩
  change L (f M) p q = _
  conv_lhs => rw [Matrix.matrix_eq_sum_single (f M)]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, Matrix.sum_apply, ← hF]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (f M i j) = f M i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul,
    mul_comm]

end Polynomial

/-- The direction of a homogeneous slice through the nilpotent matrix: a complement of the
commutators with it that is graded by the block diagonals. -/
structure IsSliceDirection (D : Submodule ℂ (Blocks n β)) : Prop where
  /-- The directions vanish above the diagonal. -/
  le : D ≤ lower n β 0
  /-- The parts of a direction on the block diagonals are directions. -/
  lowerPart_mem : ∀ k, ∀ d ∈ D, lowerPart k d ∈ D
  /-- The commutators and the directions span the matrices. -/
  exists_commutator_add : ∀ R, ∃ u, ∃ d ∈ D, R = u * shift n β - shift n β * u + d
  /-- Only zero is both a commutator and a direction. -/
  commutator_eq_zero : ∀ u, u * shift n β - shift n β * u ∈ D → u * shift n β - shift n β * u = 0

namespace IsSliceDirection

variable {D : Submodule ℂ (Blocks n β)}

/-- A commutator and a direction are as low as their sum. -/
theorem mem_lower (hD : IsSliceDirection D) {k : ℕ} {u d : Blocks n β} (hu : u ∈ lower n β 1)
    (hd : d ∈ D) (h : u * shift n β - shift n β * u + d ∈ lower n β k) :
    u ∈ lower n β (k + 1) ∧ d ∈ lower n β k := by
  have h1 := lowerPart_eq_self h
  rw [map_add, lowerPart_commutator] at h1
  have h2 : (u - lowerPart (k + 1) u) * shift n β - shift n β * (u - lowerPart (k + 1) u) =
      lowerPart k d - d := by
    rw [sub_mul, mul_sub, ← sub_eq_zero, ← neg_eq_zero, ← sub_eq_zero.2 h1]
    abel
  have h3 := hD.commutator_eq_zero (u - lowerPart (k + 1) u)
    (by rw [h2]; exact D.sub_mem (hD.lowerPart_mem k d hd) hd)
  have h4 := eq_zero_of_commutator_eq_zero
    ((lower n β 1).sub_mem hu (lower_anti (by omega) (lowerPart_mem_lower (k + 1) u))) h3
  rw [h2, sub_eq_zero] at h3
  rw [sub_eq_zero] at h4
  exact ⟨h4 ▸ lowerPart_mem_lower _ _, h3 ▸ lowerPart_mem_lower _ _⟩

/-- The decomposition into a commutator and a direction is linear and respects the diagonals. -/
theorem exists_solution (hD : IsSliceDirection D) :
    ∃ P Q : Blocks n β →ₗ[ℂ] Blocks n β, ∀ k, ∀ R ∈ lower n β k,
      P R ∈ lower n β (k + 1) ∧ Q R ∈ D ∧ Q R ∈ lower n β k ∧
        R = P R * shift n β - shift n β * P R + Q R := by
  let F : Blocks n β × D →ₗ[ℂ] Blocks n β :=
    { toFun := fun x => x.1 * shift n β - shift n β * x.1 + x.2
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
        noncomm_ring
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply,
          smul_mul_assoc, mul_smul_comm, smul_sub, smul_add] }
  have hF : Function.Surjective F := fun R => by
    obtain ⟨u, d, hd, h⟩ := hD.exists_commutator_add R
    exact ⟨(u, ⟨d, hd⟩), h.symm⟩
  obtain ⟨g, hg⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hF)
  refine ⟨(lowerPart 1).comp ((LinearMap.fst ℂ _ _).comp g),
    (lowerPart 0).comp (D.subtype.comp ((LinearMap.snd ℂ _ _).comp g)), fun k R hR => ?_⟩
  have h0 : R = lowerPart 1 (g R).1 * shift n β - shift n β * lowerPart 1 (g R).1 +
      lowerPart 0 (g R).2.1 := by
    have h := LinearMap.congr_fun hg R
    have h' : (g R).1 * shift n β - shift n β * (g R).1 + (g R).2.1 = R := h
    have h'' := congrArg (lowerPart 0) h'
    rw [map_add, lowerPart_commutator, lowerPart_eq_self (lower_anti (Nat.zero_le k) hR)] at h''
    exact h''.symm
  have hm := hD.lowerPart_mem 0 _ (g R).2.2
  obtain ⟨h1, h2⟩ := hD.mem_lower (lowerPart_mem_lower 1 (g R).1) hm (h0 ▸ hR)
  exact ⟨h1, hm, h2, h0⟩

/-- Every matrix that differs from the nilpotent one on and below the diagonal only is conjugate
to a point of the slice by a lower unitriangular matrix; both are polynomials in the matrix. -/
theorem exists_conj (hD : IsSliceDirection D) :
    ∃ U S : Blocks n β → Blocks n β, IsPolynomialMap U ∧ IsPolynomialMap S ∧
      ∀ M, M - shift n β ∈ lower n β 0 → U M ∈ lower n β 1 ∧ S M ∈ D ∧
        M * (1 + U M) = (1 + U M) * (shift n β + S M) := by
  obtain ⟨P, Q, hPQ⟩ := hD.exists_solution
  have key : ∀ k, ∃ U S : Blocks n β → Blocks n β, IsPolynomialMap U ∧ IsPolynomialMap S ∧
      ∀ M, M - shift n β ∈ lower n β 0 → U M ∈ lower n β 1 ∧ S M ∈ D ∧ S M ∈ lower n β 0 ∧
        M * (1 + U M) - (1 + U M) * (shift n β + S M) ∈ lower n β k := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => 0, fun _ => 0, isPolynomialMap_const 0, isPolynomialMap_const 0,
        fun M hM => ⟨zero_mem _, zero_mem _, zero_mem _, ?_⟩⟩
      simpa using hM
    | succ k ih =>
      obtain ⟨U, S, hU, hS, h⟩ := ih
      have hR : IsPolynomialMap fun M => M * (1 + U M) - (1 + U M) * (shift n β + S M) :=
        (isPolynomialMap_id.mul ((isPolynomialMap_const 1).add hU)).sub
          (((isPolynomialMap_const 1).add hU).mul ((isPolynomialMap_const _).add hS))
      refine ⟨_, _, hU.add (hR.linear P), hS.add (hR.linear Q), fun M hM => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := h M hM
      set r := M * (1 + U M) - (1 + U M) * (shift n β + S M) with hr
      obtain ⟨h5, h6, h7, h8⟩ := hPQ k r h4
      refine ⟨add_mem h1 (lower_anti (by omega) h5), add_mem h2 h6,
        add_mem h3 (lower_anti (Nat.zero_le k) h7), ?_⟩
      have e : M * (1 + (U M + P r)) - (1 + (U M + P r)) * (shift n β + (S M + Q r)) =
          (M - shift n β) * P r - P r * (S M + Q r) - U M * Q r := by
        have e1 : M * (1 + (U M + P r)) - (1 + (U M + P r)) * (shift n β + (S M + Q r)) =
            r - (P r * shift n β - shift n β * P r + Q r) +
              ((M - shift n β) * P r - P r * (S M + Q r) - U M * Q r) := by
          rw [hr]; noncomm_ring
        rw [e1, ← h8, sub_self, zero_add]
      rw [e]
      refine sub_mem (sub_mem ?_ ?_) ?_
      · simpa using mul_mem_lower hM h5
      · simpa using mul_mem_lower h5 (add_mem h3 (lower_anti (Nat.zero_le k) h7))
      · simpa [add_comm] using mul_mem_lower h1 h7
  obtain ⟨U, S, hU, hS, h⟩ := key n
  refine ⟨U, S, hU, hS, fun M hM => ?_⟩
  obtain ⟨h1, h2, -, h4⟩ := h M hM
  exact ⟨h1, h2, sub_eq_zero.1 (eq_zero_of_mem_lower h4)⟩

/-- Different points of the slice are not conjugate by lower unitriangular matrices, and only the
identity fixes a point. -/
theorem conj_unique (hD : IsSliceDirection D) {d d' v : Blocks n β} (hd : d ∈ D) (hd' : d' ∈ D)
    (hv : v ∈ lower n β 1) (h : (shift n β + d) * (1 + v) = (1 + v) * (shift n β + d')) :
    v = 0 ∧ d = d' := by
  have key : ∀ k, v ∈ lower n β (k + 1) := by
    intro k
    induction k with
    | zero => exact hv
    | succ k ih =>
      refine (hD.mem_lower (k := k + 1) hv (D.sub_mem hd' hd) ?_).1
      have e : v * shift n β - shift n β * v + (d' - d) = d * v - v * d' := by
        have h' := sub_eq_zero.2 h
        rw [← sub_eq_zero, ← neg_eq_zero, ← h']
        noncomm_ring
      rw [e]
      refine sub_mem ?_ ?_
      · simpa using mul_mem_lower (hD.le hd) ih
      · simpa using mul_mem_lower ih (hD.le hd')
  obtain rfl : v = 0 := eq_zero_of_mem_lower (lower_anti (Nat.le_succ n) (key n))
  exact ⟨rfl, by simpa using h⟩

end IsSliceDirection

section Scale

/-- The contracting action: the entries on the `k`-th block diagonal below the main one are
multiplied by `t ^ (k + 1)`. -/
noncomputable def scale (t : ℂ) (M : Blocks n β) : Blocks n β :=
  Matrix.of fun p q => t ^ (p.1.val + 1) * M p q * (t ^ q.1.val)⁻¹

omit [Fintype β] [DecidableEq β] in
theorem scale_apply (t : ℂ) (M : Blocks n β) (p q : Fin n × β) :
    scale t M p q = t ^ (p.1.val + 1) * M p q * (t ^ q.1.val)⁻¹ := rfl

variable {t : ℂ}

omit [Fintype β] in
theorem scale_shift (ht : t ≠ 0) : scale t (shift n β) = shift n β := by
  ext p q
  rw [scale_apply, shift_apply]
  split
  next h => rw [← h.1, mul_one, mul_inv_cancel₀ (pow_ne_zero _ ht)]
  next => simp

omit [Fintype β] [DecidableEq β] in
theorem scale_add (M M' : Blocks n β) : scale t (M + M') = scale t M + scale t M' := by
  ext p q
  simp only [scale_apply, Matrix.add_apply]
  ring

omit [DecidableEq β] in
theorem scale_mul (ht : t ≠ 0) (A B : Blocks n β) : t • scale t (A * B) = scale t A * scale t B := by
  ext p q
  simp only [scale_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := pow_ne_zero r.1.val ht
  field_simp
  ring

omit [Fintype β] in
theorem scale_one (ht : t ≠ 0) : scale t (1 : Blocks n β) = t • 1 := by
  ext p q
  rw [scale_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split
  next h =>
    subst h
    have := pow_ne_zero p.1.val ht
    field_simp
    ring
  next => simp

omit [Fintype β] [DecidableEq β] in
theorem scale_mem_lower {k : ℕ} {M : Blocks n β} (h : M ∈ lower n β k) : scale t M ∈ lower n β k :=
  fun p q hp => by rw [scale_apply, h p q hp]; simp

/-- The contracting action preserves the directions of a homogeneous slice. -/
theorem IsSliceDirection.scale_mem {D : Submodule ℂ (Blocks n β)} (hD : IsSliceDirection D)
    (ht : t ≠ 0) {d : Blocks n β} (hd : d ∈ D) : scale t d ∈ D := by
  have e : scale t d = ∑ k ∈ Finset.range n, t ^ (k + 1) • (lowerPart k d - lowerPart (k + 1) d) := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, lowerPart_apply, smul_eq_mul,
      scale_apply]
    rcases Nat.lt_or_ge p.1.val q.1.val with h | h
    · rw [hD.le hd p q (by omega)]
      simp
    · rw [Finset.sum_eq_single (p.1.val - q.1.val)]
      · rw [if_pos (by omega), if_neg (by omega), sub_zero,
          show p.1.val + 1 = (p.1.val - q.1.val + 1) + q.1.val by omega, pow_add]
        have := pow_ne_zero q.1.val ht
        field_simp
      · intro k _ hk
        rcases Nat.lt_or_ge p.1.val (q.1.val + k) with h' | h'
        · rw [if_neg (by omega), if_neg (by omega), sub_zero, mul_zero]
        · rw [if_pos h', if_pos (by omega), sub_self, mul_zero]
      · exact fun hk => absurd (Finset.mem_range.2 (by have := p.1.isLt; omega)) hk
  rw [e]
  exact D.sum_mem fun k _ => D.smul_mem _ (D.sub_mem (hD.lowerPart_mem k d hd)
    (hD.lowerPart_mem (k + 1) d hd))

end Scale

/-- The inverse of a lower unitriangular matrix is lower unitriangular. -/
theorem exists_inverse {v : Blocks n β} (hv : v ∈ lower n β 1) :
    ∃ w ∈ lower n β 1, (1 + v) * (1 + w) = 1 ∧ (1 + w) * (1 + v) = 1 := by
  have key : ∀ k, (-v) ^ k ∈ lower n β k := by
    intro k
    induction k with
    | zero =>
      intro p q h
      rw [pow_zero, Matrix.one_apply_ne]
      rintro rfl
      omega
    | succ k ih => exact pow_succ (-v) k ▸ mul_mem_lower ih (neg_mem hv)
  have h0 : (-v) ^ (n + 1) = 0 := eq_zero_of_mem_lower (lower_anti (Nat.le_succ n) (key (n + 1)))
  have e : 1 + ∑ k ∈ Finset.range n, (-v) ^ (k + 1) = ∑ k ∈ Finset.range (n + 1), (-v) ^ k := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
  refine ⟨∑ k ∈ Finset.range n, (-v) ^ (k + 1),
    sum_mem fun k _ => lower_anti (by omega) (key (k + 1)), ?_, ?_⟩
  · rw [e, ← sub_neg_eq_add, mul_neg_geom_sum, h0, sub_zero]
  · rw [e, ← sub_neg_eq_add, geom_sum_mul_neg, h0, sub_zero]

/-- A matrix is conjugate to one point of the slice only by lower unitriangular matrices. -/
theorem IsSliceDirection.eq_of_conj {D : Submodule ℂ (Blocks n β)} (hD : IsSliceDirection D)
    {M d d' v v' : Blocks n β} (hd : d ∈ D) (hd' : d' ∈ D) (hv : v ∈ lower n β 1)
    (hv' : v' ∈ lower n β 1) (h : M * (1 + v) = (1 + v) * (shift n β + d))
    (h' : M * (1 + v') = (1 + v') * (shift n β + d')) : d = d' := by
  obtain ⟨w, hw, h1, h2⟩ := exists_inverse hv
  have e : (1 : Blocks n β) + (w + v' + w * v') = (1 + w) * (1 + v') := by noncomm_ring
  refine (hD.conj_unique (v := w + v' + w * v') hd hd' (add_mem (add_mem hw hv')
    (lower_anti (by omega) (mul_mem_lower hw hv'))) ?_).2
  calc (shift n β + d) * (1 + (w + v' + w * v'))
      = (1 + w) * (1 + v) * (shift n β + d) * ((1 + w) * (1 + v')) := by rw [e, h2, one_mul]
    _ = (1 + w) * (M * (1 + v)) * ((1 + w) * (1 + v')) := by rw [h, mul_assoc (1 + w)]
    _ = (1 + w) * M * ((1 + v) * (1 + w)) * (1 + v') := by simp only [mul_assoc]
    _ = (1 + (w + v' + w * v')) * (shift n β + d') := by
      rw [h1, mul_one, mul_assoc, h', e, mul_assoc]

/-- **Homogeneous slices are isomorphic.** Between two homogeneous slices through the nilpotent
matrix there is an isomorphism, polynomial in both directions, that moves points within their
adjoint orbits and respects the contracting action. -/
theorem exists_isomorphism {D D' : Submodule ℂ (Blocks n β)} (hD : IsSliceDirection D)
    (hD' : IsSliceDirection D') :
    ∃ f g : Blocks n β → Blocks n β, IsPolynomialMap f ∧ IsPolynomialMap g ∧
      Set.MapsTo f {M | M - shift n β ∈ D} {M | M - shift n β ∈ D'} ∧
      Set.MapsTo g {M | M - shift n β ∈ D'} {M | M - shift n β ∈ D} ∧
      Set.InvOn g f {M | M - shift n β ∈ D} {M | M - shift n β ∈ D'} ∧
      ∀ M, M - shift n β ∈ D → (∃ a : (Blocks n β)ˣ, f M = a * M * ↑a⁻¹) ∧
        ∀ t : ℂ, t ≠ 0 → f (scale t M) = scale t (f M) := by
  obtain ⟨U, S, hU, hS, h⟩ := hD.exists_conj
  obtain ⟨U', S', hU', hS', h'⟩ := hD'.exists_conj
  have inv : ∀ {D D' : Submodule ℂ (Blocks n β)} (_ : IsSliceDirection D)
      (_ : IsSliceDirection D') {U S U' S' : Blocks n β → Blocks n β}
      (_ : ∀ M, M - shift n β ∈ lower n β 0 → U M ∈ lower n β 1 ∧ S M ∈ D ∧
        M * (1 + U M) = (1 + U M) * (shift n β + S M))
      (_ : ∀ M, M - shift n β ∈ lower n β 0 → U' M ∈ lower n β 1 ∧ S' M ∈ D' ∧
        M * (1 + U' M) = (1 + U' M) * (shift n β + S' M)) (M : Blocks n β),
      M - shift n β ∈ D → shift n β + S (shift n β + S' M) = M := by
    intro D D' hD hD' U S U' S' h h' M hM
    obtain ⟨h1, h2, h3⟩ := h' M (hD.le hM)
    obtain ⟨h4, h5, h6⟩ := h (shift n β + S' M) (by simpa using hD'.le h2)
    have e := hD.eq_of_conj (M := M) (v := 0)
      (v' := U' M + U (shift n β + S' M) + U' M * U (shift n β + S' M)) hM h5 (zero_mem _)
      (add_mem (add_mem h1 h4) (lower_anti (by omega) (mul_mem_lower h1 h4))) (by simp) (by
        rw [show 1 + (U' M + U (shift n β + S' M) + U' M * U (shift n β + S' M)) =
          (1 + U' M) * (1 + U (shift n β + S' M)) by noncomm_ring, ← mul_assoc, h3, mul_assoc, h6,
          mul_assoc])
    rw [← e, add_sub_cancel]
  refine ⟨fun M => shift n β + S' M, fun M => shift n β + S M, (isPolynomialMap_const _).add hS',
    (isPolynomialMap_const _).add hS, fun M hM => ?_, fun M hM => ?_,
    ⟨fun M hM => inv hD hD' h h' M hM, fun M hM => inv hD' hD h' h M hM⟩, fun M hM => ?_⟩
  · simpa using (h' M (hD.le hM)).2.1
  · simpa using (h M (hD'.le hM)).2.1
  · obtain ⟨h1, h2, h3⟩ := h' M (hD.le hM)
    refine ⟨?_, fun t ht => ?_⟩
    · obtain ⟨w, -, hw, hw'⟩ := exists_inverse h1
      exact ⟨⟨1 + w, 1 + U' M, hw', hw⟩, by
        change shift n β + S' M = (1 + w) * M * (1 + U' M)
        rw [mul_assoc, h3, ← mul_assoc, hw', one_mul]⟩
    · have hs : scale t M - shift n β = scale t (M - shift n β) := by
        have h0 := scale_add (t := t) (M - shift n β) (shift n β)
        rw [sub_add_cancel, scale_shift ht] at h0
        rw [h0, add_sub_cancel_right]
      obtain ⟨h4, h5, h6⟩ := h' (scale t M) (hs ▸ scale_mem_lower (hD.le hM))
      have e : scale t (1 + U' M) = t • (1 + t⁻¹ • scale t (U' M)) := by
        rw [scale_add, scale_one ht, smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul]
      have h7 := congrArg (fun A => t • scale t A) h3
      simp only [scale_mul ht] at h7
      rw [e, scale_add, scale_shift ht, mul_smul_comm, smul_mul_assoc] at h7
      change shift n β + S' (scale t M) = scale t (shift n β + S' M)
      rw [scale_add, scale_shift ht, hD'.eq_of_conj h5 (hD'.scale_mem ht h2) h4
        ((lower n β 1).smul_mem _ (scale_mem_lower h1)) h6 (smul_right_injective _ ht h7)]

end FurtherNotions.NilpotentSlice
