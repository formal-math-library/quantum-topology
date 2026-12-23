import Canon.Lemmas.FurtherNotions.NilpotentSlice.HomogeneousSlice
import Canon.Lemmas.Symplectic.NilpotentSlice.Transversality
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The block companion slice and the Jacobson–Morozov slice

The nilpotent matrix `N` with identity blocks just above the diagonal belongs to an explicit
`sl₂`-triple `(h, N, f)`.  The matrices that commute with `f` are the direction of the
Jacobson–Morozov slice at `N`, those supported in the first block column that of the companion
slice.  Both are homogeneous slices, so they are isomorphic within the adjoint orbits.

## Main results

* `FurtherNotions.NilpotentSlice.isSl2Triple`.
* `FurtherNotions.NilpotentSlice.exists_isomorphism_jacobsonMorozov`.
-/

open Matrix Finset
open scoped ComplexOrder

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherNotions.NilpotentSlice

section Adjoint

variable {ι : Type*} [Fintype ι]

/-- A commutator with a matrix that commutes with the adjoint matrix is zero. -/
theorem commutator_eq_zero_of_commute_conjTranspose {E u : Matrix ι ι ℂ}
    (h : (u * E - E * u) * Eᴴ = Eᴴ * (u * E - E * u)) : u * E - E * u = 0 := by
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  set z := u * E - E * u with hz
  have e : zᴴ * z = Eᴴ * uᴴ * z - uᴴ * (Eᴴ * z) := by
    rw [hz, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, sub_mul, ← hz, mul_assoc uᴴ]
  rw [e, ← h, trace_sub, mul_assoc, trace_mul_comm, mul_assoc, sub_self]

/-- Every matrix is the sum of a commutator with `E` and a matrix commuting with the adjoint. -/
theorem exists_commutator_add_commute_conjTranspose (E R : Matrix ι ι ℂ) :
    ∃ u d, d * Eᴴ = Eᴴ * d ∧ R = u * E - E * u + d := by
  let ad : Matrix ι ι ℂ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ := fun E =>
    LinearMap.mulRight ℂ E - LinearMap.mulLeft ℂ E
  have had : ∀ E u, ad E u = u * E - E * u := fun _ _ => rfl
  have h1 : ∀ E, Disjoint (LinearMap.range (ad E)) (LinearMap.ker (ad Eᴴ)) := by
    intro E
    refine Submodule.disjoint_def.2 ?_
    rintro _ ⟨u, rfl⟩ h
    rw [LinearMap.mem_ker, had, had, sub_eq_zero] at h
    exact commutator_eq_zero_of_commute_conjTranspose h
  have h2 := Submodule.finrank_add_finrank_le_of_disjoint (h1 E)
  have h3 := Submodule.finrank_add_finrank_le_of_disjoint (h1 Eᴴ)
  rw [conjTranspose_conjTranspose] at h3
  have h4 := (ad E).finrank_range_add_finrank_ker
  have h5 := (ad Eᴴ).finrank_range_add_finrank_ker
  have h6 : LinearMap.range (ad E) ⊔ LinearMap.ker (ad Eᴴ) = ⊤ := by
    refine Submodule.eq_top_of_disjoint _ _ ?_ (h1 E)
    omega
  obtain ⟨_, ⟨u, rfl⟩, d, hd, h⟩ := Submodule.mem_sup.1 (h6 ▸ Submodule.mem_top : R ∈ _)
  exact ⟨u, d, sub_eq_zero.1 (LinearMap.mem_ker.1 hd), h.symm⟩

end Adjoint

variable {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}

section Triple

/-- The lowering matrix of the `sl₂`-triple, with the blocks `i (n - i)` just below the diagonal. -/
def lowering (n : ℕ) (β : Type*) [DecidableEq β] : Blocks n β :=
  Matrix.of fun p q => if q.1.val + 1 = p.1.val ∧ q.2 = p.2 then (p.1.val : ℂ) * (n - p.1.val) else 0

/-- The semisimple matrix of the `sl₂`-triple, with the blocks `n - 1, n - 3, …, 1 - n`. -/
def weight (n : ℕ) (β : Type*) [DecidableEq β] : Blocks n β :=
  Matrix.diagonal fun p => (n : ℂ) - 1 - 2 * p.1.val

omit [Fintype β] in
theorem lowering_apply (p q : Fin n × β) : lowering n β p q =
    if q.1.val + 1 = p.1.val ∧ q.2 = p.2 then (p.1.val : ℂ) * (n - p.1.val) else 0 := rfl

theorem shift_mul_lowering : shift n β * lowering n β =
    Matrix.diagonal fun p => ((p.1.val : ℂ) + 1) * (n - (p.1.val + 1)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases Nat.lt_or_ge (i.val + 1) n with hi | hi
  · rw [shift_mul_apply _ _ _ _ hi, lowering_apply]
    by_cases h : (i, a) = (j, b)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp
    · rw [Matrix.diagonal_apply_ne _ h, if_neg]
      rintro ⟨h1, h2⟩
      exact h (Prod.ext (Fin.ext (by simpa using h1.symm)) h2.symm)
  · rw [shift_mul_last _ _ _ _ hi]
    by_cases h : (i, a) = (j, b)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have : (n : ℂ) = i.val + 1 := by
        exact_mod_cast (show n = i.val + 1 by have := i.isLt; omega)
      simp [this]
    · rw [Matrix.diagonal_apply_ne _ h]

theorem lowering_mul_shift : lowering n β * shift n β =
    Matrix.diagonal fun p => (p.1.val : ℂ) * (n - p.1.val) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases Nat.eq_zero_or_pos j.val with hj | hj
  · have h0 : (lowering n β * shift n β) (i, a) (j, b) = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [shift_apply, if_neg (by simp only; omega), mul_zero]
    rw [h0]
    by_cases h : (i, a) = (j, b)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [hj]
    · rw [Matrix.diagonal_apply_ne _ h]
  · have hj' : (⟨j.val - 1 + 1, by have := j.isLt; omega⟩ : Fin n) = j := Fin.ext (by simp only; omega)
    have h1 := mul_shift_apply (lowering n β) (i, a) ⟨j.val - 1, by have := j.isLt; omega⟩ b
      (by have := j.isLt; simp only; omega)
    simp only [hj'] at h1
    rw [h1, lowering_apply]
    by_cases h : (i, a) = (j, b)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [if_pos ⟨by simp only; omega, rfl⟩, Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ h, if_neg]
      rintro ⟨h1, h2⟩
      exact h (Prod.ext (Fin.ext (by simp only at h1 ⊢; omega)) h2.symm)

/-- The nilpotent matrix belongs to an `sl₂`-triple. -/
theorem isSl2Triple [Nonempty β] (hn : 2 ≤ n) :
    IsSl2Triple (weight n β) (shift n β) (lowering n β) where
  h_ne_zero h := by
    have h0 := congrFun (congrFun h (⟨0, by omega⟩, Classical.arbitrary β))
      (⟨0, by omega⟩, Classical.arbitrary β)
    rw [weight, Matrix.diagonal_apply_eq, Matrix.zero_apply] at h0
    have h1 : (n : ℂ) = 1 := by simpa [sub_eq_zero] using h0
    have : n = 1 := by exact_mod_cast h1
    omega
  lie_e_f := by
    rw [Ring.lie_def, shift_mul_lowering, lowering_mul_shift, Matrix.diagonal_sub, weight]
    congr 1
    funext p
    ring
  lie_h_e_nsmul := by
    ext p q
    rw [Ring.lie_def, weight, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, shift_apply]
    split
    next h =>
      rw [← h.1]
      push_cast
      simp
      ring
    next => simp
  lie_h_f_nsmul := by
    ext p q
    rw [Ring.lie_def, weight, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.neg_apply, Matrix.smul_apply, lowering_apply]
    split
    next h =>
      rw [← h.1]
      push_cast
      simp
      ring
    next => simp

end Triple

section Directions

/-- The matrices supported in the first block column. -/
def firstColumn (n : ℕ) (β : Type*) : Submodule ℂ (Blocks n β) where
  carrier := {M | ∀ p q, q.1.val ≠ 0 → M p q = 0}
  add_mem' := fun ha hb p q h => by rw [Matrix.add_apply, ha p q h, hb p q h, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ ha p q h => by rw [Matrix.smul_apply, ha p q h, smul_zero]

/-- The block companion matrices are a homogeneous slice. -/
theorem isSliceDirection_firstColumn : IsSliceDirection (firstColumn n β) where
  le := fun M hM p q h => hM p q (by omega)
  lowerPart_mem := fun k M hM p q h => by rw [lowerPart_apply, hM p q h, ite_self]
  exists_commutator_add := fun R => by
    obtain ⟨u, hu⟩ := Symplectic.NilpotentSlice.exists_sub_commutator_supported (shift n β)
      (fun i j a b _ => shift_apply _ _) R
    exact ⟨u, _, fun p q h => hu p q.1 q.2 h, (add_sub_cancel _ _).symm⟩
  commutator_eq_zero := fun u hu =>
    Symplectic.NilpotentSlice.commutator_eq_zero_of_supported (shift n β)
      (fun i j a b => shift_apply _ _) u fun p j b h => hu p (j, b) h

/-- The matrices that commute with the lowering matrix. -/
def lowestWeight (n : ℕ) (β : Type*) [Fintype β] [DecidableEq β] : Submodule ℂ (Blocks n β) where
  carrier := {M | lowering n β * M = M * lowering n β}
  add_mem' := fun {a b} ha hb => by
    change _ * (a + b) = (a + b) * _
    rw [mul_add, add_mul, show _ * a = _ from ha, show _ * b = _ from hb]
  zero_mem' := by change _ * 0 = 0 * _; rw [mul_zero, zero_mul]
  smul_mem' := fun c a ha => by
    change _ * (c • a) = (c • a) * _
    rw [mul_smul_comm, smul_mul_assoc, show _ * a = _ from ha]

/-- The entries of a product with the lowering matrix. -/
theorem lowering_mul_apply (M : Blocks n β) (j : Fin n) (b : β) (q : Fin n × β)
    (hj : j.val + 1 < n) : (lowering n β * M) (⟨j.val + 1, hj⟩, b) q =
      ((j.val : ℂ) + 1) * (n - (j.val + 1)) * M (j, b) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, b)]
  · rw [lowering_apply, if_pos ⟨rfl, rfl⟩]
    push_cast
    rfl
  · rintro ⟨i, a⟩ - hne
    rw [lowering_apply, if_neg, zero_mul]
    rintro ⟨h, rfl⟩
    exact hne (Prod.ext (Fin.ext (by simpa using h)) rfl)
  · exact fun h => absurd (Finset.mem_univ _) h

theorem lowering_mul_zero (M : Blocks n β) (i : Fin n) (a : β) (q : Fin n × β)
    (hi : i.val = 0) : (lowering n β * M) (i, a) q = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [lowering_apply, if_neg (by simp only; omega), zero_mul]

theorem mul_lowering_apply (M : Blocks n β) (p : Fin n × β) (j : Fin n) (b : β)
    (hj : j.val + 1 < n) : (M * lowering n β) p (j, b) =
      M p (⟨j.val + 1, hj⟩, b) * (((j.val : ℂ) + 1) * (n - (j.val + 1))) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨j.val + 1, hj⟩, b)]
  · rw [lowering_apply, if_pos ⟨rfl, rfl⟩]
    push_cast
    rfl
  · rintro ⟨i, a⟩ - hne
    rw [lowering_apply, if_neg, mul_zero]
    rintro ⟨h, rfl⟩
    exact hne (Prod.ext (Fin.ext (by simpa using h.symm)) rfl)
  · exact fun h => absurd (Finset.mem_univ _) h

theorem coefficient_ne_zero {j : ℕ} (hj : j + 1 < n) : ((j : ℂ) + 1) * (n - (j + 1)) ≠ 0 := by
  refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero j) (sub_ne_zero.2 ?_)
  exact_mod_cast hj.ne'

/-- Up to a diagonal change of basis the lowering matrix is the adjoint of the nilpotent one. -/
theorem exists_scaling (n : ℕ) (β : Type*) [Fintype β] [DecidableEq β] :
    ∃ S T : Blocks n β, S * T = 1 ∧ T * S = 1 ∧
      T * lowering n β * S = (T * shift n β * S)ᴴ := by
  have h0 : ∃ s : ℕ → ℝ, (∀ i, i < n → 0 < s i) ∧
      ∀ i, i + 1 < n → s (i + 1) ^ 2 = (i + 1) * (n - (i + 1)) * s i ^ 2 := by
    have hpos : ∀ k, k + 1 < n → (0 : ℝ) < (k + 1) * (n - (k + 1)) := fun k hk => by
      have : ((k : ℝ) + 1) < n := by exact_mod_cast hk
      exact mul_pos (by positivity) (by linarith)
    refine ⟨fun i => ∏ k ∈ Finset.range i, Real.sqrt ((k + 1) * (n - (k + 1))), fun i hi => ?_,
      fun i hi => ?_⟩
    · refine Finset.prod_pos fun k hk => Real.sqrt_pos.2 (hpos k ?_)
      have := Finset.mem_range.1 hk
      omega
    · simp only [Finset.prod_range_succ]
      rw [mul_pow, Real.sq_sqrt (hpos i hi).le, mul_comm]
  obtain ⟨s, hs, hs'⟩ := h0
  refine ⟨Matrix.diagonal fun p => (s p.1.val : ℂ), Matrix.diagonal fun p => (s p.1.val : ℂ)⁻¹,
    ?_, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hs _ p.1.isLt).ne')
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hs _ p.1.isLt).ne')
  · ext p q
    rw [Matrix.conjTranspose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.diagonal_mul, lowering_apply, shift_apply]
    split
    next h =>
      have h1 := hs' q.1.val (by have := p.1.isLt; omega)
      rw [h.1] at h1
      have h2 : ((s p.1.val : ℂ)) ^ 2 = (p.1.val : ℂ) * (n - p.1.val) * (s q.1.val : ℂ) ^ 2 := by
        have h3 := congrArg (fun x : ℝ => (x : ℂ)) h1
        push_cast at h3
        rw [← h.1]
        push_cast
        rw [h.1]
        exact h3
      have hp : (s p.1.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs _ p.1.isLt).ne'
      have hq : (s q.1.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs _ q.1.isLt).ne'
      simp only [mul_one, star_mul', star_inv₀, RCLike.star_def, Complex.conj_ofReal]
      field_simp
      linear_combination -h2
    next h => simp

/-- Commutators with the lowering matrix respect the block diagonals. -/
theorem lowerPart_commutator_lowering (k : ℕ) (M : Blocks n β) :
    lowerPart (k + 1) (lowering n β * M - M * lowering n β) =
      lowering n β * lowerPart k M - lowerPart k M * lowering n β := by
  ext p q
  simp only [lowerPart_apply, Matrix.sub_apply, Matrix.mul_apply]
  have h1 : ∀ r : Fin n × β, lowering n β p r * (if q.1.val + k ≤ r.1.val then M r q else 0) =
      if q.1.val + (k + 1) ≤ p.1.val then lowering n β p r * M r q else 0 := by
    intro r
    by_cases hr : r.1.val + 1 = p.1.val ∧ r.2 = p.2
    · by_cases hk : q.1.val + k ≤ r.1.val
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk, if_neg (by omega), mul_zero]
    · rw [lowering_apply, if_neg hr]; simp
  have h2 : ∀ r : Fin n × β, (if r.1.val + k ≤ p.1.val then M p r else 0) * lowering n β r q =
      if q.1.val + (k + 1) ≤ p.1.val then M p r * lowering n β r q else 0 := by
    intro r
    by_cases hr : q.1.val + 1 = r.1.val ∧ q.2 = r.2
    · by_cases hk : r.1.val + k ≤ p.1.val
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk, if_neg (by omega), zero_mul]
    · rw [lowering_apply, if_neg hr]; simp
  rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_congr rfl fun r _ => h2 r]
  split <;> simp

/-- The Jacobson–Morozov slice is a homogeneous slice. -/
theorem isSliceDirection_lowestWeight : IsSliceDirection (lowestWeight n β) where
  le := by
    intro M hM
    have h : lowering n β * M = M * lowering n β := hM
    have key : ∀ (i j : ℕ) (hi : i < n) (hj : j < n) a b, i < j →
        M (⟨i, hi⟩, a) (⟨j, hj⟩, b) = 0 := by
      intro i
      induction i with
      | zero =>
        intro j hi hj a b hij
        obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
        have h1 := congrFun (congrFun h (⟨0, hi⟩, a)) (⟨j, by omega⟩, b)
        rw [lowering_mul_zero _ _ _ _ rfl, mul_lowering_apply _ _ _ _ hj] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_right (coefficient_ne_zero hj)
      | succ i ih =>
        intro j hi hj a b hij
        obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
        have h1 := congrFun (congrFun h (⟨i + 1, hi⟩, a)) (⟨j, by omega⟩, b)
        have h2 := lowering_mul_apply M ⟨i, by omega⟩ a (⟨j, by omega⟩, b) hi
        have h3 := mul_lowering_apply M (⟨i + 1, hi⟩, a) ⟨j, by omega⟩ b hj
        rw [ih j (by omega) (by omega) a b (by omega), mul_zero] at h2
        exact (mul_eq_zero.1 (h3.symm.trans (h1.symm.trans h2))).resolve_right
          (coefficient_ne_zero hj)
    exact fun p q hpq => key p.1 q.1 p.1.isLt q.1.isLt p.2 q.2 (by omega)
  lowerPart_mem := fun k M hM => by
    have h := lowerPart_commutator_lowering k M
    rw [show lowering n β * M = M * lowering n β from hM, sub_self, map_zero] at h
    exact sub_eq_zero.1 h.symm
  exists_commutator_add := fun R => by
    obtain ⟨S, T, h1, h2, h3⟩ := exists_scaling n β
    obtain ⟨u, d, hd, h⟩ := exists_commutator_add_commute_conjTranspose (T * shift n β * S)
      (T * R * S)
    rw [← h3] at hd
    refine ⟨S * u * T, S * d * T, ?_, ?_⟩
    · change lowering n β * (S * d * T) = S * d * T * lowering n β
      calc lowering n β * (S * d * T) = (S * T) * lowering n β * S * d * T := by
            rw [h1, one_mul]; simp only [mul_assoc]
        _ = S * (T * lowering n β * S * d) * T := by simp only [mul_assoc]
        _ = S * d * T * lowering n β * (S * T) := by rw [← hd]; simp only [mul_assoc]
        _ = S * d * T * lowering n β := by rw [h1, mul_one]
    · calc R = (S * T) * R * (S * T) := by rw [h1, one_mul, mul_one]
        _ = S * (T * R * S) * T := by simp only [mul_assoc]
        _ = S * u * T * shift n β * (S * T) - (S * T) * shift n β * (S * u * T) + S * d * T := by
          rw [h]; noncomm_ring
        _ = _ := by rw [h1, one_mul, mul_one]
  commutator_eq_zero := fun u hu => by
    obtain ⟨S, T, h1, h2, h3⟩ := exists_scaling n β
    have h : lowering n β * (u * shift n β - shift n β * u) =
      (u * shift n β - shift n β * u) * lowering n β := hu
    have e : T * u * S * (T * shift n β * S) - T * shift n β * S * (T * u * S) =
        T * (u * shift n β - shift n β * u) * S := by
      calc T * u * S * (T * shift n β * S) - T * shift n β * S * (T * u * S)
          = T * u * (S * T) * shift n β * S - T * shift n β * (S * T) * u * S := by
            simp only [mul_assoc]
        _ = _ := by rw [h1]; noncomm_ring
    have h4 := commutator_eq_zero_of_commute_conjTranspose (E := T * shift n β * S)
      (u := T * u * S) (by
        rw [← h3, e]
        calc T * (u * shift n β - shift n β * u) * S * (T * lowering n β * S)
            = T * ((u * shift n β - shift n β * u) * (S * T) * lowering n β) * S := by
              simp only [mul_assoc]
          _ = T * (lowering n β * (S * T) * (u * shift n β - shift n β * u)) * S := by
            rw [h1, mul_one, mul_one, h]
          _ = _ := by simp only [mul_assoc])
    rw [e] at h4
    calc u * shift n β - shift n β * u
        = S * T * (u * shift n β - shift n β * u) * (S * T) := by rw [h1, one_mul, mul_one]
      _ = S * (T * (u * shift n β - shift n β * u) * S) * T := by simp only [mul_assoc]
      _ = 0 := by rw [h4, mul_zero, zero_mul]

end Directions

/-- **The companion slice and the Jacobson–Morozov slice are isomorphic**: there is an isomorphism,
polynomial in both directions, that moves points within their adjoint orbits, keeps the trace and
respects the contracting action. -/
theorem exists_isomorphism_jacobsonMorozov (n : ℕ) (β : Type*) [Fintype β] [DecidableEq β] :
    ∃ f g : Blocks n β → Blocks n β, IsPolynomialMap f ∧ IsPolynomialMap g ∧
      Set.BijOn f {M | M - shift n β ∈ firstColumn n β} {M | M - shift n β ∈ lowestWeight n β} ∧
      Set.InvOn g f {M | M - shift n β ∈ firstColumn n β} {M | M - shift n β ∈ lowestWeight n β} ∧
      ∀ M, M - shift n β ∈ firstColumn n β → (f M).trace = M.trace ∧
        (∃ a : (Blocks n β)ˣ, f M = a * M * ↑a⁻¹) ∧
          ∀ t : ℂ, t ≠ 0 → f (scale t M) = scale t (f M) := by
  obtain ⟨f, g, hf, hg, h1, h2, h3, h4⟩ :=
    exists_isomorphism (isSliceDirection_firstColumn (n := n) (β := β)) isSliceDirection_lowestWeight
  refine ⟨f, g, hf, hg, h3.bijOn h1 h2, h3, fun M hM => ⟨?_, h4 M hM⟩⟩
  obtain ⟨a, ha⟩ := (h4 M hM).1
  rw [ha, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

end FurtherNotions.NilpotentSlice
