import Canon.Lemmas.Links2.LambdaLattice.IterateTwoShift

/-!
# The 2-shift of a λ-lattice with a trace

The official 2-shift `Published2.LambdaLattice.twoShift` is that of a λ-lattice of commuting
squares, which needs no trace. A `LambdaLattice` `L` has a trace, and `L.toCommutingSquareLattice`
is the λ-lattice of commuting squares under it, with the same algebras `A i j`, projections `e k`
and modulus. On these lattices the following notions agree with the published one.

* `shift_eq_twoShift`: the map `LambdaLattice.shift` of the union is the published 2-shift on each
  `A i j`.
* `eq_shiftHom_iff`: `LambdaLattice.shiftHom` is the only homomorphism of star-algebras that is the
  published 2-shift on each `A i j`.
* `isShift_iff_eq_twoShift`: the relation `LambdaLattice.IsShift` between `x` in `A i j` and `y`
  says that `y` is the published 2-shift of `x`.

The relation is also defined for `x` outside `A i j`. Its meaning there is in `isShift_iff_exists`;
by `isShift_one_sub_e` it can relate such an `x` to an element that is not its 2-shift.
-/

namespace Published.Links.TwoShift

open Published2.LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  (L : LambdaLattice 𝔄)

/-- The products of consecutive Jones projections in the two definitions are the same. -/
theorem jonesWord_eq_asc (i m : ℕ) :
    jonesWord L.toCommutingSquareLattice i (i + m) = L.asc i m := by
  induction m with
  | zero => exact jonesWord_self
  | succ m ih => rw [← Nat.add_assoc, jonesWord_succ (Nat.le_add_right i m), ih]; rfl

/-- For `x` in `A i (i + m)` the relation `LambdaLattice.IsShift` holds between `x` and `y` exactly
when `y` is the value of `Published2.LambdaLattice.twoShift` at `x`. -/
theorem isShift_iff_eq_twoShift {i m : ℕ} (x : L.toCommutingSquareLattice.alg i (i + m)) (y : 𝔄) :
    L.IsShift i m x y ↔ y = twoShift L.toCommutingSquareLattice (Nat.le_add_right i m) x := by
  have h : (twoShift L.toCommutingSquareLattice (Nat.le_add_right i m) x : 𝔄) *
      jonesWord L.toCommutingSquareLattice i (i + m + 1) =
        jonesWord L.toCommutingSquareLattice i (i + m + 1) * x :=
    slide_mul_jonesWord (Nat.le_add_right i m) x
  have hw : jonesWord L.toCommutingSquareLattice i (i + m + 1) = L.asc i (m + 1) :=
    jonesWord_eq_asc L i (m + 1)
  rw [hw] at h
  have hS : L.IsShift i m x (twoShift L.toCommutingSquareLattice (Nat.le_add_right i m) x) :=
    ⟨Subtype.mem _, h⟩
  exact ⟨fun h' => h'.unique hS, fun h' => h' ▸ hS⟩

/-- For any `x` and `y` the relation `LambdaLattice.IsShift` says that `y` is the value of
`Published2.LambdaLattice.twoShift` at some `x'` in `A i (i + m)` with
`e (i + m + 1) * x = e (i + m + 1) * x'`. -/
theorem isShift_iff_exists {i m : ℕ} {x y : 𝔄} :
    L.IsShift i m x y ↔ ∃ x' : L.toCommutingSquareLattice.alg i (i + m),
      L.e (i + m + 1) * x = L.e (i + m + 1) * x' ∧
        y = twoShift L.toCommutingSquareLattice (Nat.le_add_right i m) x' := by
  constructor
  · intro h
    obtain ⟨x', hx'⟩ := (twoShift L.toCommutingSquareLattice (Nat.le_add_right i m)).surjective
      ⟨y, h.1⟩
    have hy : y = twoShift L.toCommutingSquareLattice (Nat.le_add_right i m) x' :=
      (congrArg Subtype.val hx').symm
    refine ⟨x', ?_, hy⟩
    have h' := congrArg (star (L.asc i (m + 1)) * ·)
      (h.2.symm.trans ((isShift_iff_eq_twoShift L x' y).2 hy).2)
    simp only [← mul_assoc, L.star_asc_mul_asc, smul_mul_assoc] at h'
    exact smul_right_injective 𝔄 (pow_ne_zero m L.inv_modulus_sq_ne_zero) h'
  · rintro ⟨x', hx, hy⟩
    obtain ⟨h₁, h₂⟩ := (isShift_iff_eq_twoShift L x' y).2 hy
    refine ⟨h₁, h₂.trans ?_⟩
    rw [← L.asc_mul_e, mul_assoc, mul_assoc, hx]

/-- The map `LambdaLattice.shift` is `Published2.LambdaLattice.twoShift` on each algebra `A i j`;
every element of the union is in some `A 0 n`. -/
theorem shift_eq_twoShift {i j : ℕ} (hij : i ≤ j) (x : L.toCommutingSquareLattice.alg i j) :
    L.shift x = twoShift L.toCommutingSquareLattice hij x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact L.shift_eq x.2 ((isShift_iff_eq_twoShift L x _).2 rfl)

/-- `LambdaLattice.shiftHom` is the only homomorphism of star-algebras that is
`Published2.LambdaLattice.twoShift` on each algebra `A i j`. -/
theorem eq_shiftHom_iff (φ : 𝔄 →⋆ₐ[ℂ] 𝔄) :
    φ = L.shiftHom ↔ ∀ (i j : ℕ) (hij : i ≤ j) (x : L.toCommutingSquareLattice.alg i j),
      φ x = twoShift L.toCommutingSquareLattice hij x := by
  constructor
  · rintro rfl i j hij x
    exact shift_eq_twoShift L hij x
  · intro h
    ext x
    obtain ⟨n, hn⟩ := L.exists_mem_alg x
    exact (h 0 n (Nat.zero_le n) ⟨x, hn⟩).trans
      (shift_eq_twoShift L (Nat.zero_le n) ⟨x, hn⟩).symm

/-- Outside `A i (i + m)` the relation `LambdaLattice.IsShift` is not the 2-shift: it holds between
`1 - e (i + m + 1)` and `0`, although, unless the modulus is `1`, the 2-shift of
`1 - e (i + m + 1)` is not `0`. -/
theorem isShift_one_sub_e (i m : ℕ) :
    L.IsShift i m (1 - L.e (i + m + 1)) 0 ∧
      (L.modulus ≠ 1 → L.shift (1 - L.e (i + m + 1)) ≠ 0) := by
  refine ⟨⟨zero_mem _, ?_⟩, fun hd h => hd ?_⟩
  · rw [zero_mul, mul_sub, mul_one, L.asc_mul_e, sub_self]
  · have h₁ : 1 - L.e (i + m + 1) = 0 := L.shift_injective (h.trans L.shift_zero.symm)
    have h₂ := L.tr_e (j := i + m + 1) (by omega)
    rw [← sub_eq_zero.1 h₁, L.tr_one, L.inv_modulus_sq_eq_ofReal] at h₂
    exact inv_eq_one.1 ((pow_eq_one_iff_of_nonneg (inv_pos.2 L.modulus_pos).le two_ne_zero).1
      (by exact_mod_cast h₂.symm))

end Published.Links.TwoShift
