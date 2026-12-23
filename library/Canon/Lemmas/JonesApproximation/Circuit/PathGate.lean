import Canon.Lemmas.JonesApproximation.EncodedCircuit
import Canon.Lemmas.UnitaryApprox.Algebraic

/-!
# The gate of a crossing on walks written one vertex per block of wires

A walk of the path model is written on wires with one block of `r` wires for each vertex: the
wire `j` of a block is on exactly if the vertex is `j`. The Temperley–Lieb generator of the path
model changes the middle one of three consecutive vertices, so on these codes it is a matrix on
`3r` wires, and the matrices `A E + A⁻¹` of a crossing and `A⁻¹ E + A` of the opposite crossing
are gates on `3r` qubits.

## Main definitions

* `JonesApproximation.vertexBits r m f`: the code on `m * r` wires of a sequence `f` of `m`
  vertices.
* `JonesApproximation.tlBits r`: the Temperley–Lieb generator on the codes of three vertices.
* `JonesApproximation.pathGate r b`: the matrix `A E + A⁻¹` for `b = false` and its conjugate
  transpose `A⁻¹ E + A` for `b = true`, on `3r` qubits.

## Main statements

* `JonesRep.bigTL_mul_self`: `E² = d E` on all sequences of vertices.
* `JonesApproximation.tlBits_apply_vertexBits`: the entries of `tlBits` between two codes are
  the entries of the generator; the other entries vanish.
* `JonesApproximation.pathGate_apply_vertexBits`: the entries of the gates between two codes;
  `pathGate_apply_of_left`: no entry from a code to a bit string that is not a code.
* `JonesApproximation.pathGate_mem_unitaryGroup`: the gates are unitary.
* `JonesApproximation.isAlgebraic_pathGate`: their entries are algebraic numbers.
-/

namespace JonesRep

open Matrix

variable {r n : ℕ}

/-- `E² = d E` on all sequences of vertices, with `d = 2 cos(π/r)`. -/
theorem bigTL_mul_self (k : ℕ) (hk : k + 2 ≤ n) :
    bigTL r n k hk * bigTL r n k hk = (2 * Real.cos (Real.pi / r)) • bigTL r n k hk := by
  ext p q
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hq : (q ⟨k, by omega⟩ : ℕ) = 0
  · have hkern : ∀ b b' c, kern r (q ⟨k, by omega⟩ : ℕ) b b' c = 0 := by
      intro b b' c
      unfold kern
      rw [hq, weight_zero, div_zero, ite_self]
    have e : (bigTL r n k hk * bigTL r n k hk) p q =
        ∑ v, bigTL r n k hk p (Function.update q ⟨k + 1, by omega⟩ v) * amp r n k hk q v :=
      mul_siteOp_apply _ _ _ _ _
    rw [e, bigTL_apply]
    simp only [amp, hkern, mul_zero, Finset.sum_const_zero, ite_self]
  · exact bigTL_sq_apply k hk p q hq

/-- The complexified generators on all sequences are Hermitian. -/
theorem conjTranspose_bigTL_map (k : ℕ) (hk : k + 2 ≤ n) :
    ((bigTL r n k hk).map Complex.ofReal)ᴴ = (bigTL r n k hk).map Complex.ofReal := by
  ext p q
  rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal, bigTL_symm]

/-- The entries of the generators on all sequences are algebraic numbers. -/
theorem isAlgebraic_bigTL (k : ℕ) (hk : k + 2 ≤ n) (p q : Fin (n + 1) → Fin r) :
    IsAlgebraic ℤ (bigTL r n k hk p q) := by
  rw [bigTL_apply]
  split_ifs
  · unfold kern
    split_ifs
    · rw [div_eq_mul_inv]
      exact (Real.isAlgebraic_sqrt ((isAlgebraic_weight _ _).mul
        (isAlgebraic_weight _ _))).mul (isAlgebraic_weight _ _).inv
    · exact isAlgebraic_zero
  · exact isAlgebraic_zero

end JonesRep

namespace JonesApproximation

open JonesRep Matrix

/-- The wire `j` of the block `a` is one of the `m * r` wires of `m` blocks of `r` wires. -/
theorem vertexWire_lt {a m j r : ℕ} (ha : a < m) (hj : j < r) : a * r + j < m * r :=
  calc a * r + j < a * r + r := by omega
    _ = (a + 1) * r := by ring
    _ ≤ m * r := Nat.mul_le_mul_right r ha

/-- The code of a sequence `f` of `m` vertices on `m` blocks of `r` wires: the wire `j` of the
block `a`, which is the wire `a * r + j`, is on exactly if `f a = j`. -/
def vertexBits (r m : ℕ) (f : Fin m → Fin r) : Fin (m * r) → Bool :=
  fun i => decide ((i : ℕ) % r =
    f ⟨(i : ℕ) / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.2 (Nat.mul_comm m r))⟩)

/-- The wire `j` of the block `a` of the code of `f` is on exactly if `f a = j`. -/
theorem vertexBits_mk (r m : ℕ) (f : Fin m → Fin r) (a : Fin m) {j : ℕ} (hj : j < r)
    (h : (a : ℕ) * r + j < m * r) :
    vertexBits r m f ⟨a * r + j, h⟩ = decide (j = f a) := by
  have h1 : ((a : ℕ) * r + j) % r = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have h2 : ((a : ℕ) * r + j) / r = a := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
  have h3 : (⟨((a : ℕ) * r + j) / r,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (Nat.mul_comm m r))⟩ : Fin m) = a := Fin.ext h2
  change decide (((a : ℕ) * r + j) % r = (f ⟨((a : ℕ) * r + j) / r, _⟩ : ℕ)) = _
  rw [h1, h3]

/-- A sequence of vertices is determined by its code. -/
theorem vertexBits_injective (r m : ℕ) : Function.Injective (vertexBits r m) := by
  intro f g hfg
  funext a
  have hlt : (a : ℕ) * r + (f a : ℕ) < m * r := vertexWire_lt a.2 (f a).2
  have h := congrFun hfg ⟨a * r + f a, hlt⟩
  rw [vertexBits_mk r m f a (f a).2, vertexBits_mk r m g a (f a).2] at h
  have h' : ((f a : ℕ) = g a) := by simpa using h
  exact Fin.ext h'

/-- A matrix on the domain of an injective code map, carried to the codomain, has its entries
between the code words. -/
theorem codeMatrix_mul_mul_conjTranspose_apply {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {J : Y → X} (hJ : Function.Injective J) (M : Matrix Y Y ℂ)
    (y y' : Y) : (codeMatrix J * M * (codeMatrix J)ᴴ) (J y) (J y') = M y y' := by
  have h := conjTranspose_codeMatrix_mul_apply J
    (codeMatrix J * M * (codeMatrix J)ᴴ * codeMatrix J) y y'
  rw [mul_codeMatrix_apply] at h
  have e : (codeMatrix J)ᴴ * (codeMatrix J * M * (codeMatrix J)ᴴ * codeMatrix J) =
      ((codeMatrix J)ᴴ * codeMatrix J) * M * ((codeMatrix J)ᴴ * codeMatrix J) := by
    simp only [Matrix.mul_assoc]
  rw [e, conjTranspose_codeMatrix_mul_self hJ, Matrix.one_mul, Matrix.mul_one] at h
  exact h.symm

/-- A matrix carried along a code map has no entry in the row of an element that is not a code
word. -/
theorem codeMatrix_mul_mul_conjTranspose_apply_of_left {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] (J : Y → X) (M : Matrix Y Y ℂ) {x : X} (hx : ∀ y, x ≠ J y) (x' : X) :
    (codeMatrix J * M * (codeMatrix J)ᴴ) x x' = 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [codeMatrix_apply, if_neg (hx y), zero_mul]

/-- A matrix carried along a code map has no entry in the column of an element that is not a
code word. -/
theorem codeMatrix_mul_mul_conjTranspose_apply_of_right {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] (J : Y → X) (M : Matrix Y Y ℂ) (x : X) {x' : X} (hx' : ∀ y, x' ≠ J y) :
    (codeMatrix J * M * (codeMatrix J)ᴴ) x x' = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Matrix.conjTranspose_apply, codeMatrix_apply, if_neg (hx' y), star_zero, mul_zero]

/-- The Temperley–Lieb generator of the path model on the codes of three consecutive vertices,
as a matrix on `3r` wires: between the codes of two triples it has the entry of the generator
that changes the middle vertex, and its other entries vanish. -/
noncomputable def tlBits (r : ℕ) : Matrix (Fin (3 * r) → Bool) (Fin (3 * r) → Bool) ℂ :=
  codeMatrix (vertexBits r 3) * (bigTL r 2 0 (le_refl 2)).map Complex.ofReal *
    (codeMatrix (vertexBits r 3))ᴴ

/-- The entries of `tlBits` between the codes of two triples of vertices. -/
theorem tlBits_apply_vertexBits (r : ℕ) (f g : Fin 3 → Fin r) :
    tlBits r (vertexBits r 3 f) (vertexBits r 3 g) = (bigTL r 2 0 (le_refl 2) f g : ℝ) :=
  codeMatrix_mul_mul_conjTranspose_apply (vertexBits_injective r 3) _ f g

/-- The rows of `tlBits` at the bit strings that are not codes vanish. -/
theorem tlBits_apply_of_left (r : ℕ) {x : Fin (3 * r) → Bool}
    (hx : ∀ f, x ≠ vertexBits r 3 f) (y : Fin (3 * r) → Bool) : tlBits r x y = 0 :=
  codeMatrix_mul_mul_conjTranspose_apply_of_left _ _ hx y

/-- The columns of `tlBits` at the bit strings that are not codes vanish. -/
theorem tlBits_apply_of_right (r : ℕ) (x : Fin (3 * r) → Bool) {y : Fin (3 * r) → Bool}
    (hy : ∀ f, y ≠ vertexBits r 3 f) : tlBits r x y = 0 :=
  codeMatrix_mul_mul_conjTranspose_apply_of_right _ _ x hy

/-- `tlBits` is a Hermitian matrix. -/
theorem star_tlBits (r : ℕ) : star (tlBits r) = tlBits r := by
  unfold tlBits
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, conjTranspose_bigTL_map, Matrix.mul_assoc]

/-- `E² = d E` for the generator on the codes of three vertices. -/
theorem tlBits_mul_self (r : ℕ) :
    tlBits r * tlBits r = ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) • tlBits r := by
  unfold tlBits
  have e : codeMatrix (vertexBits r 3) * (bigTL r 2 0 (le_refl 2)).map Complex.ofReal *
        (codeMatrix (vertexBits r 3))ᴴ *
      (codeMatrix (vertexBits r 3) * (bigTL r 2 0 (le_refl 2)).map Complex.ofReal *
        (codeMatrix (vertexBits r 3))ᴴ) =
      codeMatrix (vertexBits r 3) * ((bigTL r 2 0 (le_refl 2)).map Complex.ofReal *
        ((codeMatrix (vertexBits r 3))ᴴ * codeMatrix (vertexBits r 3)) *
        (bigTL r 2 0 (le_refl 2)).map Complex.ofReal) * (codeMatrix (vertexBits r 3))ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [e, conjTranspose_codeMatrix_mul_self (vertexBits_injective r 3), Matrix.mul_one,
    ← map_ofReal_mul, bigTL_mul_self, map_ofReal_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- The gate of a crossing on the codes of three consecutive vertices, a matrix on `3r` qubits:
for `b = false` the matrix `A E + A⁻¹` of the path model, with `E` the Temperley–Lieb generator
on the codes and `A = i e^{-πi/(2r)}`, and for `b = true` its conjugate transpose
`A⁻¹ E + A`. On a bit string that is not the code of a triple of vertices the gate multiplies
by `A⁻¹`, respectively by `A`. -/
noncomputable def pathGate (r : ℕ) (b : Bool) :
    Matrix (Fin (3 * r) → Bool) (Fin (3 * r) → Bool) ℂ :=
  (if b then (kauffmanA r)⁻¹ else kauffmanA r) • tlBits r +
    (if b then kauffmanA r else (kauffmanA r)⁻¹) • 1

/-- The entries of the gate of a crossing. -/
theorem pathGate_apply (r : ℕ) (b : Bool) (x y : Fin (3 * r) → Bool) :
    pathGate r b x y = (if b then (kauffmanA r)⁻¹ else kauffmanA r) * tlBits r x y +
      if x = y then (if b then kauffmanA r else (kauffmanA r)⁻¹) else 0 := by
  unfold pathGate
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- The entries of the gate of a crossing between the codes of two triples of vertices: the
entries of `A E + A⁻¹`, respectively of `A⁻¹ E + A`, for the generator `E` on triples of
vertices. -/
theorem pathGate_apply_vertexBits (r : ℕ) (b : Bool) (t' t : Fin 3 → Fin r) :
    pathGate r b (vertexBits r 3 t') (vertexBits r 3 t) =
      (if b then (kauffmanA r)⁻¹ else kauffmanA r) * ((bigTL r 2 0 (le_refl 2) t' t : ℝ) : ℂ) +
        if t' = t then (if b then kauffmanA r else (kauffmanA r)⁻¹) else 0 := by
  rw [pathGate_apply, tlBits_apply_vertexBits]
  congr 1
  by_cases h : t' = t
  · rw [if_pos h, if_pos (congrArg _ h)]
  · rw [if_neg h, if_neg fun h' => h (vertexBits_injective r 3 h')]

/-- The gate of a crossing has no entry from the code of a triple of vertices to a bit string
that is not a code. -/
theorem pathGate_apply_of_left (r : ℕ) (b : Bool) {x : Fin (3 * r) → Bool}
    (hx : ∀ t, x ≠ vertexBits r 3 t) (t : Fin 3 → Fin r) :
    pathGate r b x (vertexBits r 3 t) = 0 := by
  rw [pathGate_apply, tlBits_apply_of_left r hx, mul_zero, zero_add, if_neg (hx t)]

/-- The two gates of a crossing are conjugate transposes of each other. -/
theorem star_pathGate (r : ℕ) (b : Bool) : star (pathGate r b) = pathGate r !b := by
  unfold pathGate
  rw [star_add, star_smul, star_smul, star_one, star_tlBits]
  cases b
  · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true, star_kauffmanA, star_inv₀]
    rw [inv_inv]
  · simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false, star_kauffmanA, star_inv₀]
    rw [inv_inv]

/-- The gate of a crossing times the gate of the opposite crossing is the identity. -/
theorem pathGate_mul_pathGate_not (r : ℕ) (b : Bool) : pathGate r b * pathGate r (!b) = 1 := by
  have h := mul_inv_of_temperleyLieb (kauffmanA_ne_zero r) (kauffmanA_sq_add_inv_sq r)
    (tlBits_mul_self r)
  cases b
  · exact h
  · exact mul_eq_one_comm.1 h

/-- The gates of the crossings are unitary. -/
theorem pathGate_mem_unitaryGroup (r : ℕ) (b : Bool) :
    pathGate r b ∈ Matrix.unitaryGroup (Fin (3 * r) → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_pathGate]
  exact pathGate_mul_pathGate_not r b

/-- The entries of the generator on the codes are algebraic numbers. -/
theorem isAlgebraic_tlBits (r : ℕ) (x y : Fin (3 * r) → Bool) :
    IsAlgebraic ℤ (tlBits r x y) := by
  by_cases hx : ∃ f, x = vertexBits r 3 f
  · obtain ⟨f, rfl⟩ := hx
    by_cases hy : ∃ g, y = vertexBits r 3 g
    · obtain ⟨g, rfl⟩ := hy
      rw [tlBits_apply_vertexBits]
      exact (isAlgebraic_algebraMap_iff (A := ℂ) RCLike.ofReal_injective).mpr
        (isAlgebraic_bigTL 0 (le_refl 2) f g)
    · rw [tlBits_apply_of_right r _ fun g hg => hy ⟨g, hg⟩]
      exact isAlgebraic_zero
  · rw [tlBits_apply_of_left r fun f hf => hx ⟨f, hf⟩]
    exact isAlgebraic_zero

/-- The entries of the gates of the crossings are algebraic numbers. -/
theorem isAlgebraic_pathGate (r : ℕ) (b : Bool) (x y : Fin (3 * r) → Bool) :
    IsAlgebraic ℤ (pathGate r b x y) := by
  rw [pathGate_apply]
  refine IsAlgebraic.add ?_ ?_
  · cases b
    · exact (isAlgebraic_kauffmanA r).mul (isAlgebraic_tlBits r x y)
    · exact (isAlgebraic_kauffmanA r).inv.mul (isAlgebraic_tlBits r x y)
  · split_ifs
    · exact isAlgebraic_kauffmanA r
    · exact (isAlgebraic_kauffmanA r).inv
    · exact isAlgebraic_zero

/-- The real parts of the entries of the gates of the crossings are algebraic. -/
theorem isAlgebraic_pathGate_re (r : ℕ) (b : Bool) (x y : Fin (3 * r) → Bool) :
    IsAlgebraic ℤ (pathGate r b x y).re :=
  Complex.isAlgebraic_re_of_isAlgebraic (isAlgebraic_pathGate r b x y)

/-- The imaginary parts of the entries of the gates of the crossings are algebraic. -/
theorem isAlgebraic_pathGate_im (r : ℕ) (b : Bool) (x y : Fin (3 * r) → Bool) :
    IsAlgebraic ℤ (pathGate r b x y).im :=
  Complex.isAlgebraic_im_of_isAlgebraic (isAlgebraic_pathGate r b x y)

end JonesApproximation
