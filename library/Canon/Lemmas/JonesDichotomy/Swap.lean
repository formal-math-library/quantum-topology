import Canon.Lemmas.JonesApproximation.QubitCode
import Canon.Lemmas.JonesDichotomy.SitePoly

/-!
# The exchange of two blocks of four strands swaps two qubits of the code

The qubit code of the path model gives four strands to every qubit: the bit `false` is the walk
`1, 2, 1, 2, 1` and the bit `true` the walk `1, 2, 3, 2, 1`. This file shows that the braid that
moves the four strands of one qubit across the four strands of the next one, a word of sixteen
generators, exchanges the two qubits exactly in the generic path model, at every parameter whose
weights do not vanish: with the scalar `z⁸` for the normal forms `1 + z e_i` of its letters.

The proof has an algebraic half and a half on walks.

* In an algebra with elements `a 0, …, a 6` that satisfy the Temperley–Lieb relations with loop
  value `δ`, let `x + y a_i` be the crossings (`TemperleyLiebB.JonesForm.crossing`) for scalars
  with `x² + y² + x y δ = 0`, let one strand cross four others
  (`TemperleyLiebB.JonesForm.strand`), and let `X` be the product of four such elements
  (`TemperleyLiebB.JonesForm.blockSwap`). Then `X a_5 = a_1 X`, `X a_1 = a_5 X` and
  `X a_0 a_2 a_4 a_6 = (x y)⁸ a_0 a_2 a_4 a_6`: the exchange carries a generator of one block to
  the generator of the other block, and it is absorbed by the four cups.
* In the generic path model the product `a_0 a_2 a_4 a_6` fixes the code walk of the bits
  `false, false` up to `δ⁴`, and `δ a_1 - 1`, `δ a_5 - 1` raise the first and the second bit of a
  code walk up to the weight `λ_3`. So `X` fixes the code walk of `false, false` up to `(x y)⁸`,
  and the three other code walks follow by the two intertwining relations.

## Main statements

* `TemperleyLiebB.JonesForm.Relations.blockSwap_mul_gen_five`,
  `TemperleyLiebB.JonesForm.Relations.blockSwap_mul_gen_one`,
  `TemperleyLiebB.JonesForm.Relations.blockSwap_mul_cups`: the three identities of `X`.
* `JonesRep.Generic.blockSwap_tlOrZero_apply_codeWalk`: in the generic path model, the column of
  `X` at the code walk of two bits is `(x y)⁸` times the code walk of the two bits exchanged.
* `JonesRep.Generic.normWordNat_swapNat_codeWalk`: the column at a code walk of the normal form
  of the swap word `JonesDichotomy.swapNat 0`, with letters written as numbers, divided by `z⁸`.
-/

namespace TemperleyLiebB.JonesForm

variable {K : Type*} [CommRing K] {B : Type*} [Ring B] [Algebra K B] {δ x y : K} {a : ℕ → B}
  {N : ℕ}

/-! ### Crossings -/

/-- The crossing of the strands `i` and `i + 1` in terms of a sequence `a` of elements of an
algebra, resolved by the Kauffman bracket with the coefficients `x` and `y`: the element
`x + y a_i`. -/
def crossing (x y : K) (a : ℕ → B) (i : ℕ) : B :=
  x • 1 + y • a i

/-- Two crossings at neighbouring places followed by the generator of the first place are a
multiple of the two generators: `(x + y a_i) (x + y a_j) a_i = x y a_j a_i` when
`x² + y² + x y δ = 0`. -/
theorem Relations.crossing_mul_crossing_mul_gen (h : Relations δ a N)
    (hδ : x ^ 2 + y ^ 2 + x * y * δ = 0) {i j : ℕ} (hi : i < N) (hj : j < N)
    (hij : j = i + 1 ∨ i = j + 1) :
    crossing x y a i * crossing x y a j * a i = (x * y) • (a j * a i) := by
  have h1 := h.sq i hi
  have h2 := h.braid i j hi hj hij
  have e : crossing x y a i * crossing x y a j * a i =
      (x * x) • a i + (x * y) • (a j * a i) + (y * x) • (a i * a i) +
        (y * y) • (a i * a j * a i) := by
    unfold crossing
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      smul_add]
    module
  have e' : (x * x) • a i + (x * y) • (a j * a i) + (y * x) • δ • a i + (y * y) • a i =
      (x ^ 2 + y ^ 2 + x * y * δ) • a i + (x * y) • (a j * a i) := by
    module
  rw [e, h1, h2, e', hδ, zero_smul, zero_add]

/-- The generator of a place followed by two crossings, the second at that place and the first
at a neighbouring one, is a multiple of the product of the two generators:
`a_j (x + y a_i) (x + y a_j) = x y a_j a_i` when `x² + y² + x y δ = 0`. -/
theorem Relations.gen_mul_crossing_mul_crossing (h : Relations δ a N)
    (hδ : x ^ 2 + y ^ 2 + x * y * δ = 0) {i j : ℕ} (hi : i < N) (hj : j < N)
    (hij : j = i + 1 ∨ i = j + 1) :
    a j * crossing x y a i * crossing x y a j = (x * y) • (a j * a i) := by
  have h1 := h.sq j hj
  have h2 := h.braid j i hj hi hij.symm
  have e : a j * crossing x y a i * crossing x y a j =
      (x * x) • a j + (x * y) • (a j * a i) + (y * x) • (a j * a j) +
        (y * y) • (a j * a i * a j) := by
    unfold crossing
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, smul_add]
    module
  have e' : (x * x) • a j + (x * y) • (a j * a i) + (y * x) • δ • a j + (y * y) • a j =
      (x ^ 2 + y ^ 2 + x * y * δ) • a j + (x * y) • (a j * a i) := by
    module
  rw [e, h1, h2, e', hδ, zero_smul, zero_add]

/-- Two crossings at neighbouring places carry the generator of the one place to the generator
of the other: `(x + y a_i) (x + y a_j) a_i = a_j (x + y a_i) (x + y a_j)`. -/
theorem Relations.crossing_mul_crossing_mul_gen_eq (h : Relations δ a N)
    (hδ : x ^ 2 + y ^ 2 + x * y * δ = 0) {i j : ℕ} (hi : i < N) (hj : j < N)
    (hij : j = i + 1 ∨ i = j + 1) :
    crossing x y a i * crossing x y a j * a i = a j * (crossing x y a i * crossing x y a j) := by
  rw [h.crossing_mul_crossing_mul_gen hδ hi hj hij, ← mul_assoc,
    h.gen_mul_crossing_mul_crossing hδ hi hj hij]

/-- A crossing commutes with the generators of the places that are not neighbours of its
place. -/
theorem Relations.commute_crossing_gen (h : Relations δ a N) (x y : K) {i j : ℕ} (hi : i < N)
    (hj : j < N) (hd : i + 1 < j ∨ j + 1 < i) : Commute (crossing x y a i) (a j) :=
  ((Commute.one_left _).smul_left x).add_left ((h.commute hi hj hd).smul_left y)

/-- Crossings at places that are not neighbours commute. -/
theorem Relations.commute_crossing_crossing (h : Relations δ a N) (x y : K) {i j : ℕ}
    (hi : i < N) (hj : j < N) (hd : i + 1 < j ∨ j + 1 < i) :
    Commute (crossing x y a i) (crossing x y a j) :=
  ((Commute.one_right _).smul_right x).add_right
    ((h.commute_crossing_gen x y hi hj hd).smul_right y)

/-! ### A strand that crosses four strands -/

/-- One strand crossing four neighbouring strands, at the places `j, …, j + 3`: the product of
the crossings at the places `j + 3`, `j + 2`, `j + 1`, `j`. -/
def strand (x y : K) (a : ℕ → B) (j : ℕ) : B :=
  crossing x y a (j + 3) * crossing x y a (j + 2) * crossing x y a (j + 1) * crossing x y a j

/-- A strand that crosses four strands commutes with the generators of the places away from
these five strands. -/
theorem Relations.commute_strand_gen (h : Relations δ a N) (x y : K) {j k : ℕ} (hj : j + 3 < N)
    (hk : k < N) (hd : k + 1 < j ∨ j + 4 < k) : Commute (strand x y a j) (a k) :=
  (((h.commute_crossing_gen x y (by omega) hk (by omega)).mul_left
    (h.commute_crossing_gen x y (by omega) hk (by omega))).mul_left
    (h.commute_crossing_gen x y (by omega) hk (by omega))).mul_left
    (h.commute_crossing_gen x y (by omega) hk (by omega))

/-- A strand that crosses four strands moves the generator of the two middle ones by one place:
`S_j a_(j+2) = a_(j+1) S_j`. -/
theorem Relations.strand_mul_gen (h : Relations δ a N)
    (hδ : x ^ 2 + y ^ 2 + x * y * δ = 0) {j : ℕ} (hj : j + 3 < N) :
    strand x y a j * a (j + 2) = a (j + 1) * strand x y a j := by
  have c1 : Commute (crossing x y a j) (a (j + 2)) :=
    h.commute_crossing_gen x y (by omega) (by omega) (Or.inl (by omega))
  have c2 : Commute (crossing x y a (j + 3)) (a (j + 1)) :=
    h.commute_crossing_gen x y (by omega) (by omega) (Or.inr (by omega))
  have s : ∀ c, crossing x y a (j + 2) * (crossing x y a (j + 1) * (a (j + 2) * c)) =
      a (j + 1) * (crossing x y a (j + 2) * (crossing x y a (j + 1) * c)) := fun c => by
    simpa only [mul_assoc] using congrArg (· * c)
      (h.crossing_mul_crossing_mul_gen_eq hδ (i := j + 2) (j := j + 1) (by omega) (by omega)
        (Or.inr rfl))
  unfold strand
  simp only [mul_assoc]
  rw [c1.eq, s, c2.left_comm]

/-- On the two cups at the places `j + 1` and `j + 3`, a strand that crosses four strands acts as
a multiple of the two generators at the places `j` and `j + 2`:
`S_j a_(j+1) a_(j+3) = (x y)² a_j a_(j+2) a_(j+1) a_(j+3)`. -/
theorem Relations.strand_mul_gen_mul_gen (h : Relations δ a N)
    (hδ : x ^ 2 + y ^ 2 + x * y * δ = 0) {j : ℕ} (hj : j + 3 < N) :
    strand x y a j * (a (j + 1) * a (j + 3)) =
      (x * y) ^ 2 • (a j * a (j + 2) * (a (j + 1) * a (j + 3))) := by
  have c1 : Commute (crossing x y a (j + 2)) (a j) :=
    h.commute_crossing_gen x y (by omega) (by omega) (Or.inr (by omega))
  have c2 : Commute (crossing x y a (j + 3)) (a j) :=
    h.commute_crossing_gen x y (by omega) (by omega) (Or.inr (by omega))
  have c3 : Commute (a (j + 1)) (a (j + 3)) :=
    h.commute (by omega) (by omega) (Or.inl (by omega))
  have s1 : ∀ c, crossing x y a (j + 1) * (crossing x y a j * (a (j + 1) * c)) =
      (x * y) • (a j * (a (j + 1) * c)) := fun c => by
    simpa only [mul_assoc, smul_mul_assoc] using congrArg (· * c)
      (h.crossing_mul_crossing_mul_gen hδ (i := j + 1) (j := j) (by omega) (by omega)
        (Or.inr rfl))
  have s3 : ∀ c, crossing x y a (j + 3) * (crossing x y a (j + 2) * (a (j + 3) * c)) =
      (x * y) • (a (j + 2) * (a (j + 3) * c)) := fun c => by
    simpa only [mul_assoc, smul_mul_assoc] using congrArg (· * c)
      (h.crossing_mul_crossing_mul_gen hδ (i := j + 3) (j := j + 2) (by omega) (by omega)
        (Or.inr rfl))
  unfold strand
  simp only [mul_assoc]
  rw [s1, mul_smul_comm, mul_smul_comm, c1.left_comm, c2.left_comm, c3.eq, s3, mul_smul_comm,
    smul_smul, ← pow_two]

/-- Two consecutive strands that cross four strands each carry the generator of the two of them
across: `S_j S_(j+1) a_j = a_(j+4) S_j S_(j+1)`. -/
theorem Relations.strand_mul_strand_mul_gen (h : Relations δ a N)
    (hδ : x ^ 2 + y ^ 2 + x * y * δ = 0) {j : ℕ} (hj : j + 4 < N) :
    strand x y a j * strand x y a (j + 1) * a j =
      a (j + 4) * (strand x y a j * strand x y a (j + 1)) := by
  have c04 : Commute (crossing x y a j) (crossing x y a (j + 4)) :=
    h.commute_crossing_crossing x y (by omega) (by omega) (Or.inl (by omega))
  have c03 : Commute (crossing x y a j) (crossing x y a (j + 3)) :=
    h.commute_crossing_crossing x y (by omega) (by omega) (Or.inl (by omega))
  have c02 : Commute (crossing x y a j) (crossing x y a (j + 2)) :=
    h.commute_crossing_crossing x y (by omega) (by omega) (Or.inl (by omega))
  have c14 : Commute (crossing x y a (j + 1)) (crossing x y a (j + 4)) :=
    h.commute_crossing_crossing x y (by omega) (by omega) (Or.inl (by omega))
  have c13 : Commute (crossing x y a (j + 1)) (crossing x y a (j + 3)) :=
    h.commute_crossing_crossing x y (by omega) (by omega) (Or.inl (by omega))
  have c24 : Commute (crossing x y a (j + 2)) (crossing x y a (j + 4)) :=
    h.commute_crossing_crossing x y (by omega) (by omega) (Or.inl (by omega))
  have sl : ∀ i, i + 1 < N → ∀ c, crossing x y a i * (crossing x y a (i + 1) * (a i * c)) =
      a (i + 1) * (crossing x y a i * (crossing x y a (i + 1) * c)) := fun i hi c => by
    simpa only [mul_assoc] using congrArg (· * c)
      (h.crossing_mul_crossing_mul_gen_eq hδ (i := i) (j := i + 1) (by omega) (by omega)
        (Or.inl rfl))
  -- the two strands as four pairs of crossings at neighbouring places
  have hz : ∀ c, crossing x y a (j + 3) * (crossing x y a (j + 2) * (crossing x y a (j + 1) *
      (crossing x y a j * (crossing x y a (j + 4) * (crossing x y a (j + 3) *
        (crossing x y a (j + 2) * (crossing x y a (j + 1) * c))))))) =
      crossing x y a (j + 3) * (crossing x y a (j + 4) * (crossing x y a (j + 2) *
        (crossing x y a (j + 3) * (crossing x y a (j + 1) * (crossing x y a (j + 2) *
          (crossing x y a j * (crossing x y a (j + 1) * c))))))) := fun c => by
    rw [c04.left_comm, c03.left_comm, c02.left_comm, c14.left_comm, c13.left_comm, c24.left_comm]
  have hz1 := hz 1
  simp only [mul_one] at hz1
  have e := sl j (by omega) 1
  simp only [mul_one] at e
  change crossing x y a (j + 3) * crossing x y a (j + 2) * crossing x y a (j + 1) *
      crossing x y a j * (crossing x y a (j + 4) * crossing x y a (j + 3) *
        crossing x y a (j + 2) * crossing x y a (j + 1)) * a j =
    a (j + 4) * (crossing x y a (j + 3) * crossing x y a (j + 2) * crossing x y a (j + 1) *
      crossing x y a j * (crossing x y a (j + 4) * crossing x y a (j + 3) *
        crossing x y a (j + 2) * crossing x y a (j + 1)))
  simp only [mul_assoc]
  rw [hz, hz1, e, sl (j + 1) (by omega), sl (j + 2) (by omega), sl (j + 3) (by omega)]

/-- Two cups absorb the two cups one place later and themselves:
`a_i a_(i+2) a_(i+1) a_(i+3) a_i a_(i+2) = a_i a_(i+2)`. -/
theorem Relations.cups_mul_cups_mul_cups (h : Relations δ a N) {i : ℕ} (hi : i + 3 < N) :
    a i * a (i + 2) * a (i + 1) * a (i + 3) * (a i * a (i + 2)) = a i * a (i + 2) := by
  have c30 : Commute (a (i + 3)) (a i) := h.commute (by omega) (by omega) (Or.inr (by omega))
  have c02 : Commute (a i) (a (i + 2)) := h.commute (by omega) (by omega) (Or.inl (by omega))
  have b0 : ∀ c, a i * (a (i + 1) * (a i * c)) = a i * c := fun c => by
    simpa only [mul_assoc] using congrArg (· * c) (h.braid i (i + 1) (by omega) (by omega)
      (Or.inl rfl))
  have b2 : a (i + 2) * (a (i + 3) * a (i + 2)) = a (i + 2) := by
    simpa only [mul_assoc] using h.braid (i + 2) (i + 3) (by omega) (by omega) (Or.inl rfl)
  simp only [mul_assoc]
  rw [c30.left_comm, c02.left_comm, b0, c02.symm.left_comm, b2]

/-! ### The exchange of two blocks of four strands -/

/-- The exchange of the strands `0, 1, 2, 3` with the strands `4, 5, 6, 7`: the product of the
four elements `strand x y a j`, `j = 0, 1, 2, 3`, each of which moves one strand of the one block
across the four strands of the other. -/
def blockSwap (x y : K) (a : ℕ → B) : B :=
  strand x y a 0 * strand x y a 1 * strand x y a 2 * strand x y a 3

/-- The exchange of two blocks carries the middle generator of the second block to the middle
generator of the first: `X a_5 = a_1 X`. -/
theorem Relations.blockSwap_mul_gen_five (h : Relations δ a N)
    (hδ : x ^ 2 + y ^ 2 + x * y * δ = 0) (hN : 7 ≤ N) :
    blockSwap x y a * a 5 = a 1 * blockSwap x y a := by
  have t : ∀ j, j + 3 < N → ∀ c, strand x y a j * (a (j + 2) * c) =
      a (j + 1) * (strand x y a j * c) := fun j hj c => by
    simpa only [mul_assoc] using congrArg (· * c) (h.strand_mul_gen hδ hj)
  have t3 : strand x y a 3 * a 5 = a 4 * strand x y a 3 := h.strand_mul_gen hδ (by omega)
  have t2 : ∀ c, strand x y a 2 * (a 4 * c) = a 3 * (strand x y a 2 * c) := t 2 (by omega)
  have t1 : ∀ c, strand x y a 1 * (a 3 * c) = a 2 * (strand x y a 1 * c) := t 1 (by omega)
  have t0 : ∀ c, strand x y a 0 * (a 2 * c) = a 1 * (strand x y a 0 * c) := t 0 (by omega)
  unfold blockSwap
  simp only [mul_assoc]
  rw [t3, t2, t1, t0]

/-- The exchange of two blocks carries the middle generator of the first block to the middle
generator of the second: `X a_1 = a_5 X`. -/
theorem Relations.blockSwap_mul_gen_one (h : Relations δ a N)
    (hδ : x ^ 2 + y ^ 2 + x * y * δ = 0) (hN : 7 ≤ N) :
    blockSwap x y a * a 1 = a 5 * blockSwap x y a := by
  have c31 : Commute (strand x y a 3) (a 1) :=
    h.commute_strand_gen x y (by omega) (by omega) (Or.inl (by omega))
  have c05 : Commute (strand x y a 0) (a 5) :=
    h.commute_strand_gen x y (by omega) (by omega) (Or.inr (by omega))
  have t : ∀ c, strand x y a 1 * (strand x y a 2 * (a 1 * c)) =
      a 5 * (strand x y a 1 * (strand x y a 2 * c)) := fun c => by
    simpa only [mul_assoc] using congrArg (· * c)
      (h.strand_mul_strand_mul_gen hδ (j := 1) (by omega))
  unfold blockSwap
  simp only [mul_assoc]
  rw [c31.eq, t, c05.left_comm]

/-- The four cups absorb the exchange of the two blocks, up to the scalar `(x y)⁸`:
`X a_0 a_2 a_4 a_6 = (x y)⁸ a_0 a_2 a_4 a_6`. -/
theorem Relations.blockSwap_mul_cups (h : Relations δ a N)
    (hδ : x ^ 2 + y ^ 2 + x * y * δ = 0) (hN : 7 ≤ N) :
    blockSwap x y a * (a 0 * a 2 * a 4 * a 6) = (x * y) ^ 8 • (a 0 * a 2 * a 4 * a 6) := by
  have cg : ∀ i k, i < 7 → k < 7 → (i + 1 < k ∨ k + 1 < i) → Commute (a i) (a k) :=
    fun i k hi hk hd => h.commute (by omega) (by omega) hd
  have c02 := cg 0 2 (by omega) (by omega) (by omega)
  have c04 := cg 0 4 (by omega) (by omega) (by omega)
  have c20 := cg 2 0 (by omega) (by omega) (by omega)
  have c40 := cg 4 0 (by omega) (by omega) (by omega)
  have c60 := cg 6 0 (by omega) (by omega) (by omega)
  have c42 := cg 4 2 (by omega) (by omega) (by omega)
  have c62 := cg 6 2 (by omega) (by omega) (by omega)
  have t : ∀ j, j + 3 < N → ∀ c, strand x y a j * (a (j + 1) * (a (j + 3) * c)) =
      (x * y) ^ 2 • (a j * (a (j + 2) * (a (j + 1) * (a (j + 3) * c)))) := fun j hj c => by
    simpa only [mul_assoc, smul_mul_assoc] using
      congrArg (· * c) (h.strand_mul_gen_mul_gen hδ hj)
  have t3 : ∀ c, strand x y a 3 * (a 4 * (a 6 * c)) =
      (x * y) ^ 2 • (a 3 * (a 5 * (a 4 * (a 6 * c)))) := t 3 (by omega)
  have t2 : ∀ c, strand x y a 2 * (a 3 * (a 5 * c)) =
      (x * y) ^ 2 • (a 2 * (a 4 * (a 3 * (a 5 * c)))) := t 2 (by omega)
  have t1 : ∀ c, strand x y a 1 * (a 2 * (a 4 * c)) =
      (x * y) ^ 2 • (a 1 * (a 3 * (a 2 * (a 4 * c)))) := t 1 (by omega)
  have t0 : ∀ c, strand x y a 0 * (a 1 * (a 3 * c)) =
      (x * y) ^ 2 • (a 0 * (a 2 * (a 1 * (a 3 * c)))) := t 0 (by omega)
  have u : ∀ i, i + 3 < N → ∀ c, a i * (a (i + 2) * (a (i + 1) * (a (i + 3) *
      (a i * (a (i + 2) * c))))) = a i * (a (i + 2) * c) := fun i hi c => by
    simpa only [mul_assoc] using congrArg (· * c) (h.cups_mul_cups_mul_cups hi)
  have u2 : ∀ c, a 2 * (a 4 * (a 3 * (a 5 * (a 2 * (a 4 * c))))) = a 2 * (a 4 * c) :=
    u 2 (by omega)
  have u0 : ∀ c, a 0 * (a 2 * (a 1 * (a 3 * (a 0 * (a 2 * c))))) = a 0 * (a 2 * c) :=
    u 0 (by omega)
  have hZ : a 4 * (a 6 * (a 0 * a 2)) = a 0 * (a 2 * (a 4 * a 6)) := by
    rw [c60.left_comm, c40.left_comm, c62.eq, c42.left_comm]
  -- the strands `2` and `3` cross the cups of the second block over the cups of the first
  have hA : strand x y a 2 * (strand x y a 3 * (a 0 * (a 2 * (a 4 * a 6)))) =
      (x * y) ^ 2 • (x * y) ^ 2 • (a 0 * (a 2 * (a 4 * a 6))) :=
    calc strand x y a 2 * (strand x y a 3 * (a 0 * (a 2 * (a 4 * a 6))))
        = strand x y a 2 * (strand x y a 3 * (a 4 * (a 6 * (a 0 * a 2)))) := by rw [hZ]
      _ = (x * y) ^ 2 • (x * y) ^ 2 •
            (a 2 * (a 4 * (a 3 * (a 5 * (a 4 * (a 6 * (a 0 * a 2))))))) := by
        rw [t3, mul_smul_comm, t2]
      _ = (x * y) ^ 2 • (x * y) ^ 2 •
            (a 2 * (a 4 * (a 3 * (a 5 * (a 2 * (a 4 * (a 6 * a 0))))))) := by
        rw [c02.eq, c62.left_comm, c42.left_comm]
      _ = (x * y) ^ 2 • (x * y) ^ 2 • (a 2 * (a 4 * (a 6 * a 0))) := by rw [u2]
      _ = (x * y) ^ 2 • (x * y) ^ 2 • (a 0 * (a 2 * (a 4 * a 6))) := by
        rw [c60.eq, c40.left_comm, c20.left_comm]
  -- and so do the strands `0` and `1`
  have hB : strand x y a 0 * (strand x y a 1 * (a 0 * (a 2 * (a 4 * a 6)))) =
      (x * y) ^ 2 • (x * y) ^ 2 • (a 0 * (a 2 * (a 4 * a 6))) :=
    calc strand x y a 0 * (strand x y a 1 * (a 0 * (a 2 * (a 4 * a 6))))
        = strand x y a 0 * (strand x y a 1 * (a 2 * (a 4 * (a 0 * a 6)))) := by
          rw [c02.left_comm, c04.left_comm]
      _ = (x * y) ^ 2 • (x * y) ^ 2 •
            (a 0 * (a 2 * (a 1 * (a 3 * (a 2 * (a 4 * (a 0 * a 6))))))) := by
        rw [t1, mul_smul_comm, t0]
      _ = (x * y) ^ 2 • (x * y) ^ 2 •
            (a 0 * (a 2 * (a 1 * (a 3 * (a 0 * (a 2 * (a 4 * a 6))))))) := by
        rw [c40.left_comm, c20.left_comm]
      _ = (x * y) ^ 2 • (x * y) ^ 2 • (a 0 * (a 2 * (a 4 * a 6))) := by rw [u0]
  unfold blockSwap
  simp only [mul_assoc]
  rw [hA, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, hB, smul_smul, smul_smul,
    smul_smul]
  congr 1
  ring

end TemperleyLiebB.JonesForm

namespace JonesRep.Generic

open Matrix JonesApproximation TemperleyLiebB

/-! ### The generators of the generic path model at a walk -/

section Walks

variable {K : Type*} [Field K] {r n ℓ : ℕ} {δ : K}

/-- The matrices of the generators of the generic path model on the walks of `n` steps satisfy
the Temperley–Lieb relations with the loop value `δ`, when `n < r` and the weights of the
vertices `1, …, r - 1` do not vanish. -/
theorem relations_tlOrZero (hr : n < r) (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) (ℓ : ℕ) :
    JonesForm.Relations δ (tlOrZero δ r n ℓ) (n - 1) where
  sq i hi := by
    rw [tlOrZero_of_lt δ r n ℓ hi]
    exact tl_mul_self hr hw _
  braid i j hi hj hij := by
    rw [tlOrZero_of_lt δ r n ℓ hi, tlOrZero_of_lt δ r n ℓ hj]
    rcases hij with h | h
    · exact tl_mul_mul_self hw (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) h
    · exact tl_mul_mul_self' hw (i := ⟨j, hj⟩) (j := ⟨i, hi⟩) h
  comm i j hj hij := by
    rw [tlOrZero_of_lt δ r n ℓ (by omega : i < n - 1), tlOrZero_of_lt δ r n ℓ hj]
    exact tl_comm_of_add_two_le (i := ⟨i, by omega⟩) (j := ⟨j, hj⟩) (by
      change i + 2 ≤ j
      omega)

/-- A walk that is at the vertex `1` is at the vertex `2` after one more step. -/
theorem val_succ_of_val_eq_one (p : Path r n ℓ) {k : ℕ} (hk : k < n)
    (h : (p.1 ⟨k, by omega⟩ : ℕ) = 1) : (p.1 ⟨k + 1, by omega⟩ : ℕ) = 2 := by
  have h1 := p.step hk
  have h2 := p.val_ne_zero ⟨k + 1, by omega⟩
  omega

/-- **The column of a generator at a walk with a cap at the vertex `1`.** If the walk `q` is at
the vertex `1` at the positions `i` and `i + 2`, the matrix of the generator `i` has the entry
`δ` from `q` to itself and no other entry in the column of `q`. -/
theorem tl_apply_of_ends_eq_one (δ : K) {i : Fin (n - 1)} {q : Path r n ℓ}
    (h0 : q.vertex i = 1) (h2 : q.vertex (i + 2) = 1) (p : Path r n ℓ) :
    tl δ r n ℓ i p q = if p = q then δ else 0 := by
  have hi := i.isLt
  have hq0 : (q.1 ⟨i, by omega⟩ : ℕ) = 1 := by
    rw [← q.vertex_eq (by omega)]
    exact h0
  have hq1 : (q.1 ⟨i + 1, by omega⟩ : ℕ) = 2 := val_succ_of_val_eq_one q (by omega) hq0
  by_cases hp : p = q
  · rw [if_pos hp, hp]
    unfold tl
    rw [if_pos ⟨fun _ _ => rfl, h0.trans h2.symm⟩, h0,
      q.vertex_eq (by omega : (i : ℕ) + 1 < n + 1), hq1, weight_two, weight_one, div_one]
  · rw [if_neg hp]
    unfold tl
    rw [if_neg]
    rintro ⟨hagree, -⟩
    apply hp
    apply Subtype.ext
    funext j
    by_cases hj : (j : ℕ) = i + 1
    · have hj' : j = ⟨i + 1, by omega⟩ := Fin.ext hj
      have hp0 : (p.1 ⟨i, by omega⟩ : ℕ) = 1 := by
        rw [hagree ⟨i, by omega⟩ (by
          change (i : ℕ) ≠ i + 1
          omega)]
        exact hq0
      rw [hj']
      exact Fin.ext ((val_succ_of_val_eq_one p (by omega) hp0).trans hq1.symm)
    · exact hagree j hj

/-- **The column of a generator at a walk with a cap at the vertex `2`.** Let the walk `q` be at
the vertex `2` at the positions `i` and `i + 2` and at the vertex `1` between them, and let `q'`
be the walk that is at the vertex `3` between them and agrees with `q` elsewhere. Then the column
of `q` of the matrix of the generator `i` has the entry `1 / δ` at `q`, the entry `λ_3 / δ` at
`q'` and no other entry. -/
theorem tl_apply_of_ends_eq_two (δ : K) {i : Fin (n - 1)} {q q' : Path r n ℓ}
    (h0 : q.vertex i = 2) (h2 : q.vertex (i + 2) = 2) (h1 : q.vertex (i + 1) = 1)
    (h1' : q'.vertex (i + 1) = 3) (hq' : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → q'.1 j = q.1 j)
    (p : Path r n ℓ) :
    tl δ r n ℓ i p q = if p = q then δ⁻¹ else if p = q' then weight δ 3 / δ else 0 := by
  have hi := i.isLt
  have hq0 : (q.1 ⟨i, by omega⟩ : ℕ) = 2 := by
    rw [← q.vertex_eq (by omega)]
    exact h0
  have hq1 : (q.1 ⟨i + 1, by omega⟩ : ℕ) = 1 := by
    rw [← q.vertex_eq (by omega)]
    exact h1
  have hq1' : (q'.1 ⟨i + 1, by omega⟩ : ℕ) = 3 := by
    rw [← q'.vertex_eq (by omega)]
    exact h1'
  by_cases hag : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j
  · have hp0 : (p.1 ⟨i, by omega⟩ : ℕ) = 2 := by
      rw [hag ⟨i, by omega⟩ (by
        change (i : ℕ) ≠ i + 1
        omega)]
      exact hq0
    have hval : tl δ r n ℓ i p q = weight δ (p.1 ⟨i + 1, by omega⟩ : ℕ) / δ := by
      unfold tl
      rw [if_pos ⟨hag, h0.trans h2.symm⟩, h0, weight_two,
        p.vertex_eq (by omega : (i : ℕ) + 1 < n + 1)]
    have hstep := p.step (k := i) (by omega)
    have hcases : (p.1 ⟨i + 1, by omega⟩ : ℕ) = 1 ∨ (p.1 ⟨i + 1, by omega⟩ : ℕ) = 3 := by omega
    rcases hcases with h | h
    · have hpq : p = q := by
        apply Subtype.ext
        funext j
        by_cases hj : (j : ℕ) = i + 1
        · rw [show j = ⟨i + 1, by omega⟩ from Fin.ext hj]
          exact Fin.ext (h.trans hq1.symm)
        · exact hag j hj
      rw [if_pos hpq, hval, h, weight_one, one_div]
    · have hpq' : p = q' := by
        apply Subtype.ext
        funext j
        by_cases hj : (j : ℕ) = i + 1
        · rw [show j = ⟨i + 1, by omega⟩ from Fin.ext hj]
          exact Fin.ext (h.trans hq1'.symm)
        · rw [hag j hj, hq' j hj]
      have hpq : p ≠ q := fun e => by
        subst e
        omega
      rw [if_neg hpq, if_pos hpq', hval, h]
  · have hpq : p ≠ q := fun e => hag fun j _ => by rw [e]
    have hpq' : p ≠ q' := fun e => hag fun j hj => by rw [e, hq' j hj]
    rw [if_neg hpq, if_neg hpq']
    unfold tl
    rw [if_neg fun hh => hag hh.1]

/-- A walk that is at the vertex `1` at the positions `i` and `i + 2` is an eigenvector of the
generator `i`, with the eigenvalue `δ`. -/
theorem tl_mulVec_single_of_ends_eq_one (δ : K) {i : Fin (n - 1)} {q : Path r n ℓ}
    (h0 : q.vertex i = 1) (h2 : q.vertex (i + 2) = 1) :
    tl δ r n ℓ i *ᵥ Pi.single q 1 = δ • Pi.single q 1 := by
  funext p
  rw [Matrix.mulVec_single_one, Matrix.col_apply, tl_apply_of_ends_eq_one δ h0 h2, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- **Raising a walk.** Let the walk `q` be at the vertex `2` at the positions `i` and `i + 2` and
at the vertex `1` between them, and let `q'` be the walk that is at the vertex `3` between them
and agrees with `q` elsewhere. Then `δ e_i - 1` sends `q` to `λ_3` times `q'`. -/
theorem smul_tl_sub_one_mulVec_single (hδ : δ ≠ 0) {i : Fin (n - 1)} {q q' : Path r n ℓ}
    (h0 : q.vertex i = 2) (h2 : q.vertex (i + 2) = 2) (h1 : q.vertex (i + 1) = 1)
    (h1' : q'.vertex (i + 1) = 3) (hq' : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → q'.1 j = q.1 j) :
    (δ • tl δ r n ℓ i - 1) *ᵥ Pi.single q 1 = weight δ 3 • Pi.single q' 1 := by
  have hne : q' ≠ q := fun e => by
    rw [e, h1] at h1'
    omega
  funext p
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.sub_apply, Matrix.smul_apply,
    tl_apply_of_ends_eq_two δ h0 h2 h1 h1' hq', Matrix.one_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, smul_eq_mul]
  by_cases hp : p = q
  · rw [if_pos hp, if_pos hp, if_neg (fun e => hne (e.symm.trans hp)), mul_inv_cancel₀ hδ,
      sub_self, mul_zero]
  · rw [if_neg hp, if_neg hp, sub_zero]
    by_cases hp' : p = q'
    · rw [if_pos hp', if_pos hp', mul_one, mul_div_cancel₀ _ hδ]
    · rw [if_neg hp', if_neg hp', mul_zero, mul_zero]

end Walks

/-! ### The generators at the code walks -/

section Code

variable {K : Type*} [Field K] {r Q : ℕ} {δ : K}

/-- Changing the bit `k` changes a code walk at the position `4 k + 2` only. -/
theorem codeVertex_update_of_ne (b : Fin Q → Bool) (k : Fin Q) (c : Bool) {j : ℕ}
    (hj : j ≠ 4 * k + 2) : codeVertex (Function.update b k c) j = codeVertex b j := by
  unfold codeVertex
  by_cases h0 : j % 4 = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    by_cases h2 : j % 4 = 2
    · rw [if_pos h2, if_pos h2]
      by_cases hQ : j / 4 < Q
      · rw [dif_pos hQ, dif_pos hQ, Function.update_of_ne]
        intro e
        have e' : j / 4 = k := congrArg Fin.val e
        omega
      · rw [dif_neg hQ, dif_neg hQ]
    · rw [if_neg h2, if_neg h2]

/-- A code walk is at the vertex `2` at the odd positions. -/
theorem codeVertex_of_odd (b : Fin Q → Bool) {j : ℕ} (hj : j % 2 = 1) : codeVertex b j = 2 := by
  unfold codeVertex
  rw [if_neg (by omega), if_neg (by omega)]

/-- The code walk of a bit string whose bit `k` is `false` is an eigenvector of the first
generator of the block `k`, with the eigenvalue `δ`. -/
theorem tl_four_mul_mulVec_codeWalk (δ : K) (hr : 4 ≤ r) (b : Fin Q → Bool) (k : Fin Q)
    (hb : b k = false) :
    tl δ r (4 * Q) 1 ⟨4 * k, by have := k.isLt; omega⟩ *ᵥ Pi.single (codeWalk hr b) 1 =
      δ • Pi.single (codeWalk hr b) 1 := by
  have hk := k.isLt
  refine tl_mulVec_single_of_ends_eq_one δ ?_ ?_
  · change (codeWalk hr b).vertex (4 * k) = 1
    rw [vertex_codeWalk hr b (by omega), codeVertex_four_mul]
  · change (codeWalk hr b).vertex (4 * k + 2) = 1
    rw [vertex_codeWalk hr b (by omega), codeVertex_four_mul_add_two, hb]
    rfl

/-- The code walk of a bit string whose bit `k` is `false` is an eigenvector of the third
generator of the block `k`, with the eigenvalue `δ`. -/
theorem tl_four_mul_add_two_mulVec_codeWalk (δ : K) (hr : 4 ≤ r) (b : Fin Q → Bool) (k : Fin Q)
    (hb : b k = false) :
    tl δ r (4 * Q) 1 ⟨4 * k + 2, by have := k.isLt; omega⟩ *ᵥ Pi.single (codeWalk hr b) 1 =
      δ • Pi.single (codeWalk hr b) 1 := by
  have hk := k.isLt
  refine tl_mulVec_single_of_ends_eq_one δ ?_ ?_
  · change (codeWalk hr b).vertex (4 * k + 2) = 1
    rw [vertex_codeWalk hr b (by omega), codeVertex_four_mul_add_two, hb]
    rfl
  · change (codeWalk hr b).vertex (4 * k + 2 + 2) = 1
    rw [vertex_codeWalk hr b (by omega), show 4 * (k : ℕ) + 2 + 2 = 4 * (k + 1) by ring,
      codeVertex_four_mul]

/-- **Raising a bit of a code walk.** The second generator `e` of the block `k` raises the bit
`k`: `δ e - 1` sends the code walk of a bit string whose bit `k` is `false` to `λ_3` times the
code walk of the bit string with the bit `k` set to `true`. -/
theorem smul_tl_sub_one_mulVec_codeWalk (hδ : δ ≠ 0) (hr : 4 ≤ r) (b : Fin Q → Bool) (k : Fin Q)
    (hb : b k = false) :
    (δ • tl δ r (4 * Q) 1 ⟨4 * k + 1, by have := k.isLt; omega⟩ - 1) *ᵥ
        Pi.single (codeWalk hr b) 1 =
      weight δ 3 • Pi.single (codeWalk hr (Function.update b k true)) 1 := by
  have hk := k.isLt
  refine smul_tl_sub_one_mulVec_single hδ ?_ ?_ ?_ ?_ ?_
  · change (codeWalk hr b).vertex (4 * k + 1) = 2
    rw [vertex_codeWalk hr b (by omega), codeVertex_of_odd b (by omega)]
  · change (codeWalk hr b).vertex (4 * k + 1 + 2) = 2
    rw [vertex_codeWalk hr b (by omega), codeVertex_of_odd b (by omega)]
  · change (codeWalk hr b).vertex (4 * k + 2) = 1
    rw [vertex_codeWalk hr b (by omega), codeVertex_four_mul_add_two, hb]
    rfl
  · change (codeWalk hr (Function.update b k true)).vertex (4 * k + 2) = 3
    rw [vertex_codeWalk hr _ (by omega), codeVertex_four_mul_add_two, Function.update_self]
    rfl
  · intro j hj
    apply Fin.ext
    rw [codeWalk_apply_val, codeWalk_apply_val]
    exact codeVertex_update_of_ne b k true hj

end Code

/-! ### The exchange of two blocks on the code walks -/

section Swap

variable {K : Type*} [Field K] {r : ℕ}

/-- **The exchange of two blocks exchanges the two bits of a code walk.** Let the weights
`λ_1, …, λ_{r-1}` of the generic path model at the loop value `δ` not vanish, let `8 < r`, and
let `x`, `y` be scalars with `x² + y² + x y δ = 0`. On the walks of eight steps, the exchange of
the two blocks of four strands with the crossings `x + y e_i` sends the code walk of the bits
`b₀, b₁` to `(x y)⁸` times the code walk of the bits `b₁, b₀`. -/
theorem blockSwap_tlOrZero_mulVec_single {δ x y : K} (hr : 8 < r)
    (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) (hxy : x ^ 2 + y ^ 2 + x * y * δ = 0)
    (b₀ b₁ : Bool) :
    JonesForm.blockSwap x y (tlOrZero δ r (4 * 2) 1) *ᵥ
        Pi.single (codeWalk (by omega) ![b₀, b₁]) 1 =
      (x * y) ^ 8 • Pi.single (codeWalk (by omega) ![b₁, b₀]) 1 := by
  have hr4 : 4 ≤ r := by omega
  have hδ : δ ≠ 0 := by
    have h2 := hw 2 (by omega) (by omega)
    rwa [weight_two] at h2
  have h3 : weight δ 3 ≠ 0 := hw 3 (by omega) (by omega)
  have hrel : JonesForm.Relations δ (tlOrZero δ r (4 * 2) 1) 7 :=
    relations_tlOrZero (by omega) hw 1
  have hE : ∀ (i : ℕ) (hi : i < 4 * 2 - 1),
      tlOrZero δ r (4 * 2) 1 i = tl δ r (4 * 2) 1 ⟨i, hi⟩ :=
    fun i hi => tlOrZero_of_lt δ r (4 * 2) 1 hi
  generalize hX : JonesForm.blockSwap x y (tlOrZero δ r (4 * 2) 1) = X
  generalize tlOrZero δ r (4 * 2) 1 = E at hX hrel hE
  -- the three identities of the exchange
  have hX5 : X * E 5 = E 1 * X := by
    rw [← hX]
    exact hrel.blockSwap_mul_gen_five hxy le_rfl
  have hX1 : X * E 1 = E 5 * X := by
    rw [← hX]
    exact hrel.blockSwap_mul_gen_one hxy le_rfl
  have hXZ : X * (E 0 * E 2 * E 4 * E 6) = (x * y) ^ 8 • (E 0 * E 2 * E 4 * E 6) := by
    rw [← hX]
    exact hrel.blockSwap_mul_cups hxy le_rfl
  have hXc1 : X * (δ • E 1 - 1) = (δ • E 5 - 1) * X := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hX1, mul_one, one_mul]
  have hXc5 : X * (δ • E 5 - 1) = (δ • E 1 - 1) * X := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hX5, mul_one, one_mul]
  -- the generators at the code walks
  have F0 : (E 0 * E 2 * E 4 * E 6) *ᵥ Pi.single (codeWalk hr4 ![false, false]) 1 =
      δ ^ 4 • Pi.single (codeWalk hr4 ![false, false]) 1 := by
    have e0 : E 0 *ᵥ Pi.single (codeWalk hr4 ![false, false]) 1 =
        δ • Pi.single (codeWalk hr4 ![false, false]) 1 := by
      rw [hE 0 (by omega)]
      exact tl_four_mul_mulVec_codeWalk δ hr4 ![false, false] 0 rfl
    have e2 : E 2 *ᵥ Pi.single (codeWalk hr4 ![false, false]) 1 =
        δ • Pi.single (codeWalk hr4 ![false, false]) 1 := by
      rw [hE 2 (by omega)]
      exact tl_four_mul_add_two_mulVec_codeWalk δ hr4 ![false, false] 0 rfl
    have e4 : E 4 *ᵥ Pi.single (codeWalk hr4 ![false, false]) 1 =
        δ • Pi.single (codeWalk hr4 ![false, false]) 1 := by
      rw [hE 4 (by omega)]
      exact tl_four_mul_mulVec_codeWalk δ hr4 ![false, false] 1 rfl
    have e6 : E 6 *ᵥ Pi.single (codeWalk hr4 ![false, false]) 1 =
        δ • Pi.single (codeWalk hr4 ![false, false]) 1 := by
      rw [hE 6 (by omega)]
      exact tl_four_mul_add_two_mulVec_codeWalk δ hr4 ![false, false] 1 rfl
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [e6, e4, e2, e0, Matrix.mulVec_smul, smul_smul]
    congr 1
    ring
  have F1 : ∀ b : Bool, (δ • E 1 - 1) *ᵥ Pi.single (codeWalk hr4 ![false, b]) 1 =
      weight δ 3 • Pi.single (codeWalk hr4 ![true, b]) 1 := fun b => by
    have e : Function.update ![false, b] 0 true = ![true, b] := by
      funext i
      fin_cases i <;> rfl
    rw [hE 1 (by omega), ← e]
    exact smul_tl_sub_one_mulVec_codeWalk hδ hr4 ![false, b] 0 rfl
  have F5 : ∀ b : Bool, (δ • E 5 - 1) *ᵥ Pi.single (codeWalk hr4 ![b, false]) 1 =
      weight δ 3 • Pi.single (codeWalk hr4 ![b, true]) 1 := fun b => by
    have e : Function.update ![b, false] 1 true = ![b, true] := by
      funext i
      fin_cases i <;> rfl
    rw [hE 5 (by omega), ← e]
    exact smul_tl_sub_one_mulVec_codeWalk hδ hr4 ![b, false] 1 rfl
  -- the four code walks
  have T00 : X *ᵥ Pi.single (codeWalk hr4 ![false, false]) 1 =
      (x * y) ^ 8 • Pi.single (codeWalk hr4 ![false, false]) 1 := by
    have e : δ ^ 4 • (X *ᵥ Pi.single (codeWalk hr4 ![false, false]) 1) =
        δ ^ 4 • (x * y) ^ 8 • Pi.single (codeWalk hr4 ![false, false]) 1 := by
      rw [← Matrix.mulVec_smul, ← F0, Matrix.mulVec_mulVec, hXZ, Matrix.smul_mulVec, F0,
        smul_comm]
    exact smul_right_injective _ (pow_ne_zero 4 hδ) e
  have T10 : X *ᵥ Pi.single (codeWalk hr4 ![true, false]) 1 =
      (x * y) ^ 8 • Pi.single (codeWalk hr4 ![false, true]) 1 := by
    have e : weight δ 3 • (X *ᵥ Pi.single (codeWalk hr4 ![true, false]) 1) =
        weight δ 3 • (x * y) ^ 8 • Pi.single (codeWalk hr4 ![false, true]) 1 := by
      rw [← Matrix.mulVec_smul, ← F1 false, Matrix.mulVec_mulVec, hXc1, ← Matrix.mulVec_mulVec,
        T00, Matrix.mulVec_smul, F5 false, smul_comm]
    exact smul_right_injective _ h3 e
  have T01 : X *ᵥ Pi.single (codeWalk hr4 ![false, true]) 1 =
      (x * y) ^ 8 • Pi.single (codeWalk hr4 ![true, false]) 1 := by
    have e : weight δ 3 • (X *ᵥ Pi.single (codeWalk hr4 ![false, true]) 1) =
        weight δ 3 • (x * y) ^ 8 • Pi.single (codeWalk hr4 ![true, false]) 1 := by
      rw [← Matrix.mulVec_smul, ← F5 false, Matrix.mulVec_mulVec, hXc5, ← Matrix.mulVec_mulVec,
        T00, Matrix.mulVec_smul, F1 false, smul_comm]
    exact smul_right_injective _ h3 e
  have T11 : X *ᵥ Pi.single (codeWalk hr4 ![true, true]) 1 =
      (x * y) ^ 8 • Pi.single (codeWalk hr4 ![true, true]) 1 := by
    have e : weight δ 3 • (X *ᵥ Pi.single (codeWalk hr4 ![true, true]) 1) =
        weight δ 3 • (x * y) ^ 8 • Pi.single (codeWalk hr4 ![true, true]) 1 := by
      calc weight δ 3 • (X *ᵥ Pi.single (codeWalk hr4 ![true, true]) 1)
          = X *ᵥ ((δ • E 1 - 1) *ᵥ Pi.single (codeWalk hr4 ![false, true]) 1) := by
            rw [F1 true, Matrix.mulVec_smul]
        _ = (δ • E 5 - 1) *ᵥ (X *ᵥ Pi.single (codeWalk hr4 ![false, true]) 1) := by
            rw [Matrix.mulVec_mulVec, hXc1, ← Matrix.mulVec_mulVec]
        _ = weight δ 3 • (x * y) ^ 8 • Pi.single (codeWalk hr4 ![true, true]) 1 := by
            rw [T01, Matrix.mulVec_smul, F5 true, smul_comm]
    exact smul_right_injective _ h3 e
  cases b₀ <;> cases b₁ <;> assumption

/-- **The column of the exchange of two blocks at a code walk.** Under the hypotheses of
`blockSwap_tlOrZero_mulVec_single`, the column at the code walk of two bits has the entry
`(x y)⁸` at the code walk of the two bits exchanged and no other entry. -/
theorem blockSwap_tlOrZero_apply_codeWalk {δ x y : K} (hr : 8 < r)
    (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) (hxy : x ^ 2 + y ^ 2 + x * y * δ = 0)
    (β : Fin 2 → Bool) (q : Path r (4 * 2) 1) :
    JonesForm.blockSwap x y (tlOrZero δ r (4 * 2) 1) q (codeWalk (by omega) β) =
      if q = codeWalk (by omega) (β ∘ Equiv.swap 0 1) then (x * y) ^ 8 else 0 := by
  have h1 : β = ![β 0, β 1] := by
    funext i
    fin_cases i <;> rfl
  have h2 : β ∘ Equiv.swap 0 1 = ![β 1, β 0] := by
    funext i
    fin_cases i <;> simp
  have key := congrFun (blockSwap_tlOrZero_mulVec_single hr hw hxy (β 0) (β 1)) q
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, ← h1, ← h2] at key
  exact key

/-! ### The normal form of the swap word -/

/-- The normal form of the swap word of the first two blocks, with letters written as numbers,
is the exchange of two blocks built from the matrices of the generators, with the crossings
`1 + z e_i`. -/
theorem normWordNat_swapNat_zero (z : K) (r ℓ : ℕ) :
    normWordNat z r (4 * 2) ℓ (JonesDichotomy.swapNat 0) =
      JonesForm.blockSwap 1 z (tlOrZero (-z - z⁻¹) r (4 * 2) ℓ) := by
  have hl : ∀ i : ℕ, normLetterNat z r (4 * 2) ℓ (i, true) =
      JonesForm.crossing 1 z (tlOrZero (-z - z⁻¹) r (4 * 2) ℓ) i := fun i => by
    unfold JonesForm.crossing normLetterNat
    rw [if_pos rfl, one_smul]
  unfold JonesDichotomy.swapNat normWordNat JonesForm.blockSwap JonesForm.strand
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hl, mul_assoc,
    Nat.mul_zero, Nat.zero_add]

/-- **The column of the normal form of the swap word at a code walk.** Let `z` be a nonzero
element of a field whose weights `λ_1, …, λ_{r-1}` at the loop value `-z - z⁻¹` do not vanish,
and let `8 < r`. In the generic path model on the walks of eight steps, the normal form of the
swap word of the first two blocks divided by `z⁸` has, in the column of the code walk of two
bits, the entry `1` at the code walk of the two bits exchanged and no other entry. -/
theorem normWordNat_swapNat_codeWalk {z : K} (hz : z ≠ 0) (hr : 8 < r)
    (hw : ∀ j, 0 < j → j < r → weight (-z - z⁻¹) j ≠ 0) (β : Fin 2 → Bool)
    (q : Path r (4 * 2) 1) :
    (z⁻¹ ^ 8 • normWordNat z r (4 * 2) 1 (JonesDichotomy.swapNat 0)) q (codeWalk (by omega) β) =
      if q = codeWalk (by omega) (β ∘ Equiv.swap 0 1) then 1 else 0 := by
  have hδ : (1 : K) ^ 2 + z ^ 2 + 1 * z * (-z - z⁻¹) = 0 := by
    field_simp
    ring
  rw [Matrix.smul_apply, normWordNat_swapNat_zero, blockSwap_tlOrZero_apply_codeWalk hr hw hδ,
    one_mul, smul_eq_mul, mul_ite, mul_zero, ← mul_pow, inv_mul_cancel₀ hz, one_pow]

end Swap

end JonesRep.Generic
