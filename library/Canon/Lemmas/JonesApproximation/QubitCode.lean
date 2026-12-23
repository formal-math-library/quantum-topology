import Canon.Lemmas.JonesApproximation.Locality
import Canon.Lemmas.Quantum.Register.Measure

/-!
# The qubit code in the path model

A register of `Q` qubits is encoded in the walks of `4 Q` steps from the vertex `1` to itself on
the line graph with vertices `1, …, r - 1`, for `r ≥ 4`: each qubit takes four steps, the bit
`false` being the walk `1, 2, 1, 2, 1` and the bit `true` the walk `1, 2, 3, 2, 1`.

* `JonesApproximation.codeWalk`: the walk of a bit string; `JonesApproximation.decode` reads the
  bits off a walk, and the code walks are the walks that visit `1` at every multiple of `4`.
* `JonesApproximation.codeVec`: a vector on bit strings as a vector on walks.
* `JonesApproximation.blockMatrix_mulVec_codeVec`: a matrix on the walks of a block of qubits
  that acts on the code walks of the block as a matrix `a` on its bit strings acts, placed on the
  block, on the code vectors of the register as `a` placed on the qubits of the block.
* `JonesApproximation.shadowWalk`: a second, disjoint family of walks of a block of at least two
  qubits indexed by the bit strings: the code walk with the vertex `3` at the position `4`.
* `JonesApproximation.codeUnitary`: the matrix on the walks of a block of at least two qubits
  that acts on the code walks as a given matrix, on the shadow walks as its entrywise complex
  conjugate and as the identity on the other walks. It is special unitary when the given matrix
  is unitary, and its entries are `0`, `1`, entries of the given matrix and their conjugates.
  `JonesApproximation.Uhat` is the case of a gate on the first qubits of the block.
-/

namespace JonesApproximation

open JonesRep Matrix

variable {r Q : ℕ}

/-! ### Code walks -/

/-- The vertex of the code walk of a bit string after `j` steps: `1` at the multiples of `4`,
`2` at the odd positions, and at the position `4 i + 2` the vertex `3` if the bit `i` is `true`
and `1` if it is `false`. -/
def codeVertex (b : Fin Q → Bool) (j : ℕ) : ℕ :=
  if j % 4 = 0 then 1
  else if j % 4 = 2 then (if h : j / 4 < Q then (if b ⟨j / 4, h⟩ then 3 else 1) else 1)
  else 2

/-- A code walk never visits the vertex `0`. -/
theorem codeVertex_ne_zero (b : Fin Q → Bool) (j : ℕ) : codeVertex b j ≠ 0 := by
  unfold codeVertex
  split_ifs <;> omega

/-- A code walk stays below the vertex `4`. -/
theorem codeVertex_lt (b : Fin Q → Bool) (j : ℕ) : codeVertex b j < 4 := by
  unfold codeVertex
  split_ifs <;> omega

/-- Consecutive vertices of a code walk are neighbours. -/
theorem codeVertex_step (b : Fin Q → Bool) (j : ℕ) :
    codeVertex b j + 1 = codeVertex b (j + 1) ∨ codeVertex b (j + 1) + 1 = codeVertex b j := by
  unfold codeVertex
  split_ifs <;> omega

/-- A code walk visits the vertex `1` at the multiples of `4`. -/
theorem codeVertex_four_mul (b : Fin Q → Bool) (i : ℕ) : codeVertex b (4 * i) = 1 := by
  unfold codeVertex
  rw [if_pos (Nat.mul_mod_right 4 i)]

/-- A code walk visits the vertex `3` or `1` at the position `4 i + 2`, according to the bit
`i`. -/
theorem codeVertex_four_mul_add_two (b : Fin Q → Bool) (i : Fin Q) :
    codeVertex b (4 * i + 2) = if b i then 3 else 1 := by
  have h1 : (4 * (i : ℕ) + 2) % 4 = 2 := by omega
  have h2 : (4 * (i : ℕ) + 2) / 4 = i := by omega
  unfold codeVertex
  have e : (⟨(4 * (i : ℕ) + 2) / 4, by rw [h2]; exact i.isLt⟩ : Fin Q) = i := Fin.ext h2
  rw [if_neg (by omega), if_pos h1, dif_pos (by rw [h2]; exact i.isLt), e]

/-- The sequence of vertices of a code walk is a walk from `1` to `1`. -/
theorem isPath_codeVertex (hr : 4 ≤ r) (b : Fin Q → Bool) :
    IsPath r (4 * Q) 1
      (fun j => (⟨codeVertex b j, lt_of_lt_of_le (codeVertex_lt b j) hr⟩ : Fin r)) := by
  refine ⟨?_, ?_, fun j => codeVertex_ne_zero b j, fun j => ?_⟩
  · have := codeVertex_four_mul b 0
    simpa using this
  · have := codeVertex_four_mul b Q
    simpa using this
  · have := codeVertex_step b j
    simpa using this

/-- The code walk of a bit string on `Q` qubits: the walk of `4 Q` steps from `1` to `1` that
takes, for each qubit in turn, the four steps `1, 2, 1, 2, 1` if its bit is `false` and the four
steps `1, 2, 3, 2, 1` if its bit is `true`. -/
def codeWalk (hr : 4 ≤ r) (b : Fin Q → Bool) : Path r (4 * Q) 1 :=
  ⟨fun j => ⟨codeVertex b j, lt_of_lt_of_le (codeVertex_lt b j) hr⟩, isPath_codeVertex hr b⟩

/-- The vertices of a code walk. -/
theorem codeWalk_apply_val (hr : 4 ≤ r) (b : Fin Q → Bool) (j : Fin (4 * Q + 1)) :
    ((codeWalk hr b).1 j : ℕ) = codeVertex b j :=
  rfl

/-- The vertices of a code walk. -/
theorem vertex_codeWalk (hr : 4 ≤ r) (b : Fin Q → Bool) {j : ℕ} (hj : j ≤ 4 * Q) :
    (codeWalk hr b).vertex j = codeVertex b j := by
  rw [Path.vertex_eq _ (by omega)]
  rfl

/-- A code walk visits the vertex `1` at the multiples of `4`. -/
theorem vertex_codeWalk_four_mul (hr : 4 ≤ r) (b : Fin Q → Bool) {i : ℕ} (hi : i ≤ Q) :
    (codeWalk hr b).vertex (4 * i) = 1 := by
  rw [vertex_codeWalk hr b (by omega), codeVertex_four_mul]

/-- The bits read off a walk of `4 Q` steps: the bit `i` is `true` when the walk visits the
vertex `3` at the position `4 i + 2`. -/
def decode (P : Path r (4 * Q) 1) : Fin Q → Bool :=
  fun i => decide (P.vertex (4 * i + 2) = 3)

/-- The bits read off a code walk are those of its bit string. -/
theorem decode_codeWalk (hr : 4 ≤ r) (b : Fin Q → Bool) : decode (codeWalk hr b) = b := by
  funext i
  have hi := i.isLt
  unfold decode
  rw [vertex_codeWalk hr b (by omega), codeVertex_four_mul_add_two]
  cases b i <;> simp

/-- Different bit strings have different code walks. -/
theorem codeWalk_injective (hr : 4 ≤ r) :
    Function.Injective (codeWalk hr : (Fin Q → Bool) → Path r (4 * Q) 1) := by
  intro b b' h
  rw [← decode_codeWalk hr b, ← decode_codeWalk hr b', h]

/-- For `r ≥ 4` there are at least two walks of a block of `K + 2` qubits. -/
theorem nontrivial_path_block (hr : 4 ≤ r) (K : ℕ) : Nontrivial (Path r (4 * (K + 2)) 1) := by
  refine ⟨⟨codeWalk hr fun _ => false, codeWalk hr fun _ => true, fun h => ?_⟩⟩
  have h1 := congrFun (codeWalk_injective hr h) ⟨0, by omega⟩
  exact Bool.false_ne_true h1

/-- A walk of `4 Q` steps from `1` to `1` is a code walk exactly when it visits the vertex `1`
at every multiple of `4`. -/
theorem codeWalk_decode_iff (hr : 4 ≤ r) (P : Path r (4 * Q) 1) :
    codeWalk hr (decode P) = P ↔ ∀ i, i ≤ Q → P.vertex (4 * i) = 1 := by
  constructor
  · intro h i hi
    rw [← h]
    exact vertex_codeWalk_four_mul hr _ hi
  · intro h
    apply Subtype.ext
    funext j
    apply Fin.ext
    rw [codeWalk_apply_val]
    have hj := j.isLt
    have h0 := h ((j : ℕ) / 4) (by omega)
    rw [Path.vertex_eq _ (by omega)] at h0
    by_cases hj0 : (j : ℕ) % 4 = 0
    · have e : (⟨4 * ((j : ℕ) / 4), by omega⟩ : Fin (4 * Q + 1)) = j := Fin.ext (by simp; omega)
      rw [e] at h0
      unfold codeVertex
      rw [if_pos hj0, h0]
    · have hq : (j : ℕ) / 4 < Q := by omega
      have h4 := h ((j : ℕ) / 4 + 1) (by omega)
      rw [Path.vertex_eq _ (by omega)] at h4
      have s0 := P.step (k := 4 * ((j : ℕ) / 4)) (by omega)
      have s1 := P.step (k := 4 * ((j : ℕ) / 4) + 1) (by omega)
      have s2 := P.step (k := 4 * ((j : ℕ) / 4) + 2) (by omega)
      have s3 := P.step (k := 4 * ((j : ℕ) / 4) + 3) (by omega)
      have n1 := P.val_ne_zero ⟨4 * ((j : ℕ) / 4) + 1, by omega⟩
      have n2 := P.val_ne_zero ⟨4 * ((j : ℕ) / 4) + 2, by omega⟩
      have n3 := P.val_ne_zero ⟨4 * ((j : ℕ) / 4) + 3, by omega⟩
      have e4 : (⟨4 * ((j : ℕ) / 4) + 3 + 1, by omega⟩ : Fin (4 * Q + 1)) =
          ⟨4 * ((j : ℕ) / 4 + 1), by omega⟩ := Fin.ext (by simp; omega)
      rw [e4] at s3
      have d : decode P ⟨(j : ℕ) / 4, hq⟩ =
          decide ((P.1 ⟨4 * ((j : ℕ) / 4) + 2, by omega⟩ : ℕ) = 3) := by
        unfold decode
        rw [Path.vertex_eq _ (by simp; omega)]
      unfold codeVertex
      rw [if_neg hj0]
      by_cases hj2 : (j : ℕ) % 4 = 2
      · have e : (⟨4 * ((j : ℕ) / 4) + 2, by omega⟩ : Fin (4 * Q + 1)) = j :=
          Fin.ext (by simp; omega)
        rw [if_pos hj2, dif_pos hq, d]
        rw [e] at s1 s2 n2 ⊢
        by_cases h3 : (P.1 j : ℕ) = 3
        · simp [h3]
        · simp only [h3, decide_false, Bool.false_eq_true, if_false]
          omega
      · rw [if_neg hj2]
        by_cases hj1 : (j : ℕ) % 4 = 1
        · have e : (⟨4 * ((j : ℕ) / 4) + 1, by omega⟩ : Fin (4 * Q + 1)) = j :=
            Fin.ext (by simp; omega)
          rw [e] at s0 s1 n1
          omega
        · have e : (⟨4 * ((j : ℕ) / 4) + 3, by omega⟩ : Fin (4 * Q + 1)) = j :=
            Fin.ext (by simp; omega)
          rw [e] at s2 s3 n3
          omega

/-! ### Code vectors -/

/-- A vector on the bit strings of `Q` qubits as a vector on the walks of `4 Q` steps: its value
at the code walk of a bit string is the value at the bit string, and its value at a walk that is
not a code walk is `0`. -/
def codeVec (hr : 4 ≤ r) (v : (Fin Q → Bool) → ℂ) : Path r (4 * Q) 1 → ℂ :=
  fun P => if codeWalk hr (decode P) = P then v (decode P) else 0

/-- The value of a code vector at a code walk. -/
@[simp]
theorem codeVec_codeWalk (hr : 4 ≤ r) (v : (Fin Q → Bool) → ℂ) (b : Fin Q → Bool) :
    codeVec hr v (codeWalk hr b) = v b := by
  unfold codeVec
  rw [decode_codeWalk, if_pos rfl]

/-- A code vector vanishes at the walks that are not code walks. -/
theorem codeVec_of_ne (hr : 4 ≤ r) (v : (Fin Q → Bool) → ℂ) {P : Path r (4 * Q) 1}
    (hP : codeWalk hr (decode P) ≠ P) : codeVec hr v P = 0 :=
  if_neg hP

/-- A code vector vanishes off the range of the code walks. -/
theorem codeVec_of_not_mem_range (hr : 4 ≤ r) (v : (Fin Q → Bool) → ℂ) {P : Path r (4 * Q) 1}
    (hP : P ∉ Set.range (codeWalk hr : (Fin Q → Bool) → Path r (4 * Q) 1)) :
    codeVec hr v P = 0 :=
  codeVec_of_ne hr v fun h => hP ⟨_, h⟩

/-- A code vector is the extension by zero of the vector along the code walks. -/
theorem codeVec_eq_sum (hr : 4 ≤ r) (v : (Fin Q → Bool) → ℂ) (P : Path r (4 * Q) 1) :
    codeVec hr v P = ∑ b, if codeWalk hr b = P then v b else 0 := by
  by_cases hP : codeWalk hr (decode P) = P
  · rw [Finset.sum_eq_single (decode P), if_pos hP]
    · unfold codeVec
      rw [if_pos hP]
    · intro b _ hb
      rw [if_neg]
      intro h
      apply hb
      rw [← h, decode_codeWalk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [codeVec_of_ne hr v hP]
    symm
    refine Finset.sum_eq_zero fun b _ => if_neg fun h => hP ?_
    rw [← h, decode_codeWalk]

/-- A sum over walks against a code vector is a sum over bit strings. -/
theorem sum_mul_codeVec (hr : 4 ≤ r) (f : Path r (4 * Q) 1 → ℂ) (v : (Fin Q → Bool) → ℂ) :
    ∑ P, f P * codeVec hr v P = ∑ b, f (codeWalk hr b) * v b := by
  symm
  refine Fintype.sum_of_injective (codeWalk hr) (codeWalk_injective hr) _ _ ?_ ?_
  · intro P hP
    rw [codeVec_of_not_mem_range hr v hP, mul_zero]
  · intro b
    rw [codeVec_codeWalk]

/-- A code vector has the norm of the vector on bit strings: the sums of the squared absolute
values of their entries agree. -/
theorem sum_normSq_codeVec (hr : 4 ≤ r) (v : (Fin Q → Bool) → ℂ) :
    ∑ P, Complex.normSq (codeVec hr v P) = ∑ b, Complex.normSq (v b) := by
  symm
  refine Fintype.sum_of_injective (codeWalk hr) (codeWalk_injective hr) _ _ ?_ ?_
  · intro P hP
    rw [codeVec_of_not_mem_range hr v hP, map_zero]
  · intro b
    rw [codeVec_codeWalk]

/-! ### Blocks of qubits -/

variable {p K : ℕ}

/-- The vertices of the code walk of the bits of a block of qubits are those of the code walk of
the register, at the positions of the block. -/
theorem codeVertex_window (hK : p + K ≤ Q) (b : Fin Q → Bool) {j : ℕ} (hj : j ≤ 4 * K) :
    codeVertex (Quantum.Register.window hK b) j = codeVertex b (4 * p + j) := by
  have h1 : (4 * p + j) % 4 = j % 4 := by omega
  have h2 : (4 * p + j) / 4 = p + j / 4 := by omega
  unfold codeVertex
  rw [h1]
  by_cases h0 : j % 4 = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    by_cases h3 : j % 4 = 2
    · have hjK : j / 4 < K := by omega
      have hjQ : (4 * p + j) / 4 < Q := by omega
      have e : (⟨(4 * p + j) / 4, hjQ⟩ : Fin Q) = ⟨p + j / 4, by omega⟩ := Fin.ext h2
      rw [if_pos h3, if_pos h3, dif_pos hjK, dif_pos hjQ, e]
      rfl
    · rw [if_neg h3, if_neg h3]

/-- The part of the code walk of a register on the strands of a block of qubits is the code walk
of the bits of the block. -/
theorem mid_codeWalk (hr : 4 ≤ r) (hK : p + K ≤ Q) (hsm : 4 * p + 4 * K ≤ 4 * Q)
    (b : Fin Q → Bool) :
    (codeWalk hr b).mid hsm = (codeWalk hr (Quantum.Register.window hK b)).1 := by
  funext j
  apply Fin.ext
  have hj := j.isLt
  rw [codeWalk_apply_val, codeVertex_window hK b (by omega)]
  rfl

/-- The part of a code walk on the strands of a block of qubits is a walk from `1` to `1`. -/
theorem isPath_mid_codeWalk (hr : 4 ≤ r) (hK : p + K ≤ Q) (hsm : 4 * p + 4 * K ≤ 4 * Q)
    (b : Fin Q → Bool) : IsPath r (4 * K) 1 ((codeWalk hr b).mid hsm) := by
  rw [mid_codeWalk hr hK hsm b]
  exact (codeWalk hr _).2

/-- The part of the code walk of a register on the strands of a block of qubits, as a walk, is
the code walk of the bits of the block. -/
theorem midPath_codeWalk (hr : 4 ≤ r) (hK : p + K ≤ Q) (hsm : 4 * p + 4 * K ≤ 4 * Q)
    (b : Fin Q → Bool) (h : IsPath r (4 * K) 1 ((codeWalk hr b).mid hsm)) :
    (codeWalk hr b).midPath hsm h = codeWalk hr (Quantum.Register.window hK b) :=
  Subtype.ext (mid_codeWalk hr hK hsm b)

/-- Two code walks are in the same class for a block of qubits exactly when their bit strings
agree on the qubits outside the block. -/
theorem blockRel_codeWalk_iff (hr : 4 ≤ r) (hK : p + K ≤ Q) (hsm : 4 * p + 4 * K ≤ 4 * Q)
    (b b' : Fin Q → Bool) :
    Path.BlockRel hsm 1 (codeWalk hr b) (codeWalk hr b') ↔
      ∀ i : Fin Q, (i : ℕ) < p ∨ p + K ≤ (i : ℕ) → b i = b' i := by
  constructor
  · intro h i hi
    have hiQ := i.isLt
    have h1 := congrArg Fin.val (h.2 ⟨4 * (i : ℕ) + 2, by omega⟩ (by dsimp only; omega))
    rw [codeWalk_apply_val, codeWalk_apply_val] at h1
    dsimp only at h1
    rw [codeVertex_four_mul_add_two, codeVertex_four_mul_add_two] at h1
    revert h1
    cases b i <;> cases b' i <;> simp
  · intro h
    refine ⟨⟨isPath_mid_codeWalk hr hK hsm b, isPath_mid_codeWalk hr hK hsm b'⟩, fun j hj => ?_⟩
    apply Fin.ext
    rw [codeWalk_apply_val, codeWalk_apply_val]
    have hjlt := j.isLt
    unfold codeVertex
    by_cases h0 : (j : ℕ) % 4 = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]
      by_cases h2 : (j : ℕ) % 4 = 2
      · have hq : (j : ℕ) / 4 < Q := by omega
        rw [if_pos h2, if_pos h2, dif_pos hq, dif_pos hq,
          h ⟨(j : ℕ) / 4, hq⟩ (by dsimp only; omega)]
      · rw [if_neg h2, if_neg h2]

/-- A walk in the block class of a code walk, whose part on the strands of the block is a code
walk, is a code walk. -/
theorem codeWalk_decode_of_blockRel (hr : 4 ≤ r) (hsm : 4 * p + 4 * K ≤ 4 * Q)
    {P : Path r (4 * Q) 1} {b' : Fin Q → Bool} (h : Path.BlockRel hsm 1 P (codeWalk hr b'))
    (hmid : codeWalk hr (decode (P.midPath hsm h.1.1)) = P.midPath hsm h.1.1) :
    codeWalk hr (decode P) = P := by
  rw [codeWalk_decode_iff]
  intro i hi
  by_cases ho : 4 * i < 4 * p ∨ 4 * p + 4 * K < 4 * i
  · rw [Path.vertex_eq _ (by omega), h.2 ⟨4 * i, by omega⟩ ho, codeWalk_apply_val]
    exact codeVertex_four_mul b' i
  · have h1 := (codeWalk_decode_iff hr _).mp hmid (i - p) (by omega)
    rw [Path.vertex_midPath hsm P h.1.1 (by omega)] at h1
    have e : 4 * p + 4 * (i - p) = 4 * i := by omega
    rw [e] at h1
    exact h1

/-- Let a matrix `M` on the walks of a block of `K` qubits act on the code walks as a matrix `a`
on the bit strings of `K` qubits: its entries at two code walks are the entries of `a`, and its
entries at a walk that is not a code walk and a code walk vanish. Then the block matrix of `M`
on the strands of the qubits `p, …, p + K - 1` of a register of `Q` qubits sends the code vector
of a vector `v` to the code vector of the image of `v` under `a` placed on these qubits. -/
theorem blockMatrix_mulVec_codeVec (hr : 4 ≤ r) (hK : p + K ≤ Q) (hsm : 4 * p + 4 * K ≤ 4 * Q)
    (M : Matrix (Path r (4 * K) 1) (Path r (4 * K) 1) ℂ)
    (a : Matrix (Fin K → Bool) (Fin K → Bool) ℂ)
    (h1 : ∀ β β', M (codeWalk hr β) (codeWalk hr β') = a β β')
    (h2 : ∀ q β', codeWalk hr (decode q) ≠ q → M q (codeWalk hr β') = 0)
    (v : (Fin Q → Bool) → ℂ) :
    (blockMatrix hsm M : Matrix (Path r (4 * Q) 1) (Path r (4 * Q) 1) ℂ) *ᵥ codeVec hr v =
      codeVec hr (Quantum.placeGate a Q p hK *ᵥ v) := by
  funext P
  change ∑ P', blockMatrix hsm M P P' * codeVec hr v P' = _
  rw [sum_mul_codeVec]
  by_cases hP : codeWalk hr (decode P) = P
  · rw [← hP, codeVec_codeWalk]
    change _ = ∑ b', Quantum.placeGate a Q p hK (decode P) b' * v b'
    refine Finset.sum_congr rfl fun b' _ => ?_
    congr 1
    rw [Quantum.Register.placeGate_eq_place, Quantum.Register.place_apply]
    by_cases hb : ∀ i : Fin Q, (i : ℕ) < p ∨ p + K ≤ (i : ℕ) → decode P i = b' i
    · have hrel := (blockRel_codeWalk_iff hr hK hsm (decode P) b').mpr hb
      rw [if_pos hb, blockMatrix_apply_of_blockRel hsm M hrel, midPath_codeWalk hr hK,
        midPath_codeWalk hr hK, h1]
    · rw [if_neg hb, blockMatrix_apply_of_not_blockRel hsm M
        (fun hrel => hb ((blockRel_codeWalk_iff hr hK hsm (decode P) b').mp hrel))]
  · rw [codeVec_of_ne hr _ hP]
    refine Finset.sum_eq_zero fun b' _ => ?_
    by_cases hrel : Path.BlockRel hsm 1 P (codeWalk hr b')
    · rw [blockMatrix_apply_of_blockRel hsm M hrel, midPath_codeWalk hr hK,
        h2 _ _ (fun hmid => hP (codeWalk_decode_of_blockRel hr hsm hrel hmid)), zero_mul]
    · rw [blockMatrix_apply_of_not_blockRel hsm M hrel, zero_mul]

/-! ### A special unitary matrix with a given action on the code -/

/-- The vertex after `j` steps of the shadow walk of a bit string: the vertex of its code walk,
except at the position `4`, where it is `3` instead of `1`. -/
def shadowVertex (b : Fin Q → Bool) (j : ℕ) : ℕ :=
  if j = 4 then 3 else codeVertex b j

/-- The sequence of vertices of a shadow walk on at least two qubits is a walk from `1` to
`1`. -/
theorem isPath_shadowVertex (hr : 4 ≤ r) (b : Fin (K + 2) → Bool) :
    IsPath r (4 * (K + 2)) 1
      (fun j => (⟨shadowVertex b j, by
        unfold shadowVertex
        split_ifs
        · omega
        · exact lt_of_lt_of_le (codeVertex_lt b j) hr⟩ : Fin r)) := by
  refine ⟨?_, ?_, fun j => ?_, fun j => ?_⟩
  · have h : shadowVertex b 0 = 1 := by
      unfold shadowVertex
      rw [if_neg (by omega)]
      exact codeVertex_four_mul b 0
    simpa using h
  · have h : shadowVertex b (4 * (K + 2)) = 1 := by
      unfold shadowVertex
      rw [if_neg (by omega), codeVertex_four_mul]
    simpa using h
  · change shadowVertex b j ≠ 0
    unfold shadowVertex
    split_ifs
    · omega
    · exact codeVertex_ne_zero b j
  · have h : shadowVertex b j + 1 = shadowVertex b (j + 1) ∨
        shadowVertex b (j + 1) + 1 = shadowVertex b j := by
      unfold shadowVertex codeVertex
      split_ifs <;> omega
    simpa using h

/-- The shadow walk of a bit string on `K + 2` qubits: its code walk with the vertex at the
position `4` changed from `1` to `3`. On the first two qubits it is the walk
`1, 2, x, 2, 3, 2, y, 2, 1`, where `x` and `y` are `3` or `1` according to the two bits, and on
the other qubits it is the code walk. -/
def shadowWalk (hr : 4 ≤ r) (b : Fin (K + 2) → Bool) : Path r (4 * (K + 2)) 1 :=
  ⟨_, isPath_shadowVertex hr b⟩

/-- The vertices of a shadow walk. -/
theorem vertex_shadowWalk (hr : 4 ≤ r) (b : Fin (K + 2) → Bool) {j : ℕ}
    (hj : j ≤ 4 * (K + 2)) : (shadowWalk hr b).vertex j = shadowVertex b j := by
  rw [Path.vertex_eq _ (by omega)]
  rfl

/-- The bits read off a shadow walk are those of its bit string. -/
theorem decode_shadowWalk (hr : 4 ≤ r) (b : Fin (K + 2) → Bool) :
    decode (shadowWalk hr b) = b := by
  funext i
  have hi := i.isLt
  unfold decode
  rw [vertex_shadowWalk hr b (by omega)]
  unfold shadowVertex
  rw [if_neg (by omega), codeVertex_four_mul_add_two]
  cases b i <;> simp

/-- A shadow walk is not a code walk. -/
theorem codeWalk_ne_shadowWalk (hr : 4 ≤ r) (b b' : Fin (K + 2) → Bool) :
    codeWalk hr b ≠ shadowWalk hr b' := by
  intro h
  have h1 := vertex_codeWalk_four_mul hr b (i := 1) (by omega)
  rw [h, vertex_shadowWalk hr b' (by omega)] at h1
  unfold shadowVertex at h1
  rw [if_pos rfl] at h1
  omega

/-- A shadow walk is not the code walk of the bits read off it. -/
theorem codeWalk_decode_shadowWalk_ne (hr : 4 ≤ r) (b : Fin (K + 2) → Bool) :
    codeWalk hr (decode (shadowWalk hr b)) ≠ shadowWalk hr b :=
  codeWalk_ne_shadowWalk hr _ b

/-- A walk of a block of `K + 2` qubits as the bit string of which it is the code walk, or the
bit string of which it is the shadow walk, or a walk that is neither. -/
def codeSplit (hr : 4 ≤ r) (P : Path r (4 * (K + 2)) 1) :
    (Fin (K + 2) → Bool) ⊕ ((Fin (K + 2) → Bool) ⊕
      {P : Path r (4 * (K + 2)) 1 //
        codeWalk hr (decode P) ≠ P ∧ shadowWalk hr (decode P) ≠ P}) :=
  if h : codeWalk hr (decode P) = P then Sum.inl (decode P)
  else if h' : shadowWalk hr (decode P) = P then Sum.inr (Sum.inl (decode P))
  else Sum.inr (Sum.inr ⟨P, h, h'⟩)

/-- The code walk of a bit string splits as the bit string, in the first place. -/
theorem codeSplit_codeWalk (hr : 4 ≤ r) (b : Fin (K + 2) → Bool) :
    codeSplit hr (codeWalk hr b) = Sum.inl b := by
  have h : codeWalk hr (decode (codeWalk hr b)) = codeWalk hr b := by rw [decode_codeWalk]
  unfold codeSplit
  rw [dif_pos h, decode_codeWalk]

/-- The shadow walk of a bit string splits as the bit string, in the second place. -/
theorem codeSplit_shadowWalk (hr : 4 ≤ r) (b : Fin (K + 2) → Bool) :
    codeSplit hr (shadowWalk hr b) = Sum.inr (Sum.inl b) := by
  have h : shadowWalk hr (decode (shadowWalk hr b)) = shadowWalk hr b := by
    rw [decode_shadowWalk]
  unfold codeSplit
  rw [dif_neg (codeWalk_decode_shadowWalk_ne hr b), dif_pos h, decode_shadowWalk]

/-- A walk that is neither a code walk nor a shadow walk splits as itself. -/
theorem codeSplit_of_ne_of_ne (hr : 4 ≤ r) {P : Path r (4 * (K + 2)) 1}
    (h : codeWalk hr (decode P) ≠ P) (h' : shadowWalk hr (decode P) ≠ P) :
    codeSplit hr P = Sum.inr (Sum.inr ⟨P, h, h'⟩) := by
  unfold codeSplit
  rw [dif_neg h, dif_neg h']

/-- The walks of a block of `K + 2` qubits are the code walks of the bit strings, the shadow
walks of the bit strings, and the walks that are neither. -/
def codeEquiv (hr : 4 ≤ r) (K : ℕ) :
    Path r (4 * (K + 2)) 1 ≃
      (Fin (K + 2) → Bool) ⊕ ((Fin (K + 2) → Bool) ⊕
        {P : Path r (4 * (K + 2)) 1 //
          codeWalk hr (decode P) ≠ P ∧ shadowWalk hr (decode P) ≠ P}) where
  toFun := codeSplit hr
  invFun := Sum.elim (codeWalk hr) (Sum.elim (shadowWalk hr) Subtype.val)
  left_inv P := by
    by_cases h : codeWalk hr (decode P) = P
    · have e : codeSplit hr P = Sum.inl (decode P) := dif_pos h
      rw [e]
      exact h
    · by_cases h' : shadowWalk hr (decode P) = P
      · have e : codeSplit hr P = Sum.inr (Sum.inl (decode P)) := by
          unfold codeSplit
          rw [dif_neg h, dif_pos h']
        rw [e]
        exact h'
      · rw [codeSplit_of_ne_of_ne hr h h']
        rfl
  right_inv x := by
    rcases x with b | b | ⟨P, h, h'⟩
    · exact codeSplit_codeWalk hr b
    · exact codeSplit_shadowWalk hr b
    · exact codeSplit_of_ne_of_ne hr h h'

/-- The code walk of a bit string corresponds to the bit string, in the first place. -/
@[simp]
theorem codeEquiv_codeWalk (hr : 4 ≤ r) (b : Fin (K + 2) → Bool) :
    codeEquiv hr K (codeWalk hr b) = Sum.inl b :=
  codeSplit_codeWalk hr b

/-- The shadow walk of a bit string corresponds to the bit string, in the second place. -/
@[simp]
theorem codeEquiv_shadowWalk (hr : 4 ≤ r) (b : Fin (K + 2) → Bool) :
    codeEquiv hr K (shadowWalk hr b) = Sum.inr (Sum.inl b) :=
  codeSplit_shadowWalk hr b

/-- A walk that is neither a code walk nor a shadow walk corresponds to itself. -/
theorem codeEquiv_of_ne_of_ne (hr : 4 ≤ r) {P : Path r (4 * (K + 2)) 1}
    (h : codeWalk hr (decode P) ≠ P) (h' : shadowWalk hr (decode P) ≠ P) :
    codeEquiv hr K P = Sum.inr (Sum.inr ⟨P, h, h'⟩) :=
  codeSplit_of_ne_of_ne hr h h'

/-- A walk that is not a code walk corresponds to something in the second summand. -/
theorem exists_codeEquiv_eq_inr (hr : 4 ≤ r) {P : Path r (4 * (K + 2)) 1}
    (h : codeWalk hr (decode P) ≠ P) : ∃ x, codeEquiv hr K P = Sum.inr x := by
  by_cases h' : shadowWalk hr (decode P) = P
  · refine ⟨Sum.inl (decode P), ?_⟩
    rw [← codeEquiv_shadowWalk hr (decode P), h']
  · exact ⟨_, codeEquiv_of_ne_of_ne hr h h'⟩

/-- The entrywise complex conjugate of a unitary matrix is unitary. -/
theorem map_star_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] {a : Matrix n n ℂ}
    (ha : a ∈ Matrix.unitaryGroup n ℂ) : a.map star ∈ Matrix.unitaryGroup n ℂ := by
  have h1 : a * aᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp ha
  have h2 : (a.map star)ᴴ = aᴴ.map star := by
    ext x y
    simp [Matrix.conjTranspose_apply, Matrix.map_apply]
  have h3 : a.map star * aᴴ.map star = (a * aᴴ).map star := by
    ext x y
    simp [Matrix.mul_apply, Matrix.map_apply]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, h2, h3, h1]
  ext x y
  by_cases h : x = y <;> simp [Matrix.map_apply, Matrix.one_apply, h]

/-- The determinant of the entrywise complex conjugate of a matrix is the conjugate of its
determinant. -/
theorem det_map_star {n : Type*} [Fintype n] [DecidableEq n] (a : Matrix n n ℂ) :
    (a.map star).det = star a.det :=
  (RingHom.map_det (starRingEnd ℂ) a).symm

/-- The matrix on the walks of a block of `K + 2` qubits that acts on the code walks as the
matrix `a` on bit strings, on the shadow walks as the entrywise complex conjugate of `a`, and
as the identity on the other walks. -/
noncomputable def codeUnitary (hr : 4 ≤ r)
    (a : Matrix (Fin (K + 2) → Bool) (Fin (K + 2) → Bool) ℂ) :
    Matrix (Path r (4 * (K + 2)) 1) (Path r (4 * (K + 2)) 1) ℂ :=
  (Matrix.fromBlocks a 0 0 (Matrix.fromBlocks (a.map star) 0 0 1)).submatrix
    (codeEquiv hr K) (codeEquiv hr K)

/-- The entries of `codeUnitary` at two code walks are the entries of the matrix on bit
strings. -/
theorem codeUnitary_codeWalk_codeWalk (hr : 4 ≤ r)
    (a : Matrix (Fin (K + 2) → Bool) (Fin (K + 2) → Bool) ℂ) (β β' : Fin (K + 2) → Bool) :
    codeUnitary hr a (codeWalk hr β) (codeWalk hr β') = a β β' := by
  unfold codeUnitary
  rw [Matrix.submatrix_apply, codeEquiv_codeWalk, codeEquiv_codeWalk, Matrix.fromBlocks_apply₁₁]

/-- The entries of `codeUnitary` at a walk that is not a code walk and a code walk vanish. -/
theorem codeUnitary_apply_codeWalk_of_ne (hr : 4 ≤ r)
    (a : Matrix (Fin (K + 2) → Bool) (Fin (K + 2) → Bool) ℂ) {q : Path r (4 * (K + 2)) 1}
    (hq : codeWalk hr (decode q) ≠ q) (β' : Fin (K + 2) → Bool) :
    codeUnitary hr a q (codeWalk hr β') = 0 := by
  obtain ⟨x, hx⟩ := exists_codeEquiv_eq_inr hr hq
  unfold codeUnitary
  rw [Matrix.submatrix_apply, codeEquiv_codeWalk, hx, Matrix.fromBlocks_apply₂₁,
    Matrix.zero_apply]

/-- Every entry of `codeUnitary hr a` is `0`, `1`, an entry of `a` or the complex conjugate of
an entry of `a`: a property of complex numbers that holds for these holds for every entry. -/
theorem codeUnitary_apply_induction (hr : 4 ≤ r)
    (a : Matrix (Fin (K + 2) → Bool) (Fin (K + 2) → Bool) ℂ) {C : ℂ → Prop} (h0 : C 0)
    (h1 : C 1) (ha : ∀ x y, C (a x y)) (hstar : ∀ x y, C (star (a x y)))
    (q q' : Path r (4 * (K + 2)) 1) : C (codeUnitary hr a q q') := by
  unfold codeUnitary
  rw [Matrix.submatrix_apply]
  rcases codeEquiv hr K q with x | x | x <;> rcases codeEquiv hr K q' with y | y | y
  · rw [Matrix.fromBlocks_apply₁₁]
    exact ha x y
  · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact h0
  · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact h0
  · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact h0
  · rw [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁, Matrix.map_apply]
    exact hstar x y
  · rw [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact h0
  · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact h0
  · rw [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact h0
  · rw [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    split_ifs
    · exact h1
    · exact h0

/-- For a unitary matrix `a` on bit strings, the matrix `codeUnitary` is special unitary. -/
theorem codeUnitary_mem_specialUnitaryGroup (hr : 4 ≤ r)
    {a : Matrix (Fin (K + 2) → Bool) (Fin (K + 2) → Bool) ℂ}
    (ha : a ∈ Matrix.unitaryGroup (Fin (K + 2) → Bool) ℂ) :
    codeUnitary hr a ∈ Matrix.specialUnitaryGroup (Path r (4 * (K + 2)) 1) ℂ := by
  have hdet : a.det * star a.det = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff.mp ha
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      Matrix.det_one] at h2
    exact h2
  have h1 : a * aᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp ha
  have h2 : a.map star * (a.map star)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (map_star_mem_unitaryGroup ha)
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    unfold codeUnitary
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
    rw [h1, h2, Matrix.fromBlocks_one, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  · unfold codeUnitary
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, det_map_star]
    exact hdet

/-- The block matrix of `codeUnitary hr a` on the strands of the qubits `p, …, p + K + 1` of a
register sends the code vector of a vector `v` to the code vector of the image of `v` under the
matrix `a` placed on these qubits. -/
theorem blockMatrix_codeUnitary_mulVec_codeVec (hr : 4 ≤ r) (hK : p + (K + 2) ≤ Q)
    (hsm : 4 * p + 4 * (K + 2) ≤ 4 * Q)
    (a : Matrix (Fin (K + 2) → Bool) (Fin (K + 2) → Bool) ℂ) (v : (Fin Q → Bool) → ℂ) :
    (blockMatrix hsm (codeUnitary hr a) : Matrix (Path r (4 * Q) 1) (Path r (4 * Q) 1) ℂ) *ᵥ
        codeVec hr v =
      codeVec hr (Quantum.placeGate a Q p hK *ᵥ v) :=
  blockMatrix_mulVec_codeVec hr hK hsm (codeUnitary hr a) a
    (codeUnitary_codeWalk_codeWalk hr a)
    (fun _ β' hq => codeUnitary_apply_codeWalk_of_ne hr a hq β') v

/-! ### Gates -/

variable {j : ℕ}

/-- The special unitary matrix on the walks of a block of `j + 2` qubits attached to a matrix `g`
on `j` qubits. On the code walks it acts as `g` on the first `j` qubits of the block and as the
identity on the last two; on the shadow walks it acts as the entrywise complex conjugate of that
matrix; on the other walks it is the identity. -/
noncomputable def Uhat (hr : 4 ≤ r) (g : Matrix (Fin j → Bool) (Fin j → Bool) ℂ) :
    Matrix (Path r (4 * (j + 2)) 1) (Path r (4 * (j + 2)) 1) ℂ :=
  codeUnitary hr (Quantum.placeGate g (j + 2) 0 (by omega))

/-- Every entry of `Uhat hr g` is `0`, `1`, an entry of `g` or the complex conjugate of an entry
of `g`: a property of complex numbers that holds for these holds for every entry of
`Uhat hr g`. -/
theorem Uhat_apply_induction (hr : 4 ≤ r) (g : Matrix (Fin j → Bool) (Fin j → Bool) ℂ)
    {C : ℂ → Prop} (h0 : C 0) (h1 : C 1) (hg : ∀ x y, C (g x y))
    (hstar : ∀ x y, C (star (g x y))) (q q' : Path r (4 * (j + 2)) 1) : C (Uhat hr g q q') := by
  refine codeUnitary_apply_induction hr _ h0 h1 (fun x y => ?_) (fun x y => ?_) q q'
  · rw [Quantum.Register.placeGate_eq_place, Quantum.Register.place_apply]
    split_ifs
    · exact hg _ _
    · exact h0
  · rw [Quantum.Register.placeGate_eq_place, Quantum.Register.place_apply]
    split_ifs
    · exact hstar _ _
    · rw [star_zero]
      exact h0

/-- A unitary matrix placed on some qubits of a register is unitary. -/
theorem placeGate_mem_unitaryGroup {k n p : ℕ} {g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin k → Bool) ℂ) (h : p + k ≤ n) :
    Quantum.placeGate g n p h ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Quantum.Register.placeGate_eq_place, Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose, Quantum.Register.place_conjTranspose,
    ← Quantum.Register.place_mul, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.1 hg, Quantum.Register.place_one]

/-- For a unitary gate `g` the matrix `Uhat hr g` is special unitary. -/
theorem Uhat_mem_specialUnitaryGroup (hr : 4 ≤ r) {g : Matrix (Fin j → Bool) (Fin j → Bool) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin j → Bool) ℂ) :
    Uhat hr g ∈ Matrix.specialUnitaryGroup (Path r (4 * (j + 2)) 1) ℂ :=
  codeUnitary_mem_specialUnitaryGroup hr (placeGate_mem_unitaryGroup hg _)

/-- The block matrix of `Uhat hr g` on the strands of the qubits `p, …, p + j + 1` of a register
of `Q` qubits sends the code vector of a vector `v` to the code vector of the image of `v` under
the gate `g` placed on the qubits `p, …, p + j - 1`. -/
theorem blockMatrix_Uhat_mulVec_codeVec (hr : 4 ≤ r) (hp : p + (j + 2) ≤ Q)
    (hsm : 4 * p + 4 * (j + 2) ≤ 4 * Q) (g : Matrix (Fin j → Bool) (Fin j → Bool) ℂ)
    (v : (Fin Q → Bool) → ℂ) :
    (blockMatrix hsm (Uhat hr g) : Matrix (Path r (4 * Q) 1) (Path r (4 * Q) 1) ℂ) *ᵥ
        codeVec hr v =
      codeVec hr (Quantum.placeGate g Q p (by omega) *ᵥ v) := by
  have h := blockMatrix_codeUnitary_mulVec_codeVec hr hp hsm
    (Quantum.placeGate g (j + 2) 0 (by omega)) v
  have e : Quantum.placeGate (Quantum.placeGate g (j + 2) 0 (by omega)) Q p hp =
      Quantum.placeGate g Q p (by omega) :=
    Quantum.Register.place_place g (by omega) hp
  rw [e] at h
  exact h

/-- The one-step estimate for the encoded circuit. Let `w` be a braid word on the `4 (j + 2)`
strands of a block of `j + 2` qubits, moved to the strands of the qubits `p, …, p + j + 1` of a
register of `Q` qubits. On the code vector of a vector `v`, the matrix of the moved word differs
from the gate `g` placed on the qubits `p, …, p + j - 1` by at most the Frobenius distance
between the matrix of `w` and `Uhat hr g`, times the norm of `v`; all norms are squared and
written as sums of squared absolute values. -/
theorem sum_normSq_wordMatrix_shiftWord_mulVec_codeVec_sub_le (hr : 4 ≤ r) (hp : p + (j + 2) ≤ Q)
    (hsm : 4 * p + 4 * (j + 2) ≤ 4 * Q) (g : Matrix (Fin j → Bool) (Fin j → Bool) ℂ)
    (w : List (Fin (4 * (j + 2) - 1) × Bool)) (v : (Fin Q → Bool) → ℂ) :
    ∑ P, Complex.normSq
        ((wordMatrix r (4 * Q) 1 (shiftWord hsm w) *ᵥ codeVec hr v -
          codeVec hr (Quantum.placeGate g Q p (by omega) *ᵥ v)) P) ≤
      (∑ q, ∑ q', Complex.normSq ((wordMatrix r (4 * (j + 2)) 1 w - Uhat hr g) q q')) *
        ∑ b, Complex.normSq (v b) := by
  have hψ : ∀ P, codeVec hr v P ≠ 0 → IsPath r (4 * (j + 2)) 1 (P.mid hsm) := by
    intro P hP
    by_cases hc : codeWalk hr (decode P) = P
    · rw [← hc]
      exact isPath_mid_codeWalk hr hp hsm _
    · exact absurd (codeVec_of_ne hr v hc) hP
  rw [wordMatrix_shiftWord_mulVec hsm w (codeVec hr v) hψ,
    ← blockMatrix_Uhat_mulVec_codeVec hr hp hsm g v, ← Matrix.sub_mulVec, ← blockMatrix_sub,
    ← sum_normSq_codeVec hr v]
  exact sum_normSq_blockMatrix_mulVec_le hsm _ _

end JonesApproximation
