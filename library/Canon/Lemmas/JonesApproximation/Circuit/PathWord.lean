import Canon.Lemmas.Complexity.CircuitAcceptance.Soundness
import Canon.Lemmas.JonesApproximation.Circuit.PathGate
import Canon.Lemmas.JonesApproximation.PlatFormula.Main

/-!
# Braid words on walks written one vertex per block of wires

A walk of the path model of `n` steps is written on a register of `N + 1` blocks of `r` wires,
`n ≤ N`, by the code `JonesApproximation.vertexBits` of its vertices followed by further
vertices that no gate touches. The gate `JonesApproximation.pathGate r b` of a crossing, applied
to the wires of the vertices `a`, `a + 1`, `a + 2`, then acts on these codes by the braid matrix
of the generator `a` of the path model, or by its conjugate transpose.

## Main definitions

* `JonesApproximation.tripleWires r N a h`: the wires of the vertices `a`, `a + 1`, `a + 2`.
* `JonesApproximation.padSeq n c q`: the sequence `q` of `n + 1` vertices followed by the
  vertices number `n + 1, …, N` of `c`.
* `JonesApproximation.walkCode N c P`: the code of the walk `P` followed by these vertices.
* `JonesApproximation.zigzagSeq r m hr`: the sequence `1, 2, 1, 2, …` of `m` vertices.

## Main statements

* `JonesApproximation.opAt_pathGate_vertexBits`: between the codes of two sequences of vertices,
  the gate of a crossing at the vertices `a`, `a + 1`, `a + 2` has the entries of the matrix
  `A E + A⁻¹`, respectively `A⁻¹ E + A`, of the Temperley–Lieb generator `E` on sequences.
* `JonesApproximation.opAt_pathGate_mul_codeMatrix_walkCode`: on the codes of walks it is the
  braid matrix of the path model, respectively its conjugate transpose.
* `JonesApproximation.prod_opAt_pathGate_mul_codeMatrix_walkCode`: the gates of the letters of a
  braid word act on the codes of walks by the product of these matrices.
* `JonesApproximation.prod_reverse_opAt_pathGate_zigzag`: the entry at the code of the zigzag
  sequence of the gates of a braid word on `2n` strands, the first letter applied first, is the
  complex conjugate of the entry of the matrix of the word in the path model at the zigzag walk.
-/

namespace JonesApproximation

open Matrix JonesRep Complexity.CircuitAcceptance

/-! ### The wires of three consecutive vertices -/

/-- The wires of the three vertices number `a`, `a + 1`, `a + 2` of a sequence of `N + 1`
vertices, in their order. -/
def tripleWires (r N a : ℕ) (h : a + 2 ≤ N) : Fin (3 * r) → Fin ((N + 1) * r) :=
  fun i => ⟨a * r + i, by
    calc a * r + i < a * r + 3 * r := Nat.add_lt_add_left i.2 _
      _ = (a + 3) * r := by ring
      _ ≤ (N + 1) * r := Nat.mul_le_mul_right r (by omega)⟩

variable {r N : ℕ}

/-- The bit of the code of `f` at a wire of the block `j`. -/
theorem vertexBits_eq_decide {m : ℕ} (f : Fin m → Fin r) (e : Fin (m * r)) (j : Fin m)
    (hj : (e : ℕ) / r = j) : vertexBits r m f e = decide ((e : ℕ) % r = (f j : ℕ)) := by
  have h3 : (⟨(e : ℕ) / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq e.2 (Nat.mul_comm m r))⟩ :
      Fin m) = j := Fin.ext hj
  unfold vertexBits
  rw [h3]

/-- Two sequences of vertices with codes that agree on the wire of the vertex of one of them in
the block `j` agree at `j`. -/
theorem apply_eq_of_vertexBits_eq {m : ℕ} {f f' : Fin m → Fin r} (j : Fin m)
    (h : vertexBits r m f' ⟨j * r + f j, vertexWire_lt j.2 (f j).2⟩ =
      vertexBits r m f ⟨j * r + f j, vertexWire_lt j.2 (f j).2⟩) : f' j = f j := by
  rw [vertexBits_mk r m f j (f j).2, vertexBits_mk r m f' j (f j).2] at h
  have h' : (f j : ℕ) = f' j := by simpa using h
  exact Fin.ext h'.symm

/-- The three vertices number `a`, `a + 1`, `a + 2` of a sequence of vertices. -/
def tripleAt (a : ℕ) (h : a + 2 ≤ N) (f : Fin (N + 1) → Fin r) : Fin 3 → Fin r :=
  fun j => f ⟨a + j, by omega⟩

/-- A wire of the register is one of the wires of the vertices `a`, `a + 1`, `a + 2` exactly
when its block is one of theirs. -/
theorem exists_tripleWires_eq_iff (a : ℕ) (h : a + 2 ≤ N) (e : Fin ((N + 1) * r)) :
    (∃ m, tripleWires r N a h m = e) ↔ a ≤ (e : ℕ) / r ∧ (e : ℕ) / r ≤ a + 2 := by
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact absurd e.2 (by simp)
    · exact hr
  constructor
  · rintro ⟨m, rfl⟩
    have hm : (m : ℕ) / r < 3 := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq m.2 (Nat.mul_comm _ _))
    change a ≤ (a * r + m) / r ∧ (a * r + m) / r ≤ a + 2
    rw [Nat.mul_comm, Nat.mul_add_div hr]
    generalize (m : ℕ) / r = q at hm ⊢
    omega
  · rintro ⟨h1, h2⟩
    have h3 : a * r ≤ e := by
      calc a * r ≤ (e : ℕ) / r * r := Nat.mul_le_mul_right r h1
        _ ≤ e := Nat.div_mul_le_self _ _
    have h4 : (e : ℕ) < (a + 3) * r := by
      calc (e : ℕ) < r * ((e : ℕ) / r + 1) := Nat.lt_mul_div_succ _ hr
        _ = ((e : ℕ) / r + 1) * r := Nat.mul_comm _ _
        _ ≤ (a + 3) * r := Nat.mul_le_mul_right r (by omega)
    refine ⟨⟨e - a * r, ?_⟩, Fin.ext ?_⟩
    · have : (a + 3) * r = a * r + 3 * r := by ring
      omega
    · change a * r + (e - a * r) = e
      omega

/-- Two codes agree off the wires of the vertices `a`, `a + 1`, `a + 2` exactly when the
sequences agree off these three vertices. -/
theorem forall_vertexBits_eq_iff (a : ℕ) (h : a + 2 ≤ N) (f f' : Fin (N + 1) → Fin r) :
    (∀ e, (∀ m, tripleWires r N a h m ≠ e) →
        vertexBits r (N + 1) f' e = vertexBits r (N + 1) f e) ↔
      ∀ j : Fin (N + 1), ((j : ℕ) < a ∨ a + 2 < j) → f' j = f j := by
  constructor
  · intro hag j hj
    refine apply_eq_of_vertexBits_eq j (hag _ fun m hm => ?_)
    have h1 := (exists_tripleWires_eq_iff a h _).1 ⟨m, hm⟩
    have h2 : (j * r + (f j : ℕ)) / r = j := by
      rw [Nat.mul_comm, Nat.mul_add_div (by have := (f j).isLt; omega),
        Nat.div_eq_of_lt (f j).isLt, Nat.add_zero]
    change a ≤ (j * r + (f j : ℕ)) / r ∧ (j * r + (f j : ℕ)) / r ≤ a + 2 at h1
    rw [h2] at h1
    omega
  · intro hag e he
    have hne : ¬(a ≤ (e : ℕ) / r ∧ (e : ℕ) / r ≤ a + 2) := fun hh =>
      (not_exists.2 he) ((exists_tripleWires_eq_iff a h e).2 hh)
    exact congrArg (fun v : Fin r => decide ((e : ℕ) % r = (v : ℕ)))
      (hag ⟨(e : ℕ) / r, _⟩ (by change (e : ℕ) / r < a ∨ a + 2 < (e : ℕ) / r; omega))

/-- On the wires of the vertices `a`, `a + 1`, `a + 2`, the code of a sequence is the code of
these three vertices. -/
theorem vertexBits_comp_tripleWires (a : ℕ) (h : a + 2 ≤ N) (f : Fin (N + 1) → Fin r) :
    (fun m => vertexBits r (N + 1) f (tripleWires r N a h m)) =
      vertexBits r 3 (tripleAt a h f) := by
  funext m
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact absurd m.2 (by simp)
    · exact hr
  have h2 : ((tripleWires r N a h m : Fin ((N + 1) * r)) : ℕ) / r = a + m / r := by
    change (a * r + (m : ℕ)) / r = _
    rw [Nat.mul_comm, Nat.mul_add_div hr]
  have hq : (m : ℕ) / r < 3 := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq m.2 (Nat.mul_comm _ _))
  rw [vertexBits_eq_decide f _ ⟨a + (m : ℕ) / r, by omega⟩ h2]
  change decide ((a * r + (m : ℕ)) % r = _) = _
  rw [Nat.mul_add_mod_self_right]
  rfl

/-- The vertex number `j` of a sequence, read off its three vertices `a`, `a + 1`, `a + 2`. -/
theorem tripleAt_sub (a : ℕ) (h : a + 2 ≤ N) (f : Fin (N + 1) → Fin r) (j : Fin (N + 1))
    (hj : a ≤ (j : ℕ)) (hj3 : (j : ℕ) - a < 3) : tripleAt a h f ⟨j - a, hj3⟩ = f j := by
  unfold tripleAt
  congr 1
  exact Fin.ext (by simp only; omega)

/-- Two sequences that agree off the vertices `a`, `a + 1`, `a + 2` are equal exactly when
they agree at these three vertices. -/
theorem tripleAt_eq_iff (a : ℕ) (h : a + 2 ≤ N) {f f' : Fin (N + 1) → Fin r}
    (hag : ∀ j : Fin (N + 1), ((j : ℕ) < a ∨ a + 2 < j) → f' j = f j) :
    tripleAt a h f' = tripleAt a h f ↔ f' = f := by
  constructor
  · intro hh
    funext j
    by_cases hout : (j : ℕ) < a ∨ a + 2 < j
    · exact hag j hout
    · have hj3 : (j : ℕ) - a < 3 := by omega
      have h1 := congrFun hh ⟨j - a, hj3⟩
      rwa [tripleAt_sub a h f' j (by omega), tripleAt_sub a h f j (by omega)] at h1
  · rintro rfl
    rfl

/-- For two sequences that agree off the vertices `a`, `a + 1`, `a + 2`, the entry of the
Temperley–Lieb generator at `a` is its entry on the three vertices. -/
theorem bigTL_tripleAt (a : ℕ) (h : a + 2 ≤ N) {f f' : Fin (N + 1) → Fin r}
    (hag : ∀ j : Fin (N + 1), ((j : ℕ) < a ∨ a + 2 < j) → f' j = f j) :
    bigTL r 2 0 (le_refl 2) (tripleAt a h f') (tripleAt a h f) = bigTL r N a h f' f := by
  rw [bigTL_apply, bigTL_apply]
  have hc : (∀ j : Fin 3, (j : ℕ) ≠ 0 + 1 → tripleAt a h f' j = tripleAt a h f j) ↔
      ∀ j : Fin (N + 1), (j : ℕ) ≠ a + 1 → f' j = f j := by
    constructor
    · intro hh j hj
      by_cases hout : (j : ℕ) < a ∨ a + 2 < j
      · exact hag j hout
      · have hj3 : (j : ℕ) - a < 3 := by omega
        have h1 := hh ⟨j - a, hj3⟩ (by simp only; omega)
        rwa [tripleAt_sub a h f' j (by omega), tripleAt_sub a h f j (by omega)] at h1
    · intro hh j hj
      exact hh _ (by simp only; omega)
  by_cases hc' : ∀ j : Fin (N + 1), (j : ℕ) ≠ a + 1 → f' j = f j
  · rw [if_pos hc', if_pos (hc.2 hc')]
    rfl
  · rw [if_neg hc', if_neg (mt hc.1 hc')]

/-! ### The gate of a crossing on the codes of all sequences -/

/-- The entries between the codes of two sequences of vertices of the gate of a crossing applied
to the wires of the vertices `a`, `a + 1`, `a + 2`: the entries of `A E + A⁻¹`, respectively of
`A⁻¹ E + A`, for the Temperley–Lieb generator `E` at `a` on sequences of vertices. -/
theorem opAt_pathGate_vertexBits (b : Bool) {a : ℕ} (h : a + 2 ≤ N)
    (f' f : Fin (N + 1) → Fin r) :
    opAt (pathGate r b) (tripleWires r N a h) (vertexBits r (N + 1) f')
        (vertexBits r (N + 1) f) =
      (if b then (kauffmanA r)⁻¹ else kauffmanA r) * ((bigTL r N a h f' f : ℝ) : ℂ) +
        if f' = f then (if b then kauffmanA r else (kauffmanA r)⁻¹) else 0 := by
  rw [opAt_apply, vertexBits_comp_tripleWires, vertexBits_comp_tripleWires,
    pathGate_apply_vertexBits]
  by_cases hag : ∀ j : Fin (N + 1), ((j : ℕ) < a ∨ a + 2 < j) → f' j = f j
  · rw [if_pos ((forall_vertexBits_eq_iff a h f f').2 hag), bigTL_tripleAt a h hag]
    congr 1
    by_cases hff : f' = f
    · rw [if_pos hff, if_pos ((tripleAt_eq_iff a h hag).2 hff)]
    · rw [if_neg hff, if_neg (mt (tripleAt_eq_iff a h hag).1 hff)]
  · rw [if_neg (mt (forall_vertexBits_eq_iff a h f f').1 hag)]
    have hne : f' ≠ f := fun hh => hag fun j _ => by rw [hh]
    have hb : bigTL r N a h f' f = 0 := by
      rw [bigTL_apply, if_neg]
      intro hh
      exact hag fun j hj => hh j (by omega)
    rw [hb, if_neg hne, Complex.ofReal_zero, mul_zero, add_zero]

/-- The gate of a crossing applied to the wires of three consecutive vertices has no entry from
the code of a sequence of vertices to a bit string that is not such a code. -/
theorem opAt_pathGate_apply_of_left (b : Bool) {a : ℕ} (h : a + 2 ≤ N)
    {s : Fin ((N + 1) * r) → Bool} (hs : ∀ f', s ≠ vertexBits r (N + 1) f')
    (f : Fin (N + 1) → Fin r) :
    opAt (pathGate r b) (tripleWires r N a h) s (vertexBits r (N + 1) f) = 0 := by
  rw [opAt_apply, vertexBits_comp_tripleWires]
  split_ifs with hag
  · refine pathGate_apply_of_left r b (fun t' ht' => ?_) _
    refine hs (fun j => if hj : a ≤ (j : ℕ) ∧ (j : ℕ) ≤ a + 2 then t' ⟨j - a, by omega⟩
      else f j) ?_
    funext e
    by_cases he : a ≤ (e : ℕ) / r ∧ (e : ℕ) / r ≤ a + 2
    · obtain ⟨m, rfl⟩ := (exists_tripleWires_eq_iff a h e).2 he
      have h1 := congrFun ht' m
      have h2 := congrFun (vertexBits_comp_tripleWires a h
        (fun j => if hj : a ≤ (j : ℕ) ∧ (j : ℕ) ≤ a + 2 then t' ⟨j - a, by omega⟩
          else f j)) m
      rw [h1, h2]
      congr 1
      funext i
      unfold tripleAt
      have hi : a ≤ a + (i : ℕ) ∧ a + (i : ℕ) ≤ a + 2 := by omega
      change t' i = dite (a ≤ a + (i : ℕ) ∧ a + (i : ℕ) ≤ a + 2) _ _
      rw [dif_pos hi]
      congr 1
      exact Fin.ext (by simp only; omega)
    · have hne : ∀ m, tripleWires r N a h m ≠ e := fun m hm =>
        he ((exists_tripleWires_eq_iff a h e).1 ⟨m, hm⟩)
      rw [hag e hne]
      refine congrArg (fun v : Fin r => decide ((e : ℕ) % r = (v : ℕ))) ?_
      change f ⟨(e : ℕ) / r, _⟩ = dite (a ≤ (e : ℕ) / r ∧ (e : ℕ) / r ≤ a + 2) _ _
      rw [dif_neg he]
  · rfl

/-! ### Walks in a longer register -/

/-- The sequence `q` of `n + 1` vertices followed by the vertices number `n + 1, …, N` of the
sequence `c`. -/
def padSeq (n : ℕ) (c : Fin (N + 1) → Fin r) (q : Fin (n + 1) → Fin r) :
    Fin (N + 1) → Fin r :=
  fun j => if h : (j : ℕ) < n + 1 then q ⟨j, h⟩ else c j

/-- The first `n + 1` vertices of an extended sequence. -/
theorem padSeq_of_lt {n : ℕ} (c : Fin (N + 1) → Fin r) (q : Fin (n + 1) → Fin r) {j : ℕ}
    (hj : j < n + 1) (hN : j < N + 1) : padSeq n c q ⟨j, hN⟩ = q ⟨j, hj⟩ :=
  dif_pos hj

/-- The vertices of an extended sequence after the first `n + 1`. -/
theorem padSeq_of_le {n : ℕ} (c : Fin (N + 1) → Fin r) (q : Fin (n + 1) → Fin r)
    (j : Fin (N + 1)) (hj : n + 1 ≤ (j : ℕ)) : padSeq n c q j = c j :=
  dif_neg (by omega)

/-- A sequence of `n + 1 ≤ N + 1` vertices is determined by its extension. -/
theorem padSeq_injective {n : ℕ} (hn : n ≤ N) (c : Fin (N + 1) → Fin r) :
    Function.Injective (padSeq n c) := by
  intro q q' h
  funext j
  have h1 := congrFun h ⟨j, by omega⟩
  rwa [padSeq_of_lt c q j.2, padSeq_of_lt c q' j.2] at h1

/-- Between two extended sequences, the Temperley–Lieb generator at `a ≤ n - 2` has the entry of
the generator on sequences of `n + 1` vertices. -/
theorem bigTL_padSeq {n : ℕ} (hn : n ≤ N) {a : ℕ} (h : a + 2 ≤ n) (c : Fin (N + 1) → Fin r)
    (q' q : Fin (n + 1) → Fin r) :
    bigTL r N a (h.trans hn) (padSeq n c q') (padSeq n c q) = bigTL r n a h q' q := by
  rw [bigTL_apply, bigTL_apply]
  have hc : (∀ j : Fin (N + 1), (j : ℕ) ≠ a + 1 → padSeq n c q' j = padSeq n c q j) ↔
      ∀ j : Fin (n + 1), (j : ℕ) ≠ a + 1 → q' j = q j := by
    constructor
    · intro hh j hj
      have h1 := hh ⟨j, by omega⟩ hj
      rwa [padSeq_of_lt c q' j.2, padSeq_of_lt c q j.2] at h1
    · intro hh j hj
      by_cases hjn : (j : ℕ) < n + 1
      · exact (padSeq_of_lt c q' hjn j.2).trans
          ((hh ⟨j, hjn⟩ hj).trans (padSeq_of_lt c q hjn j.2).symm)
      · rw [padSeq_of_le c q' j (by omega), padSeq_of_le c q j (by omega)]
  by_cases hc' : ∀ j : Fin (n + 1), (j : ℕ) ≠ a + 1 → q' j = q j
  · rw [if_pos (hc.2 hc'), if_pos hc', padSeq_of_lt c q (by omega : a < n + 1),
      padSeq_of_lt c q' (by omega : a + 1 < n + 1),
      padSeq_of_lt c q (by omega : a + 1 < n + 1),
      padSeq_of_lt c q (by omega : a + 2 < n + 1)]
  · rw [if_neg (mt hc.1 hc'), if_neg hc']

/-- A sequence of vertices with a nonzero entry of the Temperley–Lieb generator at `a ≤ n - 2`
to an extended sequence is an extended sequence. -/
theorem exists_eq_padSeq_of_bigTL_ne_zero {n : ℕ} (hn : n ≤ N) {a : ℕ} (h : a + 2 ≤ n)
    (c : Fin (N + 1) → Fin r) (f' : Fin (N + 1) → Fin r) (q : Fin (n + 1) → Fin r)
    (hne : bigTL r N a (h.trans hn) f' (padSeq n c q) ≠ 0) : ∃ q', f' = padSeq n c q' := by
  rw [bigTL_apply] at hne
  have hag : ∀ j : Fin (N + 1), (j : ℕ) ≠ a + 1 → f' j = padSeq n c q j := by
    by_contra hh
    exact hne (if_neg hh)
  refine ⟨fun j => f' ⟨j, by omega⟩, ?_⟩
  funext j
  by_cases hjn : (j : ℕ) < n + 1
  · exact (padSeq_of_lt c (fun j : Fin (n + 1) => f' ⟨j, by omega⟩) hjn j.2).symm
  · rw [padSeq_of_le c _ j (by omega), hag j (by omega), padSeq_of_le c q j (by omega)]

/-- A sequence of vertices with a nonzero entry of a Temperley–Lieb generator to a walk is a
walk. -/
theorem isPath_of_bigTL_ne_zero {n ℓ a : ℕ} (h : a + 2 ≤ n) (P : Path r n ℓ)
    (q' : Fin (n + 1) → Fin r) (hne : bigTL r n a h q' P.1 ≠ 0) : IsPath r n ℓ q' := by
  by_contra hq
  apply hne
  rw [bigTL_symm]
  exact bigTL_isBlock a h ℓ P.1 q' P.2 hq

/-- The code on `N + 1` blocks of `r` wires of a walk of `n` steps: the code of its vertices
followed by the vertices number `n + 1, …, N` of the sequence `c`. -/
def walkCode (N : ℕ) {n ℓ : ℕ} (c : Fin (N + 1) → Fin r) (P : Path r n ℓ) :
    Fin ((N + 1) * r) → Bool :=
  vertexBits r (N + 1) (padSeq n c P.1)

/-- A walk of `n ≤ N` steps is determined by its code. -/
theorem walkCode_injective {n ℓ : ℕ} (hn : n ≤ N) (c : Fin (N + 1) → Fin r) :
    Function.Injective (walkCode N c : Path r n ℓ → Fin ((N + 1) * r) → Bool) :=
  fun _ _ h => Subtype.ext (padSeq_injective hn c (vertexBits_injective r (N + 1) h))

/-- The vertices `i`, `i + 1`, `i + 2` that the generator `i` of the braid group on `n` strands
changes are among the `N + 1 ≥ n + 1` vertices of the register. -/
theorem val_add_two_le_of_le {n : ℕ} (hn : n ≤ N) (i : Fin (n - 1)) : (i : ℕ) + 2 ≤ N := by
  omega

/-- The entries between the codes of two walks of the gate of a crossing applied to the wires of
the vertices `i`, `i + 1`, `i + 2`: the entries of the braid matrix of the generator `i` of the
path model, respectively of its conjugate transpose. -/
theorem opAt_pathGate_walkCode (b : Bool) {n ℓ : ℕ} (hn : n ≤ N) (c : Fin (N + 1) → Fin r)
    (i : Fin (n - 1)) (P' P : Path r n ℓ) :
    opAt (pathGate r b) (tripleWires r N i (val_add_two_le_of_le hn i)) (walkCode N c P')
        (walkCode N c P) =
      (if b then star (braidMatrix r n ℓ i) else braidMatrix r n ℓ i) P' P := by
  have hi : (i : ℕ) + 2 ≤ n := by omega
  have hiff : padSeq n c P'.1 = padSeq n c P.1 ↔ P' = P :=
    ⟨fun hh => Subtype.ext (padSeq_injective hn c hh), fun hh => by rw [hh]⟩
  have hite : ∀ z : ℂ, (if padSeq n c P'.1 = padSeq n c P.1 then z else 0) =
      if P' = P then z else 0 := by
    intro z
    by_cases hPP : P' = P
    · rw [if_pos hPP, if_pos (hiff.2 hPP)]
    · rw [if_neg hPP, if_neg (mt hiff.1 hPP)]
  unfold walkCode
  rw [opAt_pathGate_vertexBits, bigTL_padSeq hn hi, ← tl_apply_eq, hite]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    unfold braidMatrix
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply, smul_eq_mul, smul_eq_mul, mul_ite, mul_one, mul_zero]
  · simp only [if_true]
    rw [star_braidMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The gate of a crossing applied to the wires of the vertices `i`, `i + 1`, `i + 2` has no
entry from the code of a walk to a bit string that is not the code of a walk. -/
theorem opAt_pathGate_walkCode_of_left (b : Bool) {n ℓ : ℕ} (hn : n ≤ N)
    (c : Fin (N + 1) → Fin r) (i : Fin (n - 1)) {s : Fin ((N + 1) * r) → Bool}
    (hs : ∀ P' : Path r n ℓ, s ≠ walkCode N c P') (P : Path r n ℓ) :
    opAt (pathGate r b) (tripleWires r N i (val_add_two_le_of_le hn i)) s (walkCode N c P) = 0 := by
  have hi : (i : ℕ) + 2 ≤ n := by omega
  by_cases hs' : ∃ f', s = vertexBits r (N + 1) f'
  · obtain ⟨f', rfl⟩ := hs'
    unfold walkCode
    rw [opAt_pathGate_vertexBits]
    have hne : f' ≠ padSeq n c P.1 := fun hh => hs P (by rw [hh]; rfl)
    have hb : bigTL r N i (val_add_two_le_of_le hn i) f' (padSeq n c P.1) = 0 := by
      by_contra hb
      obtain ⟨q', rfl⟩ := exists_eq_padSeq_of_bigTL_ne_zero hn hi c f' P.1 hb
      rw [bigTL_padSeq hn hi] at hb
      exact hs ⟨q', isPath_of_bigTL_ne_zero hi P q' hb⟩ rfl
    rw [hb, if_neg hne, Complex.ofReal_zero, mul_zero, add_zero]
  · exact opAt_pathGate_apply_of_left b _ (fun f' hf' => hs' ⟨f', hf'⟩) _

/-- On the codes of the walks of `n ≤ N` steps, the gate of a crossing applied to the wires of
the vertices `i`, `i + 1`, `i + 2` is the braid matrix of the generator `i` of the path model,
respectively its conjugate transpose. -/
theorem opAt_pathGate_mul_codeMatrix_walkCode (b : Bool) {n ℓ : ℕ} (hn : n ≤ N)
    (c : Fin (N + 1) → Fin r) (i : Fin (n - 1)) :
    opAt (pathGate r b) (tripleWires r N i (val_add_two_le_of_le hn i)) *
        codeMatrix (walkCode N c : Path r n ℓ → Fin ((N + 1) * r) → Bool) =
      codeMatrix (walkCode N c : Path r n ℓ → Fin ((N + 1) * r) → Bool) *
        (if b then star (braidMatrix r n ℓ i) else braidMatrix r n ℓ i :
          Matrix (Path r n ℓ) (Path r n ℓ) ℂ) := by
  ext s P
  rw [mul_codeMatrix_apply, Matrix.mul_apply]
  by_cases hs : ∃ P' : Path r n ℓ, s = walkCode N c P'
  · obtain ⟨P', rfl⟩ := hs
    rw [Finset.sum_eq_single P']
    · rw [codeMatrix_apply, if_pos rfl, one_mul, opAt_pathGate_walkCode b hn]
    · intro P'' _ hne
      rw [codeMatrix_apply, if_neg fun hh => hne (walkCode_injective hn c hh).symm, zero_mul]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [opAt_pathGate_walkCode_of_left b hn c i (fun P' hP' => hs ⟨P', hP'⟩)]
    symm
    refine Finset.sum_eq_zero fun P' _ => ?_
    rw [codeMatrix_apply, if_neg fun hh => hs ⟨P', hh⟩, zero_mul]

/-! ### Braid words -/

/-- On the codes of the walks of `n ≤ N` steps, the product of the gates of the letters of a
braid word on `n` strands, each applied to the wires of the three vertices that its generator
changes, is the product of the matrices of the letters in the path model: the braid matrix
for a letter with flag `false`, and its conjugate transpose for a letter with flag `true`. -/
theorem prod_opAt_pathGate_mul_codeMatrix_walkCode {n ℓ : ℕ} (hn : n ≤ N)
    (c : Fin (N + 1) → Fin r) (w : List (Fin (n - 1) × Bool)) :
    (w.map fun x =>
        opAt (pathGate r x.2) (tripleWires r N x.1 (val_add_two_le_of_le hn x.1))).prod *
        codeMatrix (walkCode N c : Path r n ℓ → Fin ((N + 1) * r) → Bool) =
      codeMatrix (walkCode N c : Path r n ℓ → Fin ((N + 1) * r) → Bool) *
        platWordMatrix r n ℓ w := by
  induction w with
  | nil =>
    unfold platWordMatrix
    rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, Matrix.one_mul, Matrix.mul_one]
  | cons x w ih =>
    have e : platWordMatrix r n ℓ (x :: w) =
        (if x.2 then star (braidMatrix r n ℓ x.1) else braidMatrix r n ℓ x.1) *
          platWordMatrix r n ℓ w := by
      unfold platWordMatrix
      rw [List.map_cons, List.prod_cons]
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
      opAt_pathGate_mul_codeMatrix_walkCode x.2 hn, Matrix.mul_assoc, e]

/-- The entries between the codes of two walks of the product of the gates of the letters of a
braid word are the entries of the product of the matrices of the letters in the path model. -/
theorem prod_opAt_pathGate_walkCode {n ℓ : ℕ} (hn : n ≤ N) (c : Fin (N + 1) → Fin r)
    (w : List (Fin (n - 1) × Bool)) (P' P : Path r n ℓ) :
    (w.map fun x =>
        opAt (pathGate r x.2) (tripleWires r N x.1 (val_add_two_le_of_le hn x.1))).prod
        (walkCode N c P') (walkCode N c P) = platWordMatrix r n ℓ w P' P := by
  have h := congrFun (congrFun (prod_opAt_pathGate_mul_codeMatrix_walkCode (ℓ := ℓ) hn c w)
    (walkCode N c P')) P
  rw [mul_codeMatrix_apply, Matrix.mul_apply, Finset.sum_eq_single P'] at h
  · rw [h, codeMatrix_apply, if_pos rfl, one_mul]
  · intro P'' _ hne
    rw [codeMatrix_apply, if_neg fun hh => hne (walkCode_injective hn c hh).symm, zero_mul]
  · intro hh
    exact absurd (Finset.mem_univ _) hh

/-- The product of the matrices of the letters of the reversed word is the transpose of the
product for the word: the matrices of the letters are symmetric. -/
theorem platWordMatrix_reverse (k n ℓ : ℕ) (w : List (Fin (n - 1) × Bool)) :
    platWordMatrix k n ℓ w.reverse = (platWordMatrix k n ℓ w)ᵀ := by
  unfold platWordMatrix
  rw [Matrix.transpose_list_prod, List.map_map, List.map_reverse]
  congr 2
  refine List.map_congr_left fun x _ => ?_
  rw [Function.comp_apply]
  split_ifs
  · rw [← braidMatrix_map_star, ← Matrix.transpose_map, transpose_braidMatrix]
  · rw [transpose_braidMatrix]

/-! ### The zigzag -/

/-- The sequence `1, 2, 1, 2, …` of `m` vertices of the line graph with the vertices
`1, …, r - 1`, for `r ≥ 3`. -/
def zigzagSeq (r m : ℕ) (hr : 3 ≤ r) : Fin m → Fin r :=
  fun j => ⟨zigzagVertex j, by unfold zigzagVertex; split_ifs <;> omega⟩

/-- The code of the zigzag walk of `2n` steps followed by the zigzag sequence is the code of
the zigzag sequence. -/
theorem walkCode_zigzag (N : ℕ) (hr : 3 ≤ r) (n : ℕ) :
    walkCode N (zigzagSeq r (N + 1) hr) (zigzag r n hr) =
      vertexBits r (N + 1) (zigzagSeq r (N + 1) hr) := by
  unfold walkCode
  congr 1
  funext j
  by_cases hj : (j : ℕ) < 2 * n + 1
  · exact padSeq_of_lt _ _ hj j.2
  · exact padSeq_of_le _ _ j (Nat.le_of_not_lt hj)

/-- **The gates of a braid word at the zigzag.** Let `r ≥ 3`, and let `w` be a braid word on
`2n` strands. On a register of `N + 1 ≥ 2n + 1` blocks of `r` wires, apply the gates of the
letters of `w`, the first letter first, each to the wires of the three vertices that its
generator changes. The entry of the resulting matrix at the code of the sequence
`1, 2, 1, 2, …` is the complex conjugate of the entry of the matrix of `w` in the path model
at the walk `1, 2, 1, …, 2, 1` of `2n` steps. -/
theorem prod_reverse_opAt_pathGate_zigzag (hr : 3 ≤ r) {n : ℕ} (hn : 2 * n ≤ N)
    (w : List (Fin (2 * n - 1) × Bool)) :
    (w.map fun x =>
        opAt (pathGate r x.2) (tripleWires r N x.1 (val_add_two_le_of_le hn x.1))).reverse.prod
        (vertexBits r (N + 1) (zigzagSeq r (N + 1) hr))
        (vertexBits r (N + 1) (zigzagSeq r (N + 1) hr)) =
      star (wordMatrix r (2 * n) 1 w (zigzag r n hr) (zigzag r n hr)) := by
  have h := prod_opAt_pathGate_walkCode hn (zigzagSeq r (N + 1) hr) w.reverse (zigzag r n hr)
    (zigzag r n hr)
  rw [walkCode_zigzag N hr n, List.map_reverse] at h
  rw [h, platWordMatrix_reverse, Matrix.transpose_apply, platWordMatrix_eq_map_star_wordMatrix,
    Matrix.map_apply]

end JonesApproximation
