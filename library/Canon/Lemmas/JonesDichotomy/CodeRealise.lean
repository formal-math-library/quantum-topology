import Canon.Lemmas.JonesDichotomy.CodeBlock
import Canon.Lemmas.JonesDichotomy.CodeOps

/-!
# Code operators as operators of the generic path model

A matrix `X` on the walks of `4 B` steps *acts on the code* as a matrix `a` on the bit strings of
`B` blocks when it sends the code vector of every vector `v` to the code vector of `a v`
(`JonesRep.Generic.ActsOnCode`). Such matrices multiply, and their entries at code walks are the
entries of `a`. This file shows that the code operators of a counting network
(`JonesDichotomy.opMatrix`) are the actions on the code of operators of the generic path model.

* One block: the combinations `α + β e_i` of the unit and a generator of the block
  (`actsOnCode_tl_zero`, `actsOnCode_tl_one`); with the idempotent `p = e_i / δ` and `q = 1 - p`
  these are the operators `p`, `q`, `q + ρ p`, `p + ρ q` that the kinds `0, …, 5` of code
  operators use (`actsOnCode_projOne`, `actsOnCode_lamOne`, `actsOnCode_projTwo`,
  `actsOnCode_one_sub_projTwo`, `actsOnCode_negTwo` and the two forms with a free `ρ`).
* Some blocks: a matrix that is local at the blocks and whose small form has one entry in the
  column of every code walk, at a code walk, acts on the code as a matrix placed on these blocks
  (`IsLocal.actsOnCode_of_monomial`). On two neighbouring blocks this gives the diagonal
  operators `JonesDichotomy.placeDiag` (`IsLocal.actsOnCode_placeDiag`) and the exchange
  `swapMatrix` of the two blocks (`IsLocal.actsOnCode_swapMatrix`).
* Routing: conjugation by the exchange of two neighbouring blocks moves a diagonal operator of
  two blocks (`swapMatrix_mul_placeDiag_mul_swapMatrix`); `routeBlock` follows a block through
  a list of exchanges.
* Networks: the product of operators that act as the code operators of a list acts as the matrix
  of the list (`actsOnCode_netMatrix`).
-/

namespace JonesRep.Generic

open Matrix JonesApproximation JonesDichotomy

variable {r B : ℕ}

/-! ### Matrices that act on the code -/

/-- The matrix `X` on the walks of `4 B` steps acts on the code as the matrix `a` on the bit
strings of `B` blocks: it sends the code vector of every vector `v` to the code vector of
`a v`. -/
def ActsOnCode (hr : 4 ≤ r) (X : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ)
    (a : Matrix (Fin B → Bool) (Fin B → Bool) ℂ) : Prop :=
  ∀ v : (Fin B → Bool) → ℂ, X *ᵥ codeVec hr v = codeVec hr (a *ᵥ v)

/-- The column of a matrix at a code walk: its product with the code vector of a basis
vector. -/
theorem mulVec_codeVec_single (hr : 4 ≤ r) (X : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ)
    (β' : Fin B → Bool) (P : Path r (4 * B) 1) :
    (X *ᵥ codeVec hr (Pi.single β' 1)) P = X P (codeWalk hr β') := by
  change ∑ P', X P P' * codeVec hr (Pi.single β' 1) P' = _
  rw [sum_mul_codeVec, Finset.sum_eq_single β']
  · rw [Pi.single_eq_same, mul_one]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, mul_zero]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- The unit matrix acts on the code as the unit matrix. -/
theorem ActsOnCode.one (hr : 4 ≤ r) : ActsOnCode (B := B) hr 1 1 := fun v => by
  rw [Matrix.one_mulVec, Matrix.one_mulVec]

/-- A product of matrices that act on the code acts as the product. -/
theorem ActsOnCode.mul {hr : 4 ≤ r} {X Y : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ}
    {a b : Matrix (Fin B → Bool) (Fin B → Bool) ℂ} (hX : ActsOnCode hr X a)
    (hY : ActsOnCode hr Y b) : ActsOnCode hr (X * Y) (a * b) := fun v => by
  rw [← Matrix.mulVec_mulVec, hY v, hX, Matrix.mulVec_mulVec]

/-- A product of a list of matrices that act on the code acts as the product of the list of
their actions. -/
theorem ActsOnCode.list_prod {hr : 4 ≤ r}
    {Xs : List (Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ)}
    {as : List (Matrix (Fin B → Bool) (Fin B → Bool) ℂ)}
    (h : List.Forall₂ (ActsOnCode hr) Xs as) : ActsOnCode hr Xs.prod as.prod := by
  induction h with
  | nil => exact ActsOnCode.one hr
  | cons h _ ih =>
    rw [List.prod_cons, List.prod_cons]
    exact h.mul ih

/-- The entries at two code walks of a matrix that acts on the code are the entries of its
action. -/
theorem ActsOnCode.apply_codeWalk {hr : 4 ≤ r}
    {X : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ}
    {a : Matrix (Fin B → Bool) (Fin B → Bool) ℂ} (hX : ActsOnCode hr X a)
    (β β' : Fin B → Bool) : X (codeWalk hr β) (codeWalk hr β') = a β β' := by
  rw [← mulVec_codeVec_single hr X β', hX, codeVec_codeWalk, Matrix.mulVec_single_one,
    Matrix.col_apply]

/-! ### Operators of one block -/

variable {b : ℕ}

/-- A matrix of one qubit placed on the qubit `b` of a register is the matrix of one block placed
on the block `b`. -/
theorem placeGate_eq_placeOne (M : Bool → Bool → ℂ) (hb : b + 1 ≤ B) :
    Quantum.placeGate (Matrix.of fun s' s : Fin 1 → Bool => M (s' 0) (s 0)) B b hb =
      placeOne B b M := by
  ext x y
  unfold Quantum.placeGate placeOne
  rw [Matrix.of_apply, Matrix.of_apply, dif_pos (by omega : b < B)]
  have hiff : (∀ i : Fin B, (i : ℕ) < b ∨ b + 1 ≤ (i : ℕ) → x i = y i) ↔
      ∀ j : Fin B, (j : ℕ) ≠ b → x j = y j :=
    ⟨fun h j hj => h j (by omega), fun h i hi => h i (by omega)⟩
  by_cases h : ∀ j : Fin B, (j : ℕ) ≠ b → x j = y j
  · rw [if_pos (hiff.2 h), if_pos h]
    rfl
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

/-- Two bit strings of one qubit are equal when their bits are. -/
theorem fin_one_eq_iff (s' s : Fin 1 → Bool) : s' = s ↔ s' 0 = s 0 :=
  ⟨fun h => by rw [h], fun h => by rw [eq_const_of_fin_one s', eq_const_of_fin_one s, h]⟩

/-- **The first generator of a block acts on the code.** For numbers `α`, `β`, the operator
`α + β e_(4b)` of the generic path model acts on the code as the matrix
`α + β [[δ, 0], [0, 0]]` on the block `b`. -/
theorem actsOnCode_tl_zero (δ : ℂ) (hr : 4 ≤ r) (hb : b < B) (α β : ℂ) :
    ActsOnCode hr (α • (1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) +
        β • tlOrZero δ r (4 * B) 1 (4 * b))
      (placeOne B b fun s' s =>
        α * (if s' = s then 1 else 0) + β * (if s' = false ∧ s = false then δ else 0)) := by
  intro v
  rw [tlOrZero_of_lt δ r (4 * B) 1 (by omega : 4 * b < 4 * B - 1),
    mulVec_codeVec_tl_zero δ hr (by omega : b + 1 ≤ B) α β v, ← placeGate_eq_placeOne _ hb]
  congr 3
  ext s' s
  simp only [Matrix.of_apply, fin_one_eq_iff s' s]

/-- **The second generator of a block acts on the code.** For numbers `α`, `β`, the operator
`α + β e_(4b+1)` of the generic path model acts on the code as the matrix
`α + (β / δ) [[1, 1], [δ² - 1, δ² - 1]]` on the block `b`. -/
theorem actsOnCode_tl_one (δ : ℂ) (hr : 4 ≤ r) (hb : b < B) (α β : ℂ) :
    ActsOnCode hr (α • (1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) +
        β • tlOrZero δ r (4 * B) 1 (4 * b + 1))
      (placeOne B b fun s' s =>
        α * (if s' = s then 1 else 0) + β * ((if s' then δ ^ 2 - 1 else 1) / δ)) := by
  intro v
  rw [tlOrZero_of_lt δ r (4 * B) 1 (by omega : 4 * b + 1 < 4 * B - 1),
    mulVec_codeVec_tl_one δ hr (by omega : b + 1 ≤ B) α β v, ← placeGate_eq_placeOne _ hb]
  congr 3
  ext s' s
  simp only [Matrix.of_apply, fin_one_eq_iff s' s]

/-- The idempotent `e_(4b) / δ` acts on the code as the projection of the block `b` to the bit
`false` (the code operators of kind `2`). -/
theorem actsOnCode_projOne {δ : ℂ} (hδ : δ ≠ 0) (hr : 4 ≤ r) (hb : b < B) :
    ActsOnCode hr (δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b)) (placeOne B b m0) := by
  have h := actsOnCode_tl_zero δ hr hb 0 δ⁻¹
  rw [zero_smul, zero_add] at h
  have ea : (fun s' s : Bool => (0 : ℂ) * (if s' = s then 1 else 0) +
      δ⁻¹ * (if s' = false ∧ s = false then δ else 0)) = m0 := by
    funext s' s
    unfold m0
    by_cases hs : s' = false ∧ s = false
    · rw [if_pos hs, if_pos hs, zero_mul, zero_add, inv_mul_cancel₀ hδ]
    · rw [if_neg hs, if_neg hs, zero_mul, mul_zero, add_zero]
  rwa [ea] at h

/-- With `p = e_(4b) / δ` and `q = 1 - p`, the operator `q + ρ p` acts on the code as the weight
`ρ` on the bit `false` of the block `b` (the code operators of kinds `3` and `4`). -/
theorem actsOnCode_lamOne {δ : ℂ} (hδ : δ ≠ 0) (hr : 4 ≤ r) (hb : b < B) (ρ : ℂ) :
    ActsOnCode hr
      ((1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) -
          δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b) +
        ρ • (δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b)))
      (placeOne B b (mLam ρ)) := by
  have h := actsOnCode_tl_zero δ hr hb 1 ((ρ - 1) * δ⁻¹)
  have eX : (1 : ℂ) • (1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) +
      ((ρ - 1) * δ⁻¹) • tlOrZero δ r (4 * B) 1 (4 * b) =
      (1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) -
          δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b) +
        ρ • (δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b)) := by
    rw [one_smul, smul_smul, sub_mul, one_mul, sub_smul]
    abel
  have ea : (fun s' s : Bool => (1 : ℂ) * (if s' = s then 1 else 0) +
      (ρ - 1) * δ⁻¹ * (if s' = false ∧ s = false then δ else 0)) = mLam ρ := by
    funext s' s
    unfold mLam
    cases s' <;> cases s <;> simp [mul_assoc, inv_mul_cancel₀ hδ]
  rwa [eX, ea] at h

/-- With `p = e_(4b+1) / δ` and `q = 1 - p`, the operator `p + ρ q` acts on the code as the
matrix `mP + ρ mQ` on the block `b`. -/
theorem actsOnCode_projTwo_add_smul {δ : ℂ} (hδ : δ ≠ 0) (hr : 4 ≤ r) (hb : b < B) (ρ : ℂ) :
    ActsOnCode hr
      (δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b + 1) +
        ρ • ((1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) -
          δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b + 1)))
      (placeOne B b fun s' s => mP δ s' s + ρ * mQ δ s' s) := by
  have h := actsOnCode_tl_one δ hr hb ρ ((1 - ρ) * δ⁻¹)
  have eX : ρ • (1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) +
      ((1 - ρ) * δ⁻¹) • tlOrZero δ r (4 * B) 1 (4 * b + 1) =
      δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b + 1) +
        ρ • ((1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) -
          δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b + 1)) := by
    rw [smul_sub, smul_smul, sub_mul, one_mul, sub_smul]
    abel
  have ea : (fun s' s : Bool => ρ * (if s' = s then 1 else 0) +
      (1 - ρ) * δ⁻¹ * ((if s' then δ ^ 2 - 1 else 1) / δ)) =
      fun s' s => mP δ s' s + ρ * mQ δ s' s := by
    funext s' s
    unfold mQ mP
    field_simp
    ring
  rwa [eX, ea] at h

/-- With `p = e_(4b+1) / δ` and `q = 1 - p`, the operator `q + ρ p` acts on the code as the
matrix `mQ + ρ mP` on the block `b`. -/
theorem actsOnCode_one_sub_projTwo_add_smul {δ : ℂ} (hδ : δ ≠ 0) (hr : 4 ≤ r) (hb : b < B)
    (ρ : ℂ) :
    ActsOnCode hr
      ((1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) -
          δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b + 1) +
        ρ • (δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b + 1)))
      (placeOne B b fun s' s => mQ δ s' s + ρ * mP δ s' s) := by
  have h := actsOnCode_tl_one δ hr hb 1 ((ρ - 1) * δ⁻¹)
  have eX : (1 : ℂ) • (1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) +
      ((ρ - 1) * δ⁻¹) • tlOrZero δ r (4 * B) 1 (4 * b + 1) =
      (1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) -
          δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b + 1) +
        ρ • (δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b + 1)) := by
    rw [one_smul, smul_smul, sub_mul, one_mul, sub_smul]
    abel
  have ea : (fun s' s : Bool => (1 : ℂ) * (if s' = s then 1 else 0) +
      (ρ - 1) * δ⁻¹ * ((if s' then δ ^ 2 - 1 else 1) / δ)) =
      fun s' s => mQ δ s' s + ρ * mP δ s' s := by
    funext s' s
    unfold mQ mP
    field_simp
    ring
  rwa [eX, ea] at h

/-- The idempotent `e_(4b+1) / δ` acts on the code as the matrix `mP` on the block `b` (the code
operators of kind `0`). -/
theorem actsOnCode_projTwo {δ : ℂ} (hδ : δ ≠ 0) (hr : 4 ≤ r) (hb : b < B) :
    ActsOnCode hr (δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b + 1)) (placeOne B b (mP δ)) := by
  have h := actsOnCode_projTwo_add_smul hδ hr hb 0
  simp only [zero_smul, add_zero, zero_mul] at h
  exact h

/-- The idempotent `1 - e_(4b+1) / δ` acts on the code as the matrix `mQ` on the block `b` (the
code operators of kind `1`). -/
theorem actsOnCode_one_sub_projTwo {δ : ℂ} (hδ : δ ≠ 0) (hr : 4 ≤ r) (hb : b < B) :
    ActsOnCode hr
      ((1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) -
        δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b + 1))
      (placeOne B b (mQ δ)) := by
  have h := actsOnCode_one_sub_projTwo_add_smul hδ hr hb 0
  simp only [zero_smul, add_zero, zero_mul] at h
  exact h

/-- With `p = e_(4b+1) / δ` and `q = 1 - p`, the operator `q - (δ² - 1)⁻¹ p` acts on the code as
the matrix `mNeg` on the block `b` (the code operators of kind `5`). -/
theorem actsOnCode_negTwo {δ : ℂ} (hδ : δ ≠ 0) (hr : 4 ≤ r) (hb : b < B) :
    ActsOnCode hr
      ((1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) -
          δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b + 1) +
        (-(δ ^ 2 - 1)⁻¹) • (δ⁻¹ • tlOrZero δ r (4 * B) 1 (4 * b + 1)))
      (placeOne B b (mNeg δ)) := by
  have h := actsOnCode_one_sub_projTwo_add_smul hδ hr hb (-(δ ^ 2 - 1)⁻¹)
  have ea : (fun s' s : Bool => mQ δ s' s + -(δ ^ 2 - 1)⁻¹ * mP δ s' s) = mNeg δ := by
    funext s' s
    unfold mNeg
    ring
  rwa [ea] at h

/-! ### Local matrices with one entry in the column of every code walk -/

variable {p K : ℕ}

/-- **Locality of the generators, with natural indices.** The matrix of the generator `s + i` on
the walks of `N` steps is local at the strands `s, …, s + m - 1`, with the matrix of the
generator `i` on the walks of `m` steps as its small form. -/
theorem isLocal_tlOrZero (δ : ℂ) {N m s ℓ ℓ' : ℕ} (hsm : s + m ≤ N) {i : ℕ} (hi : i < m - 1) :
    IsLocal hsm (tlOrZero δ r N ℓ (s + i)) (tlOrZero δ r m ℓ' i) := by
  rw [tlOrZero_of_lt δ r N ℓ (by omega : s + i < N - 1), tlOrZero_of_lt δ r m ℓ' hi]
  exact isLocal_tl δ hsm ⟨i, hi⟩

/-- **A local matrix whose small form moves and weighs the code walks.** Let `X` be local at the
strands of the blocks `p, …, p + K - 1`, and let the column of its small form at the code walk
of every bit string `β'` of `K` blocks have one entry, `μ β'` at the code walk of `f β'`. Then
`X` acts on the code as the matrix with the entry `μ β'` at `(f β', β')`, placed on these
blocks. -/
theorem IsLocal.actsOnCode_of_monomial (hr : 4 ≤ r) (hK : p + K ≤ B)
    {hsm : 4 * p + 4 * K ≤ 4 * B} {X : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ}
    {x : Matrix (Path r (4 * K) 1) (Path r (4 * K) 1) ℂ} (hX : IsLocal hsm X x)
    (f : (Fin K → Bool) → Fin K → Bool) (μ : (Fin K → Bool) → ℂ)
    (h : ∀ q β', x q (codeWalk hr β') = if q = codeWalk hr (f β') then μ β' else 0) :
    ActsOnCode hr X
      (Quantum.placeGate (Matrix.of fun β β' => if β = f β' then μ β' else 0) B p hK) := by
  intro v
  refine hX.mulVec_codeVec hr hK _ (fun β β' => ?_) (fun q β' hq => ?_) v
  · rw [h, Matrix.of_apply]
    by_cases hβ : β = f β'
    · rw [if_pos (by rw [hβ]), if_pos hβ]
    · rw [if_neg (fun h' => hβ (codeWalk_injective hr h')), if_neg hβ]
  · rw [h, if_neg]
    intro hq'
    apply hq
    rw [hq', decode_codeWalk]

/-! ### Diagonal operators of two neighbouring blocks -/

/-- A diagonal matrix of two qubits placed on the qubits `b`, `b + 1` of a register is the
diagonal operator of the blocks `b`, `b + 1`. -/
theorem placeGate_eq_placeDiag (G : Bool → Bool → ℂ) (hb : b + 2 ≤ B) :
    Quantum.placeGate (Matrix.diagonal fun β : Fin 2 → Bool => G (β 0) (β 1)) B b hb =
      placeDiag B b (b + 1) G := by
  have h := Quantum.Register.place_diagonal hb fun β : Fin 2 → Bool => G (β 0) (β 1)
  unfold placeDiag
  refine h.trans (congrArg Matrix.diagonal (funext fun x => ?_))
  rw [dif_pos ⟨by omega, by omega⟩]
  rfl

/-- **A local matrix that weighs the code walks of two neighbouring blocks.** Let `X` be local
at the strands of the blocks `b`, `b + 1`, and let the column of its small form at the code walk
of the bits `β'` have one entry, `G (β' 0) (β' 1)` at this walk. Then `X` acts on the code as
the diagonal operator of the blocks `b`, `b + 1` with the weight `G`. -/
theorem IsLocal.actsOnCode_placeDiag (hr : 4 ≤ r) (hb : b + 2 ≤ B)
    {hsm : 4 * b + 4 * 2 ≤ 4 * B} {X : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ}
    {x : Matrix (Path r (4 * 2) 1) (Path r (4 * 2) 1) ℂ} (hX : IsLocal hsm X x)
    (G : Bool → Bool → ℂ)
    (h : ∀ q β', x q (codeWalk hr β') = if q = codeWalk hr β' then G (β' 0) (β' 1) else 0) :
    ActsOnCode hr X (placeDiag B b (b + 1) G) := by
  have h' := hX.actsOnCode_of_monomial hr hb id (fun β => G (β 0) (β 1)) h
  have e : (Matrix.of fun β β' : Fin 2 → Bool => if β = id β' then G (β' 0) (β' 1) else 0) =
      Matrix.diagonal fun β : Fin 2 → Bool => G (β 0) (β 1) := by
    ext β β'
    rw [Matrix.of_apply, Matrix.diagonal_apply, id]
    by_cases hβ : β = β'
    · rw [if_pos hβ, if_pos hβ, hβ]
    · rw [if_neg hβ, if_neg hβ]
  rwa [e, placeGate_eq_placeDiag] at h'

/-! ### The exchange of two neighbouring blocks -/

variable {c : ℕ}

/-- The bit string with the bits of the blocks `c` and `c + 1` exchanged (the bit string itself
when there is no block `c + 1`). -/
def swapBits (c : ℕ) (s : Fin B → Bool) : Fin B → Bool := fun j =>
  if h : Equiv.swap c (c + 1) (j : ℕ) < B then s ⟨Equiv.swap c (c + 1) (j : ℕ), h⟩ else s j

/-- The exchange of the blocks `c`, `c + 1` keeps the places below `B`. -/
theorem swap_lt (hc : c + 1 < B) {a : ℕ} (ha : a < B) : Equiv.swap c (c + 1) a < B := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The bit of the block `c` after the exchange is the bit of the block `c + 1`. -/
theorem swapBits_apply_left (hc : c + 1 < B) (s : Fin B → Bool) :
    swapBits c s ⟨c, by omega⟩ = s ⟨c + 1, hc⟩ := by
  unfold swapBits
  simp only [Equiv.swap_apply_left]
  rw [dif_pos hc]

/-- The bit of the block `c + 1` after the exchange is the bit of the block `c`. -/
theorem swapBits_apply_right (hc : c + 1 < B) (s : Fin B → Bool) :
    swapBits c s ⟨c + 1, hc⟩ = s ⟨c, by omega⟩ := by
  unfold swapBits
  simp only [Equiv.swap_apply_right]
  rw [dif_pos (by omega)]

/-- The exchange of the blocks `c`, `c + 1` keeps the bits of the other blocks. -/
theorem swapBits_apply_of_ne (s : Fin B → Bool) (j : Fin B) (h1 : (j : ℕ) ≠ c)
    (h2 : (j : ℕ) ≠ c + 1) : swapBits c s j = s j := by
  unfold swapBits
  simp only [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [dif_pos j.isLt]

/-- The bit of any block after the exchange of the blocks `c`, `c + 1`, both below `B`. -/
theorem swapBits_apply (hc : c + 1 < B) (s : Fin B → Bool) {a : ℕ} (ha : a < B) :
    swapBits c s ⟨a, ha⟩ = s ⟨Equiv.swap c (c + 1) a, swap_lt hc ha⟩ := by
  unfold swapBits
  rw [dif_pos (swap_lt hc ha)]

/-- Exchanging the bits of two neighbouring blocks twice gives the bit string back. -/
theorem swapBits_swapBits (c : ℕ) (s : Fin B → Bool) : swapBits c (swapBits c s) = s := by
  funext j
  by_cases hc : c + 1 < B
  · rw [show j = ⟨(j : ℕ), j.isLt⟩ from rfl, swapBits_apply hc _ j.isLt,
      swapBits_apply hc _ (swap_lt hc j.isLt)]
    congr 1
    exact Fin.ext (Equiv.swap_apply_self _ _ _)
  · have hid : ∀ t : Fin B → Bool, swapBits c t = t := by
      intro t
      funext i
      unfold swapBits
      by_cases h : Equiv.swap c (c + 1) (i : ℕ) < B
      · rw [dif_pos h]
        congr 1
        apply Fin.ext
        change Equiv.swap c (c + 1) (i : ℕ) = i
        have hi := i.isLt
        rw [Equiv.swap_apply_def] at h ⊢
        split_ifs at h ⊢ <;> omega
      · rw [dif_neg h]
    rw [hid, hid]

/-- The matrix of the exchange of the blocks `c` and `c + 1` on the bit strings of `B` blocks:
the entry at `(s', s)` is `1` when `s'` is `s` with the two bits exchanged. -/
def swapMatrix (B c : ℕ) : Matrix (Fin B → Bool) (Fin B → Bool) ℂ :=
  fun s' s => if s' = swapBits c s then 1 else 0

/-- Conjugation by the exchange of two neighbouring blocks sends a diagonal matrix to the
diagonal matrix of the entries at the exchanged bit strings. -/
theorem swapMatrix_mul_diagonal_mul_swapMatrix (c : ℕ) (d : (Fin B → Bool) → ℂ) :
    swapMatrix B c * Matrix.diagonal d * swapMatrix B c =
      Matrix.diagonal fun s => d (swapBits c s) := by
  ext s' s
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapBits c s)]
  · rw [Matrix.mul_diagonal, Matrix.diagonal_apply]
    unfold swapMatrix
    rw [if_pos rfl, mul_one, swapBits_swapBits]
    by_cases h : s' = s
    · rw [if_pos h, if_pos h, one_mul, h]
    · rw [if_neg h, if_neg h, zero_mul]
  · intro w _ hw
    have : swapMatrix B c w s = 0 := if_neg hw
    rw [this, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Conjugation by an exchange moves a diagonal operator of two blocks.** Conjugating the
diagonal operator of the blocks `a`, `b` with the weight `G` by the exchange of the blocks `c`,
`c + 1` gives the diagonal operator with the same weight of the blocks to which the exchange
sends `a` and `b`. -/
theorem swapMatrix_mul_placeDiag_mul_swapMatrix {a b : ℕ} (hc : c + 1 < B) (ha : a < B)
    (hb : b < B) (G : Bool → Bool → ℂ) :
    swapMatrix B c * placeDiag B a b G * swapMatrix B c =
      placeDiag B (Equiv.swap c (c + 1) a) (Equiv.swap c (c + 1) b) G := by
  unfold placeDiag
  rw [swapMatrix_mul_diagonal_mul_swapMatrix]
  refine congrArg Matrix.diagonal (funext fun s => ?_)
  rw [dif_pos ⟨ha, hb⟩, dif_pos ⟨swap_lt hc ha, swap_lt hc hb⟩, swapBits_apply hc s ha,
    swapBits_apply hc s hb]

/-- The matrix of two qubits that exchanges them, times `μ`, placed on the qubits `c`, `c + 1`
of a register, is `μ` times the exchange of the blocks `c`, `c + 1`. -/
theorem placeGate_eq_smul_swapMatrix (μ : ℂ) (hc : c + 2 ≤ B) :
    Quantum.placeGate
        (Matrix.of fun β β' : Fin 2 → Bool => if β = β' ∘ Equiv.swap 0 1 then μ else 0) B c hc =
      μ • swapMatrix B c := by
  have hc1 : c + 1 < B := by omega
  have key : ∀ x y : Fin B → Bool, x = swapBits c y ↔
      (∀ i : Fin B, (i : ℕ) < c ∨ c + 2 ≤ (i : ℕ) → x i = y i) ∧
        (fun j : Fin 2 => x ⟨c + j, by omega⟩) =
          (fun j : Fin 2 => y ⟨c + j, by omega⟩) ∘ Equiv.swap 0 1 := by
    intro x y
    constructor
    · rintro rfl
      refine ⟨fun i hi => swapBits_apply_of_ne y i (by omega) (by omega), ?_⟩
      funext j
      fin_cases j
      · exact swapBits_apply_left hc1 y
      · exact swapBits_apply_right hc1 y
    · rintro ⟨h1, h2⟩
      funext i
      by_cases hi : (i : ℕ) = c
      · have e : i = ⟨c, by omega⟩ := Fin.ext hi
        rw [e, swapBits_apply_left hc1 y]
        exact congrFun h2 0
      · by_cases hi' : (i : ℕ) = c + 1
        · have e : i = ⟨c + 1, hc1⟩ := Fin.ext hi'
          rw [e, swapBits_apply_right hc1 y]
          exact congrFun h2 1
        · rw [swapBits_apply_of_ne y i hi hi']
          exact h1 i (by omega)
  ext x y
  unfold Quantum.placeGate
  rw [Matrix.of_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  unfold swapMatrix
  by_cases h : x = swapBits c y
  · rw [if_pos h, mul_one, if_pos ((key x y).1 h).1, if_pos ((key x y).1 h).2]
  · rw [if_neg h, mul_zero]
    by_cases h1 : ∀ i : Fin B, (i : ℕ) < c ∨ c + 2 ≤ (i : ℕ) → x i = y i
    · rw [if_pos h1, if_neg fun h2 => h ((key x y).2 ⟨h1, h2⟩)]
    · rw [if_neg h1]

/-- **A local matrix that exchanges the code walks of two neighbouring blocks.** Let `X` be
local at the strands of the blocks `c`, `c + 1`, and let the column of its small form at the
code walk of the bits `β'` have one entry, `μ` at the code walk of the exchanged bits. Then `X`
acts on the code as `μ` times the exchange of the blocks `c`, `c + 1`. -/
theorem IsLocal.actsOnCode_swapMatrix (hr : 4 ≤ r) (hc : c + 2 ≤ B)
    {hsm : 4 * c + 4 * 2 ≤ 4 * B} {X : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ}
    {x : Matrix (Path r (4 * 2) 1) (Path r (4 * 2) 1) ℂ} (hX : IsLocal hsm X x) (μ : ℂ)
    (h : ∀ q β', x q (codeWalk hr β') =
      if q = codeWalk hr (β' ∘ Equiv.swap 0 1) then μ else 0) :
    ActsOnCode hr X (μ • swapMatrix B c) := by
  have h' := hX.actsOnCode_of_monomial hr hc (fun β' => β' ∘ Equiv.swap 0 1) (fun _ => μ) h
  rwa [placeGate_eq_smul_swapMatrix] at h'

/-! ### Routing: the place of a block after exchanges -/

/-- The place of the block `a` after the exchanges of neighbouring blocks at the places `cs`,
the last exchange of the list being made first. -/
def routeBlock (cs : List ℕ) (a : ℕ) : ℕ :=
  cs.foldr (fun c x => Equiv.swap c (c + 1) x) a

/-- Exchanges of neighbouring blocks below `B` keep the places below `B`. -/
theorem routeBlock_lt {cs : List ℕ} (hcs : ∀ c ∈ cs, c + 1 < B) {a : ℕ} (ha : a < B) :
    routeBlock cs a < B := by
  induction cs with
  | nil => exact ha
  | cons c cs ih =>
    exact swap_lt (hcs c List.mem_cons_self) (ih fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))

/-! ### Networks -/

/-- **A network of code operators acts on the code.** If the matrices of a list act on the code
as the code operators of a list, one by one, then their product in the reversed order acts on
the code as the matrix of the list of code operators. -/
theorem actsOnCode_netMatrix_of_forall₂ {hr : 4 ≤ r} (δ : ℂ)
    {Xs : List (Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ)} {ops : List CodeOp}
    (h : List.Forall₂ (fun X op => ActsOnCode hr X (opMatrix δ B op)) Xs ops) :
    ActsOnCode hr Xs.reverse.prod (netMatrix δ B ops) := by
  unfold netMatrix
  apply ActsOnCode.list_prod
  rw [List.forall₂_map_right_iff]
  exact List.rel_reverse h

/-- **A network of code operators acts on the code**, for operators given by a function of the
code operator: if `X op` acts on the code as the code operator `op` for every `op` of a list,
then the product of the `X op` in the reversed order acts on the code as the matrix of the
list. -/
theorem actsOnCode_netMatrix {hr : 4 ≤ r} (δ : ℂ)
    (X : CodeOp → Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) (ops : List CodeOp)
    (h : ∀ op ∈ ops, ActsOnCode hr (X op) (opMatrix δ B op)) :
    ActsOnCode hr (ops.reverse.map X).prod (netMatrix δ B ops) := by
  rw [List.map_reverse]
  apply actsOnCode_netMatrix_of_forall₂
  rw [List.forall₂_map_left_iff, List.forall₂_same]
  exact h

end JonesRep.Generic
