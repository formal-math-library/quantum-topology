import Canon.Lemmas.JonesDichotomy.GenericLocality

/-!
# The generators of one block on the qubit code, in the generic path model

A block of the qubit code is four strands: the walks of four steps from the vertex `1` to itself
are the two code walks `1, 2, 1, 2, 1` (the bit `false`) and `1, 2, 3, 2, 1` (the bit `true`),
and nothing else. In the generic path model at the loop value `δ` the first two generators of the
block have the matrices

* `e_0 = [[δ, 0], [0, 0]]`, so that `e_0 / δ` is the projection to the bit `false`;
* `e_1 = (1 / δ) [[1, 1], [δ² - 1, δ² - 1]]`

in the basis of the two bits (rows: the new bit). By locality, every combination `α + β e_j` of
the unit and one of these generators at the block `b` of a register of `B` blocks acts on the
code vectors of the register as the corresponding two by two matrix placed on the qubit `b`.

* `JonesRep.Generic.codeWalk_decode_block`: the walks of one block are code walks.
* `JonesRep.Generic.tl_zero_codeWalk`, `JonesRep.Generic.tl_one_codeWalk`: the entries.
* `JonesRep.Generic.IsLocal.mulVec_codeVec_block`: a matrix that is local at one block acts on
  code vectors by the matrix of its small form in the basis of the two code walks.
* `JonesRep.Generic.mulVec_codeVec_tl_zero`, `JonesRep.Generic.mulVec_codeVec_tl_one`: the
  operators `α + β e_(4b)` and `α + β e_(4b+1)` on the code vectors of a register.
-/

namespace JonesRep.Generic

open Matrix JonesApproximation

variable {r : ℕ}

/-! ### The two walks of a block -/

/-- The vertices of the code walk of one block with the bit `b`: `1, 2, 1, 2, 1` for `false`
and `1, 2, 3, 2, 1` for `true`. -/
theorem codeVertex_block (b : Bool) :
    codeVertex (fun _ : Fin 1 => b) 0 = 1 ∧ codeVertex (fun _ : Fin 1 => b) 1 = 2 ∧
      codeVertex (fun _ : Fin 1 => b) 2 = (if b then 3 else 1) ∧
      codeVertex (fun _ : Fin 1 => b) 3 = 2 := by
  cases b <;> decide

/-- A bit string of one qubit is the constant function of its bit. -/
theorem eq_const_of_fin_one (β : Fin 1 → Bool) : β = fun _ => β 0 := by
  funext i
  rw [Fin.fin_one_eq_zero i]

/-- Every walk of the four steps of one block from `1` to `1` is a code walk. -/
theorem codeWalk_decode_block (hr : 4 ≤ r) (q : Path r (4 * 1) 1) :
    codeWalk hr (decode q) = q := by
  rw [codeWalk_decode_iff]
  intro i hi
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl
  · rw [q.vertex_eq (by omega)]
    exact q.2.1
  · rw [q.vertex_eq (by omega)]
    exact q.2.2.1

/-! ### The entries of the generators -/

/-- The weight of the vertex `3` is `δ² - 1`. -/
theorem weight_three (δ : ℂ) : weight δ 3 = δ ^ 2 - 1 := by
  have h := weight_add δ 1
  rw [weight_one, weight_two] at h
  linear_combination h

/-- **The first generator of a block on the code.** In the basis of the two code walks of one
block, the generator `e_0` of the generic path model has the entry `δ` from the bit `false` to
itself and no other entry: `e_0 / δ` is the projection to the bit `false`. -/
theorem tl_zero_codeWalk (δ : ℂ) (hr : 4 ≤ r) (β β' : Fin 1 → Bool) :
    tl δ r (4 * 1) 1 ⟨0, by omega⟩ (codeWalk hr β) (codeWalk hr β') =
      if β 0 = false ∧ β' 0 = false then δ else 0 := by
  rw [eq_const_of_fin_one β, eq_const_of_fin_one β']
  simp only
  generalize β 0 = b
  generalize β' 0 = b'
  have v0 : (codeWalk hr fun _ : Fin 1 => b').vertex 0 = 1 := by
    rw [vertex_codeWalk hr _ (by omega)]
    exact (codeVertex_block b').1
  have v2 : (codeWalk hr fun _ : Fin 1 => b').vertex (0 + 2) = if b' then 3 else 1 := by
    rw [vertex_codeWalk hr _ (by omega)]
    exact (codeVertex_block b').2.2.1
  have v1 : (codeWalk hr fun _ : Fin 1 => b).vertex (0 + 1) = 2 := by
    rw [vertex_codeWalk hr _ (by omega)]
    exact (codeVertex_block b).2.1
  have hcond : ((∀ j : Fin (4 * 1 + 1), (j : ℕ) ≠ 0 + 1 →
        (codeWalk hr fun _ : Fin 1 => b).1 j = (codeWalk hr fun _ : Fin 1 => b').1 j) ∧
      (1 : ℕ) = if b' then 3 else 1) ↔ (b = false ∧ b' = false) := by
    constructor
    · rintro ⟨h1, h2⟩
      have hb' : b' = false := by
        cases b'
        · rfl
        · simp at h2
      subst hb'
      have h3 := congrArg Fin.val (h1 ⟨2, by omega⟩ (by simp))
      rw [codeWalk_apply_val, codeWalk_apply_val, (codeVertex_block b).2.2.1,
        (codeVertex_block false).2.2.1] at h3
      cases b
      · exact ⟨rfl, rfl⟩
      · simp at h3
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun _ _ => rfl, by simp⟩
  unfold tl
  simp only [v0, v1, v2, weight_one, weight_two, div_one]
  by_cases h : b = false ∧ b' = false
  · rw [if_pos (hcond.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hcond.1 h')), if_neg h]

/-- **The second generator of a block on the code.** In the basis of the two code walks of one
block, the generator `e_1` of the generic path model has the entry `1 / δ` to the bit `false`
and `(δ² - 1) / δ` to the bit `true`, from either bit. -/
theorem tl_one_codeWalk (δ : ℂ) (hr : 4 ≤ r) (β β' : Fin 1 → Bool) :
    tl δ r (4 * 1) 1 ⟨1, by omega⟩ (codeWalk hr β) (codeWalk hr β') =
      (if β 0 then δ ^ 2 - 1 else 1) / δ := by
  have hag : ∀ j : Fin (4 * 1 + 1), (j : ℕ) ≠ 1 + 1 →
      (codeWalk hr β).1 j = (codeWalk hr β').1 j := by
    intro j hj
    apply Fin.ext
    rw [codeWalk_apply_val, codeWalk_apply_val]
    have hlt := j.isLt
    have h2 : ¬ (j : ℕ) % 4 = 2 := by omega
    unfold codeVertex
    simp only [h2, if_false]
  have v1 : (codeWalk hr β').vertex 1 = 2 := by
    rw [vertex_codeWalk hr _ (by omega), eq_const_of_fin_one β']
    exact (codeVertex_block _).2.1
  have v3 : (codeWalk hr β').vertex (1 + 2) = 2 := by
    rw [vertex_codeWalk hr _ (by omega), eq_const_of_fin_one β']
    exact (codeVertex_block _).2.2.2
  have v2 : (codeWalk hr β).vertex (1 + 1) = if β 0 then 3 else 1 := by
    rw [vertex_codeWalk hr _ (by omega)]
    conv_lhs => rw [eq_const_of_fin_one β]
    exact (codeVertex_block _).2.2.1
  unfold tl
  rw [if_pos ⟨hag, by rw [v1, v3]⟩, v1, v2, weight_two]
  cases β 0
  · simp [weight_one]
  · simp [weight_three]

/-! ### Operators of one block on the code vectors of a register -/

variable {B b : ℕ}

/-- **A local matrix at one block on the qubit code.** A matrix that is local at the four strands
of the block `b` of a register of `B` blocks sends the code vector of a vector `v` to the code
vector of the image of `v` under the two by two matrix of its small form in the basis of the two
code walks of a block, placed on the qubit `b`. -/
theorem IsLocal.mulVec_codeVec_block (hr : 4 ≤ r) (hb : b + 1 ≤ B)
    {hsm : 4 * b + 4 * 1 ≤ 4 * B} {X : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ}
    {x : Matrix (Path r (4 * 1) 1) (Path r (4 * 1) 1) ℂ} (hX : IsLocal hsm X x)
    (v : (Fin B → Bool) → ℂ) :
    X *ᵥ codeVec hr v =
      codeVec hr (Quantum.placeGate
        (Matrix.of fun β β' : Fin 1 → Bool => x (codeWalk hr β) (codeWalk hr β')) B b hb *ᵥ v) :=
  hX.mulVec_codeVec hr hb _ (fun _ _ => rfl)
    (fun q _ hq => absurd (codeWalk_decode_block hr q) hq) v

/-- **The first generator of a block on the code vectors of a register.** For numbers `α`, `β`,
the operator `α + β e_(4b)` of the generic path model sends the code vector of `v` to the code
vector of the image of `v` under the matrix `α + β [[δ, 0], [0, 0]]` placed on the qubit `b`.
With `α = 0`, `β = 1 / δ` this is the projection of the qubit to the bit `false`; with `α = 1`,
`β = (ρ - 1) / δ` the weight `ρ` on the bit `false`. -/
theorem mulVec_codeVec_tl_zero (δ : ℂ) (hr : 4 ≤ r) (hb : b + 1 ≤ B) (α β : ℂ)
    (v : (Fin B → Bool) → ℂ) :
    (α • (1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) +
        β • tl δ r (4 * B) 1 ⟨4 * b, by omega⟩) *ᵥ codeVec hr v =
      codeVec hr (Quantum.placeGate
        (Matrix.of fun s' s : Fin 1 → Bool =>
          α * (if s' = s then 1 else 0) + β * (if s' 0 = false ∧ s 0 = false then δ else 0))
        B b hb *ᵥ v) := by
  have hsm : 4 * b + 4 * 1 ≤ 4 * B := by omega
  have hX : IsLocal hsm
      (α • (1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) +
        β • tl δ r (4 * B) 1 ⟨4 * b, by omega⟩)
      (α • (1 : Matrix (Path r (4 * 1) 1) (Path r (4 * 1) 1) ℂ) +
        β • tl δ r (4 * 1) 1 ⟨0, by omega⟩) :=
    ((IsLocal.one hsm).smul α).add ((isLocal_tl δ hsm ⟨0, by omega⟩).smul β)
  rw [hX.mulVec_codeVec_block hr hb v]
  congr 3
  ext s' s
  rw [Matrix.of_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    tl_zero_codeWalk δ hr, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
  by_cases h : s' = s
  · rw [if_pos (show codeWalk hr s' = codeWalk hr s by rw [h]), if_pos h]
  · rw [if_neg (fun h' => h (codeWalk_injective hr h')), if_neg h]

/-- **The second generator of a block on the code vectors of a register.** For numbers `α`, `β`,
the operator `α + β e_(4b+1)` of the generic path model sends the code vector of `v` to the code
vector of the image of `v` under the matrix `α + (β / δ) [[1, 1], [δ² - 1, δ² - 1]]` placed on
the qubit `b`. -/
theorem mulVec_codeVec_tl_one (δ : ℂ) (hr : 4 ≤ r) (hb : b + 1 ≤ B) (α β : ℂ)
    (v : (Fin B → Bool) → ℂ) :
    (α • (1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) +
        β • tl δ r (4 * B) 1 ⟨4 * b + 1, by omega⟩) *ᵥ codeVec hr v =
      codeVec hr (Quantum.placeGate
        (Matrix.of fun s' s : Fin 1 → Bool =>
          α * (if s' = s then 1 else 0) + β * ((if s' 0 then δ ^ 2 - 1 else 1) / δ))
        B b hb *ᵥ v) := by
  have hsm : 4 * b + 4 * 1 ≤ 4 * B := by omega
  have hX : IsLocal hsm
      (α • (1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) ℂ) +
        β • tl δ r (4 * B) 1 ⟨4 * b + 1, by omega⟩)
      (α • (1 : Matrix (Path r (4 * 1) 1) (Path r (4 * 1) 1) ℂ) +
        β • tl δ r (4 * 1) 1 ⟨1, by omega⟩) :=
    ((IsLocal.one hsm).smul α).add ((isLocal_tl δ hsm ⟨1, by omega⟩).smul β)
  rw [hX.mulVec_codeVec_block hr hb v]
  congr 3
  ext s' s
  rw [Matrix.of_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    tl_one_codeWalk δ hr, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
  by_cases h : s' = s
  · rw [if_pos (show codeWalk hr s' = codeWalk hr s by rw [h]), if_pos h]
  · rw [if_neg (fun h' => h (codeWalk_injective hr h')), if_neg h]

end JonesRep.Generic
