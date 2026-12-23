/-
Cartan subspaces, weights and Chevalley generators of a Lie superalgebra.
-/
import Canon.LieSuper.Metrized
import Canon.LieSuper.Supertrace
import Canon.Lemmas.LieSuper.Ladder.Schur

/-!
# Cartan subspaces and Chevalley generators of a Lie superalgebra

The notions on which the classification of the simple Lie superalgebras with a non-degenerate
Killing form is built.

## Main definitions

* `LieSuperalgebraB.weightSpace g H α`: the vectors on which every element `x` of the subspace `H`
  acts, by the bracket, as the scalar `α x`.
* `LieSuperalgebraB.IsCartanSubspace g H`: `H` is an even commutative subspace that acts
  diagonally and is its own centraliser.
* `LieSuperalgebraB.coweight B H α`, `LieSuperalgebraB.weightForm B H α β`: the vector of `H`
  that represents the linear form `α` through the form `B`, and the induced pairing of linear
  forms on `H`.
* `LieSuperalgebraB.lieSpan g S`: the smallest subspace that contains `S` and is stable under
  the brackets with the elements of `S`.
* `LieSuperalgebraB.CartanDatum g ι`: Chevalley generators `h i`, `e i`, `f i` with a matrix `A`
  and parities `p`.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]

/-- An even element acts on brackets as a derivation. -/
theorem bracket_bracket_of_mem_part_zero (g : LieSuperalgebraB K L) {x : L} (hx : x ∈ g.part 0)
    (y z : L) :
    g.bracket x (g.bracket y z) = g.bracket (g.bracket x y) z + g.bracket y (g.bracket x z) := by
  have key : ∀ (j k : ZMod 2) (y z : L), y ∈ g.part j → z ∈ g.part k →
      g.bracket x (g.bracket y z) =
        g.bracket (g.bracket x y) z + g.bracket y (g.bracket x z) := by
    intro j k y z hy hz
    have h := g.jacobi 0 j k x y z hx hy hz
    have hxy : g.bracket x y ∈ g.part j := by
      simpa using g.bracket_mem 0 j x y hx hy
    have h1 := g.bracket_skew k j z (g.bracket x y) hz hxy
    have h2 := g.bracket_skew k 0 z x hz hx
    simp only [ZMod.val_zero, mul_zero, zero_mul, pow_zero, one_smul] at h h2
    rw [h1, h2, map_neg] at h
    have h' : g.bracket x (g.bracket y z) + -g.bracket (g.bracket x y) z +
        -g.bracket y (g.bracket x z) = 0 := by
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
        rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;>
        simpa only [ZMod.val_zero, ZMod.val_one, mul_zero, mul_one, pow_zero, pow_one, one_smul,
          neg_smul, neg_neg] using h
    rw [← sub_eq_zero, ← h']
    abel
  obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := LieSuper.exists_add_part g 0 y
  obtain ⟨z₀, hz₀, z₁, hz₁, rfl⟩ := LieSuper.exists_add_part g 0 z
  simp only [map_add, LinearMap.add_apply, key _ _ _ _ hy₀ hz₀, key _ _ _ _ hy₀ hz₁,
    key _ _ _ _ hy₁ hz₀, key _ _ _ _ hy₁ hz₁]
  abel

/-- The **weight space** of a linear form `α` on a subspace `H` of a Lie superalgebra: the vectors
`v` with `[x, v] = α x • v` for every `x` in `H`. -/
def weightSpace (g : LieSuperalgebraB K L) (H : Submodule K L) (α : Module.Dual K H) :
    Submodule K L where
  carrier := {v | ∀ x : H, g.bracket (x : L) v = α x • v}
  add_mem' := fun {v w} hv hw x => by rw [map_add, hv x, hw x, smul_add]
  zero_mem' := fun x => by rw [map_zero, smul_zero]
  smul_mem' := fun c v hv x => by rw [map_smul, hv x, smul_comm]

/-- A vector `v` lies in the weight space of `α` when `[x, v] = α x • v` for every `x` in `H`. -/
theorem mem_weightSpace (g : LieSuperalgebraB K L) {H : Submodule K L} {α : Module.Dual K H}
    {v : L} : v ∈ g.weightSpace H α ↔ ∀ x : H, g.bracket (x : L) v = α x • v :=
  Iff.rfl

/-- The bracket of two weight vectors of an even subspace is a weight vector for the sum of the
weights. -/
theorem bracket_mem_weightSpace (g : LieSuperalgebraB K L) {H : Submodule K L}
    (hH : H ≤ g.part 0) {α β : Module.Dual K H} {v w : L} (hv : v ∈ g.weightSpace H α)
    (hw : w ∈ g.weightSpace H β) : g.bracket v w ∈ g.weightSpace H (α + β) := by
  intro x
  rw [g.bracket_bracket_of_mem_part_zero (hH x.2), hv x, hw x, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.add_apply, add_smul]

/-- A subspace `H` of a Lie superalgebra `g` is a **Cartan subspace** if it is even and
commutative, `g` is the sum of the weight spaces of `H`, and `H` is its own centraliser: the
weight space of the zero form is `H` itself. -/
structure IsCartanSubspace (g : LieSuperalgebraB K L) (H : Submodule K L) : Prop where
  /-- The subspace is even. -/
  le_part_zero : H ≤ g.part 0
  /-- The subspace is commutative. -/
  bracket_eq_zero : ∀ x ∈ H, ∀ y ∈ H, g.bracket x y = 0
  /-- The weight spaces span. -/
  iSup_weightSpace : ⨆ α : Module.Dual K H, g.weightSpace H α = ⊤
  /-- The centraliser of the subspace is the subspace. -/
  weightSpace_zero : g.weightSpace H 0 = H

/-- The vector of the subspace `H` that represents the linear form `α` on `H` through the
bilinear form `B`: `B (coweight B H α) x = α x` for every `x` in `H`, when such a vector exists;
zero otherwise. -/
noncomputable def coweight (B : LinearMap.BilinForm K L) (H : Submodule K L)
    (α : Module.Dual K H) : H :=
  open Classical in
  if h : ∃ t : H, ∀ x : H, B (t : L) (x : L) = α x then h.choose else 0

/-- The pairing of two linear forms on the subspace `H` induced by the form `B`: the value of
`β` on the vector that represents `α`. -/
noncomputable def weightForm (B : LinearMap.BilinForm K L) (H : Submodule K L)
    (α β : Module.Dual K H) : K :=
  β (coweight B H α)

/-- If the linear form `α` is represented by a vector of `H`, then `coweight B H α` represents it:
its pairing with `x` is `α x`. -/
theorem form_coweight (B : LinearMap.BilinForm K L) (H : Submodule K L) {α : Module.Dual K H}
    (h : ∃ t : H, ∀ x : H, B (t : L) (x : L) = α x) (x : H) :
    B (coweight B H α : L) (x : L) = α x := by
  rw [coweight, dif_pos h]
  exact h.choose_spec x

/-- The smallest subspace that contains the set `S` and is stable under the brackets with the
elements of `S`.  For a set of homogeneous elements this is the subalgebra generated by `S`. -/
def lieSpan (g : LieSuperalgebraB K L) (S : Set L) : Submodule K L :=
  sInf {N : Submodule K L | S ⊆ N ∧ ∀ x ∈ S, ∀ y ∈ N, g.bracket x y ∈ N}

/-- The set `S` is contained in `g.lieSpan S`. -/
theorem subset_lieSpan (g : LieSuperalgebraB K L) (S : Set L) : S ⊆ g.lieSpan S := fun _ hx =>
  (Submodule.mem_sInf).mpr fun _ hN => hN.1 hx

/-- The subspace `g.lieSpan S` is stable under the brackets with the elements of `S`. -/
theorem bracket_mem_lieSpan (g : LieSuperalgebraB K L) {S : Set L} {x y : L} (hx : x ∈ S)
    (hy : y ∈ g.lieSpan S) : g.bracket x y ∈ g.lieSpan S :=
  (Submodule.mem_sInf).mpr fun N hN => hN.2 x hx y ((Submodule.mem_sInf).mp hy N hN)

/-- A subspace that contains `S` and is stable under the brackets with the elements of `S` contains
`g.lieSpan S`. -/
theorem lieSpan_le (g : LieSuperalgebraB K L) {S : Set L} {N : Submodule K L} (hS : S ⊆ N)
    (hN : ∀ x ∈ S, ∀ y ∈ N, g.bracket x y ∈ N) : g.lieSpan S ≤ N :=
  sInf_le ⟨hS, hN⟩

/-- **Chevalley generators** of a Lie superalgebra `g`, indexed by `ι`: homogeneous elements
`e i`, `f i` of parity `p i` and even elements `h i = [e i, f i]` with
`[h i, e j] = A i j • e j`, `[h i, f j] = -A i j • f j` and `[e i, f j] = 0` for `i ≠ j`, the
`h i` commuting and linearly independent, the matrix `A` invertible, and the `e i`, `f i`
generating `g`. -/
structure CartanDatum (g : LieSuperalgebraB K L) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The matrix of the eigenvalues: `A i j` is the eigenvalue of `h i` on `e j`. -/
  A : Matrix ι ι K
  /-- The parities of the generators. -/
  p : ι → ZMod 2
  /-- The generators of the Cartan subspace. -/
  h : ι → L
  /-- The raising generators. -/
  e : ι → L
  /-- The lowering generators. -/
  f : ι → L
  e_mem : ∀ i, e i ∈ g.part (p i)
  f_mem : ∀ i, f i ∈ g.part (p i)
  bracket_e_f : ∀ i, g.bracket (e i) (f i) = h i
  bracket_e_f_ne : ∀ i j, i ≠ j → g.bracket (e i) (f j) = 0
  bracket_h_h : ∀ i j, g.bracket (h i) (h j) = 0
  bracket_h_e : ∀ i j, g.bracket (h i) (e j) = A i j • e j
  bracket_h_f : ∀ i j, g.bracket (h i) (f j) = -A i j • f j
  linearIndependent_h : LinearIndependent K h
  det_ne_zero : A.det ≠ 0
  lieSpan_eq_top : g.lieSpan (Set.range e ∪ Set.range f) = ⊤

/-- The matrix of the Chevalley generators is, up to a rescaling of its rows, the matrix `G`,
and their parities are `p`.  For the Gram matrix `G` of a system of simple roots this says that
the generators `e i`, `f i` are root vectors of these simple roots. -/
def CartanDatum.HasGram {g : LieSuperalgebraB K L} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : g.CartanDatum ι) (G : Matrix ι ι K) (p : ι → ZMod 2) : Prop :=
  d.p = p ∧ ∃ c : ι → K, (∀ i, c i ≠ 0) ∧ ∀ i j, d.A i j = c i * G i j

/-! ### The Gram matrices of the distinguished simple roots

With `(ε_i, ε_j) = δ_ij` and `(δ_i, δ_j) = -δ_ij`, except for `G(3)` and `F(4)`. -/

/-- The parities with one odd node, the node `k`. -/
def parityAt (r k : ℕ) : Fin r → ZMod 2 := fun i => if i.val = k then 1 else 0

/-- A symmetric tridiagonal matrix with diagonal `d` and with `o i` at the places `(i, i + 1)`
and `(i + 1, i)`. -/
def chainGram (r : ℕ) (d o : ℕ → K) : Matrix (Fin r) (Fin r) K := fun i j =>
  if i = j then d i.val else if i.val + 1 = j.val then o i.val
  else if j.val + 1 = i.val then o j.val else 0

variable (K)

/-- The Gram matrix of the simple roots `ε_1 - ε_2, …, ε_a - ε_(a+1), ε_(a+1) - δ_1,
δ_1 - δ_2, …, δ_b - δ_(b+1)` of `sl(a + 1 | b + 1)`; the node `a` is odd. -/
def gramA (a b : ℕ) : Matrix (Fin (a + b + 1)) (Fin (a + b + 1)) K :=
  chainGram (a + b + 1) (fun i => if i < a then 2 else if i = a then 0 else -2)
    (fun i => if i < a then -1 else 1)

/-- The Gram matrix of the simple roots `δ_1 - δ_2, …, δ_(n-1) - δ_n, δ_n - ε_1, ε_1 - ε_2, …,
ε_(m-1) - ε_m, ε_m` of `osp(2m + 1 | 2n)`, `n ≥ 1`; for `m = 0` the last simple root is `δ_n`.
The node `n - 1` is odd. -/
def gramB (m n : ℕ) : Matrix (Fin (n + m)) (Fin (n + m)) K :=
  chainGram (n + m)
    (fun i => if i + 1 < n then -2 else if i + 1 = n then (if m = 0 then -1 else 0)
      else if i + 1 < n + m then 2 else 1)
    (fun i => if i + 1 < n then 1 else -1)

/-- The Gram matrix of the simple roots `ε - δ_1, δ_1 - δ_2, …, δ_(n-1) - δ_n, 2 δ_n` of
`osp(2 | 2n)`, `n ≥ 1`; the node `0` is odd. -/
def gramC (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  chainGram (n + 1) (fun i => if i = 0 then 0 else if i < n then -2 else -4)
    (fun i => if i + 1 < n then 1 else 2)

/-- The Gram matrix of the simple roots `δ_1 - δ_2, …, δ_(n-1) - δ_n, δ_n - ε_1, ε_1 - ε_2, …,
ε_(m-1) - ε_m, ε_(m-1) + ε_m` of `osp(2m | 2n)`, `m ≥ 2`, `n ≥ 1`: the nodes `0, …, n + m - 2`
form a chain, and the last node `n + m - 1` is joined to the node `n + m - 3`.  The node `n - 1`
is odd. -/
def gramD (m n : ℕ) : Matrix (Fin (n + m)) (Fin (n + m)) K := fun i j =>
  if i = j then (if i.val + 1 < n then -2 else if i.val + 1 = n then 0 else 2)
  else if i.val + 1 = j.val ∧ j.val + 1 < n + m then (if i.val + 1 < n then 1 else -1)
  else if j.val + 1 = i.val ∧ i.val + 1 < n + m then (if j.val + 1 < n then 1 else -1)
  else if (i.val + 3 = n + m ∧ j.val + 1 = n + m) ∨ (j.val + 3 = n + m ∧ i.val + 1 = n + m)
    then -1 else 0

/-- The Gram matrix of the simple roots `δ + ε_1, ε_2, ε_3 - ε_2` of `G(3)`, with
`(ε_i, ε_j) = 1 - 3 δ_ij` and `(δ, δ) = 2`; the node `0` is odd. -/
def gramG : Matrix (Fin 3) (Fin 3) K :=
  !![0, 1, 0; 1, -2, 3; 0, 3, -6]

/-- Twice the Gram matrix of the simple roots `(ε_1 + ε_2 + ε_3 + δ) / 2, -ε_1, ε_1 - ε_2,
ε_2 - ε_3` of `F(4)`, with `(ε_i, ε_j) = δ_ij` and `(δ, δ) = -3`; the node `0` is odd. -/
def gramF : Matrix (Fin 4) (Fin 4) K :=
  !![0, -1, 0, 0; -1, 2, -2, 0; 0, -2, 4, -2; 0, 0, -2, 4]

end LieSuperalgebraB
