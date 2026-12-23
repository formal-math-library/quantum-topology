/-
Extension of a Cartan matrix by a vertex joined to one vertex, and the list of Cartan matrices
of the classification up to relabelling.
-/
import Canon.Lemmas.LieAlgebra.Classification.CartanMatrixFiniteType

/-!
# Extension of a Cartan matrix by a leaf

The classification of Cartan matrices of finite type removes a vertex with one neighbour and
puts it back. This file has the operation that puts it back and the list of the results.

## Main definitions

* `CartanMatrix.extend T p b`: the matrix `T` on `Fin n` with one more vertex, the last one,
  joined to `p` only: the entry at (new, `p`) is `-1` and the entry at (`p`, new) is `b`.
* `CartanMatrix.IsDynkin`: the matrices `A n` (`1 ≤ n`), `B n` (`2 ≤ n`), `C n` (`3 ≤ n`),
  `D n` (`4 ≤ n`), `E₆`, `E₇`, `E₈`, `F₄`, `G₂`.
* `CartanMatrix.IsStandard`: a matrix that is one of these after relabelling its indices.

## Main results

* `CartanMatrix.submatrix_lastCases_eq_extend`: a matrix with a vertex joined to one vertex is
  an extension of the matrix on the other vertices.
* `CartanMatrix.IsFiniteType.extend_of_submatrix`: restricting `T` restricts its extension.
* `CartanMatrix.IsFiniteType.extend_of_le`: raising `b` preserves finite type.
-/

namespace CartanMatrix

open Matrix

variable {ι κ : Type*} {n m : ℕ}

/-- The extension of the matrix `T` on `Fin n` by one vertex, the last of `Fin (n + 1)`, joined
to the vertex `p` only: the new diagonal entry is `2`, the new row has `-1` at `p`, the new column
has `b` at `p`, and the other new entries are zero. -/
def extend (T : Matrix (Fin n) (Fin n) ℤ) (p : Fin n) (b : ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then T ⟨i, hi⟩ ⟨j, hj⟩ else if i.val = p.val then b else 0
    else if j.val < n then if j.val = p.val then -1 else 0 else 2

variable (T : Matrix (Fin n) (Fin n) ℤ) (p : Fin n) (b : ℤ)

/-- On the first `n` vertices the extension is `T`. -/
@[simp]
theorem extend_castSucc_castSucc (i j : Fin n) : extend T p b i.castSucc j.castSucc = T i j := by
  simp [extend]

/-- The entry of the extension from an old vertex `i` to the new one: `b` for `i = p`, else
`0`. -/
@[simp]
theorem extend_castSucc_last (i : Fin n) :
    extend T p b i.castSucc (Fin.last n) = if i = p then b else 0 := by
  simp [extend, Fin.ext_iff]

/-- The entry of the extension from the new vertex to an old one `j`: `-1` for `j = p`, else
`0`. -/
@[simp]
theorem extend_last_castSucc (j : Fin n) :
    extend T p b (Fin.last n) j.castSucc = if j = p then -1 else 0 := by
  simp [extend, Fin.ext_iff]

/-- The diagonal entry of the extension at the new vertex is `2`. -/
@[simp]
theorem extend_last_last : extend T p b (Fin.last n) (Fin.last n) = 2 := by
  simp [extend]

/-- A matrix `M` in which the vertex `v` is joined only to `f p`, with `M v (f p) = -1`, is on
`v` and the image of `f` the extension of its restriction along `f`. -/
theorem submatrix_lastCases_eq_extend (M : Matrix ι ι ℤ) {v : ι} (f : Fin n → ι) (p : Fin n)
    (hdiag : M v v = 2) (hp : M v (f p) = -1)
    (hv : ∀ k, k ≠ p → M v (f k) = 0 ∧ M (f k) v = 0) :
    M.submatrix (Fin.lastCases v f) (Fin.lastCases v f) =
      extend (M.submatrix f f) p (M (f p) v) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [hdiag]
    | cast j =>
      by_cases hj : j = p
      · simp [hj, hp]
      · simp [hj, (hv j hj).1]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      by_cases hi : i = p
      · simp [hi]
      · simp [hi, (hv i hi).2]
    | cast j => simp

/-- The map of `Fin (m + 1)` to `Fin (n + 1)` that is an injective map `g` on the first `m`
indices and sends the last index to the last is injective. -/
theorem lastCases_castSucc_injective {g : Fin m → Fin n} (hg : Function.Injective g) :
    Function.Injective
      (Fin.lastCases (Fin.last n) fun i => (g i).castSucc : Fin (m + 1) → Fin (n + 1)) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j => exact absurd hij (by simpa using (Fin.castSucc_lt_last (g j)).ne')
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact absurd hij (by simp)
    | cast j => simpa [hg.eq_iff] using hij

/-- The map of `Fin (m + 1)` to `Fin (n + 1)` that is a bijection `g` on the first `m` indices
and sends the last index to the last is bijective. -/
theorem lastCases_castSucc_bijective {g : Fin m → Fin n} (hg : Function.Bijective g) :
    Function.Bijective
      (Fin.lastCases (Fin.last n) fun i => (g i).castSucc : Fin (m + 1) → Fin (n + 1)) := by
  refine ⟨lastCases_castSucc_injective hg.injective, fun j => ?_⟩
  induction j using Fin.lastCases with
  | last => exact ⟨Fin.last m, by simp⟩
  | cast j =>
    obtain ⟨i, rfl⟩ := hg.surjective j
    exact ⟨i.castSucc, by simp⟩

/-- The map of `Fin (n + 1)` to itself that sends `0` to the last index and `i + 1` to `i` is
bijective. -/
theorem cases_last_castSucc_bijective (n : ℕ) :
    Function.Bijective (Fin.cases (Fin.last n) Fin.castSucc : Fin (n + 1) → Fin (n + 1)) := by
  refine Finite.injective_iff_bijective.mp fun i j hij => ?_
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact absurd hij (by simpa using (Fin.castSucc_lt_last j).ne')
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd hij (by simp)
    | succ j => simpa using hij

/-- The extension of the restriction of `T` along `g` is a restriction of the extension of `T`. -/
theorem extend_submatrix (g : Fin m → Fin n) (hg : Function.Injective g) (p : Fin m) :
    extend (T.submatrix g g) p b = (extend T (g p) b).submatrix
      (Fin.lastCases (Fin.last n) fun i => (g i).castSucc)
      (Fin.lastCases (Fin.last n) fun i => (g i).castSucc) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [hg.eq_iff]

variable {T p b}

/-- If an extension of `T` is of finite type, so is the extension of a restriction of `T` that
contains the vertex where the new vertex is attached. -/
theorem IsFiniteType.extend_of_submatrix {T' : Matrix (Fin m) (Fin m) ℤ} {g : Fin m → Fin n}
    (hg : Function.Injective g) (hT : T.submatrix g g = T') {p : Fin m}
    (h : IsFiniteType (extend T (g p) b)) : IsFiniteType (extend T' p b) := by
  rw [← hT, CartanMatrix.extend_submatrix T b g hg]
  exact h.submatrix (lastCases_castSucc_injective hg)

/-- If the extension of `T` at `p` by `b` is of finite type, so is the extension by `b'` for
`b ≤ b' ≤ -1`. -/
theorem IsFiniteType.extend_of_le {b' : ℤ} (h : IsFiniteType (extend T p b)) (hb : b ≤ b')
    (hb' : b' ≤ -1) : IsFiniteType (extend T p b') := by
  refine h.of_le (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_) fun i j => ?_
  · induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using h.diag i.castSucc
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simpa using h.nonpos _ _ hij
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [extend_castSucc_last]
        split_ifs <;> omega
      | cast j => simpa using h.nonpos _ _ hij
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact hij
      | cast j =>
        rw [extend_last_castSucc] at hij
        rw [extend_castSucc_last]
        split_ifs at hij ⊢
        omega
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [extend_castSucc_last] at hij
        rw [extend_last_castSucc]
        split_ifs at hij ⊢ <;> omega
      | cast j => simpa using h.zero_symm i.castSucc j.castSucc (by simpa using hij)
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simp
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [extend_castSucc_last]
        split_ifs <;> omega
      | cast j => simp

/-- The Cartan matrices of the classification: `A n` for `1 ≤ n`, `B n` for `2 ≤ n`, `C n` for
`3 ≤ n`, `D n` for `4 ≤ n`, and `E₆`, `E₇`, `E₈`, `F₄`, `G₂`. -/
inductive IsDynkin : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℤ → Prop
  | A (n : ℕ) (hn : 1 ≤ n) : IsDynkin (CartanMatrix.A n)
  | B (n : ℕ) (hn : 2 ≤ n) : IsDynkin (CartanMatrix.B n)
  | C (n : ℕ) (hn : 3 ≤ n) : IsDynkin (CartanMatrix.C n)
  | D (n : ℕ) (hn : 4 ≤ n) : IsDynkin (CartanMatrix.D n)
  | E₆ : IsDynkin CartanMatrix.E₆
  | E₇ : IsDynkin CartanMatrix.E₇
  | E₈ : IsDynkin CartanMatrix.E₈
  | F₄ : IsDynkin CartanMatrix.F₄
  | G₂ : IsDynkin CartanMatrix.G₂

/-- A matrix is *standard* when relabelling its indices by `Fin n` turns it into one of the
Cartan matrices of the classification. -/
def IsStandard (M : Matrix ι ι ℤ) : Prop :=
  ∃ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℤ), IsDynkin X ∧
    ∃ f : Fin n → ι, Function.Bijective f ∧ M.submatrix f f = X

/-- A matrix that a bijection of the indices turns into a Cartan matrix of the classification
is standard. -/
theorem IsDynkin.isStandard {X : Matrix (Fin n) (Fin n) ℤ} (hX : IsDynkin X) {M : Matrix ι ι ℤ}
    {f : Fin n → ι} (hf : Function.Bijective f) (h : M.submatrix f f = X) : IsStandard M :=
  ⟨n, X, hX, f, hf, h⟩

/-- A matrix equal to a Cartan matrix of the classification is standard. -/
theorem IsDynkin.isStandard_of_eq {X M : Matrix (Fin n) (Fin n) ℤ} (hX : IsDynkin X)
    (h : M = X) : IsStandard M :=
  hX.isStandard Function.bijective_id h

/-- A matrix that a bijection of the indices turns into a standard matrix is standard. -/
theorem IsStandard.of_submatrix {M : Matrix ι ι ℤ} {f : κ → ι} (hf : Function.Bijective f)
    (h : IsStandard (M.submatrix f f)) : IsStandard M := by
  obtain ⟨n, X, hX, g, hg, hgX⟩ := h
  exact ⟨n, X, hX, f ∘ g, hf.comp hg, hgX⟩

/-- If the extension of a relabelling of `T` is standard, so is the extension of `T`. -/
theorem IsStandard.extend_of_submatrix {T' : Matrix (Fin m) (Fin m) ℤ} {g : Fin m → Fin n}
    (hg : Function.Bijective g) (hT : T.submatrix g g = T') {p : Fin m}
    (h : IsStandard (extend T' p b)) : IsStandard (extend T (g p) b) := by
  rw [← hT, CartanMatrix.extend_submatrix T b g hg.injective] at h
  exact h.of_submatrix (lastCases_castSucc_bijective hg)

/-- A nonzero vector `x` with nonnegative entries and `x i * (extend T p b₀ *ᵥ x) i ≤ 0` for all
`i` shows that the extensions of `T` at `p` by `b ≤ b₀` are not of finite type. -/
theorem not_isFiniteType_extend_of_le {b₀ : ℤ} (x : Fin (n + 1) → ℤ)
    (hx : (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ ∀ i, x i * (extend T p b₀ *ᵥ x) i ≤ 0) (hb₀ : b₀ ≤ -1)
    (hb : b ≤ b₀) : ¬IsFiniteType (extend T p b) := fun h =>
  not_isFiniteType_of_forall_le x hx.1 hx.2.1 hx.2.2 (h.extend_of_le hb hb₀)

end CartanMatrix
