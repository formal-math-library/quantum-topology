import Canon.Lemmas.LawrenceKrammer.KrammerVector

/-!
# The universal property of the Lawrence–Krammer module

Let `A` be an algebra over a commutative ring `R` and let `S 0, S 1, …` be units and
`C 0, C 1, …` elements of `A` such that the first `K - 1` of them satisfy the relations that
hold, in the Lawrence–Krammer module on `K` strands, between the generators `σ_i` and the
cup–cap operators `(σ_i - 1)(σ_i + q) / q` (see `Canon.Lemmas.LawrenceKrammer.Cap`): the braid
relations, the quadratic relation `S_i² = (1 - q) S_i + q + q C_i`, and the relations
`S_i C_i = -t q² C_i`, `C_i S_{i+1} C_i = (q - 1) C_i`, `S_i S_{i+1} C_i = C_{i+1} S_i S_{i+1}`,
`C_{i+1} C_i = -t (q - 1) S_i S_{i+1} C_i`, together with the commutation of `C_i` and `S_j`
for `|i - j| ≥ 2`. Such a family is a `LawrenceKrammer.KrammerFamily`.

Let `M` be an `A`-module and `y = C_0 y₀` a vector of `M` fixed by `S_i` for all `i ≥ 2`. Then
`y` is a Krammer vector for the family `S` (`KrammerFamily.krammerVector`), so that, by
`Canon.Lemmas.LawrenceKrammer.KrammerVector`, the vectors

`w_{j,k} = S_{j-1} ⋯ S_0 S_{k-1} ⋯ S_1 y`, for `j < k < K`,

are permuted by the `S_i` according to the six formulas of the Lawrence–Krammer
representation (Bigelow, Theorem 4.1): the linear map `LawrenceKrammer.krammerMap` from the
Lawrence–Krammer module to `M` which sends the basis vector `v_{j,k}` to `w_{j,k}` intertwines
the matrix `genMatrix q t K i` with the action of `S i` (`KrammerFamily.krammerMap_mulVec`).
This is the computation of section 4 of Zinno's paper, in Bigelow's conventions.
-/

namespace LawrenceKrammer

open ArtinFamily

open scoped Matrix

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
  {M : Type*} [AddCommGroup M] [Module A M]

/-- A family of units `S i` and elements `C i` of an `R`-algebra whose members of index
`i < K - 1` satisfy the relations between the generators and the cup–cap operators of the
Lawrence–Krammer module on `K` strands with parameters `q` and `t`. -/
structure KrammerFamily (q t : R) (S : ℕ → Aˣ) (C : ℕ → A) (K : ℕ) : Prop where
  /-- The braid relations between the `S i`. -/
  rel : Rel S (K - 1)
  /-- The quadratic relation. -/
  quad : ∀ i, i + 1 < K → (S i : A) * S i = (1 - q) • (S i : A) + algebraMap R A q + q • C i
  /-- The element `S i` acts on `C i` by the scalar `-t q²`. -/
  gen_mul_cap : ∀ i, i + 1 < K → (S i : A) * C i = (-(t * q ^ 2)) • C i
  /-- The untwisting relation. -/
  cap_gen_cap : ∀ i, i + 2 < K → C i * S (i + 1) * C i = (q - 1) • C i
  /-- The element `S i * S (i + 1)` conjugates `C i` into `C (i + 1)`. -/
  slide : ∀ i, i + 2 < K → (S i : A) * S (i + 1) * C i = C (i + 1) * S i * S (i + 1)
  /-- The tangle relation. -/
  cap_cap : ∀ i, i + 2 < K → C (i + 1) * C i = (-(t * (q - 1))) • ((S i : A) * S (i + 1) * C i)
  /-- The element `C j` commutes with `S i` for `i + 2 ≤ j`. -/
  cap_comm : ∀ i j, i + 2 ≤ j → j + 1 < K → C j * (S i : A) = S i * C j
  /-- The element `C i` commutes with `S j` for `i + 2 ≤ j`. -/
  cap_comm' : ∀ i j, i + 2 ≤ j → j + 1 < K → C i * (S j : A) = S j * C i

namespace KrammerFamily

variable {q t : R} {S : ℕ → Aˣ} {C : ℕ → A} {K : ℕ} [Module R M] [IsScalarTower R A M]

/-- The quadratic relation, applied to a vector. -/
theorem gen_smul_gen_smul (h : KrammerFamily q t S C K) {i : ℕ} (hi : i + 1 < K) (x : M) :
    S i • S i • x = (1 - q) • S i • x + q • x + q • C i • x := by
  simp only [Units.smul_def]
  rw [← mul_smul, h.quad i hi, add_smul, add_smul, smul_assoc, algebraMap_smul, smul_assoc]

/-- For a Krammer family `S`, `C` acting on a module, a vector `y = C_0 y₀` fixed by `S_i` for
all `i ≥ 2` is a Krammer vector for the family `S`. -/
theorem krammerVector (h : KrammerFamily q t S C K) (y₀ : M)
    (hy : ∀ i, 2 ≤ i → i + 1 < K → S i • (C 0 • y₀) = C 0 • y₀) :
    KrammerVector q t S (C 0 • y₀) K where
  rel := h.rel
  eigen hK := by rw [Units.smul_def, ← mul_smul, h.gen_mul_cap 0 (by omega), smul_assoc]
  fix := hy
  two hK := by
    have e : C 0 • S 1 • C 0 • y₀ = (q - 1) • C 0 • y₀ := by
      rw [Units.smul_def, ← mul_smul, ← mul_smul, h.cap_gen_cap 0 (by omega), smul_assoc]
    rw [h.gen_smul_gen_smul (by omega), e, smul_smul q (q - 1),
      show q * (q - 1) = q ^ 2 - q by ring]
    abel
  four hK := by
    have e : C 1 • C 0 • y₀ = (-(t * (q - 1))) • S 0 • S 1 • C 0 • y₀ := by
      rw [← mul_smul, h.cap_cap 0 (by omega), smul_assoc, mul_smul, mul_smul, ← Units.smul_def,
        ← Units.smul_def]
    rw [h.gen_smul_gen_smul (by omega), e, smul_smul q (-(t * (q - 1))),
      show q * -(t * (q - 1)) = -((q ^ 2 - q) * t) by ring, neg_smul]
    abel

/-- **The universal property of the Lawrence–Krammer module.** For a Krammer family `S`, `C`
acting on a module and a vector `y = C_0 y₀` fixed by `S_i` for all `i ≥ 2`, the linear map
`v_{j,k} ↦ w_{j,k}` intertwines the Lawrence–Krammer matrix of the generator with index `i` and
the action of `S i`. -/
theorem krammerMap_mulVec (h : KrammerFamily q t S C K) (y₀ : M)
    (hy : ∀ i, 2 ≤ i → i + 1 < K → S i • (C 0 • y₀) = C 0 • y₀) (i : Fin (K - 1))
    (c : Pair K → R) :
    krammerMap R S (C 0 • y₀) K (genMatrix q t K i *ᵥ c) =
      S i • krammerMap R S (C 0 • y₀) K c :=
  (h.krammerVector y₀ hy).krammerMap_mulVec i c

end KrammerFamily

end LawrenceKrammer
