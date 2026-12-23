/-
Root data of Lie superalgebras made of simplex blocks and frame blocks.
-/
import Canon.Lemmas.LieSuper.Kac.RootDatumIsotropic
import Canon.Lemmas.LieSuper.Kac.RootDatumShapes
import Canon.Lemmas.LieSuper.Kac.SmallOrbit

/-!
# Root data made of simplices and frames

Let a root datum of a Lie superalgebra have an odd root, let all its odd roots have length zero,
and let the even roots fall into mutually orthogonal blocks `Φ i`, each with a set `X i` of
vectors, such that the odd roots are the sums of one member of each `X i` and their opposites.
If every block is a pair of opposite roots (`X i` two opposite multiples of them), a simplex
(`Φ i` the differences of the vertices `X i`) or a frame with its long roots (`X i` the vectors
`±x` of an orthogonal frame and `Φ i` the vectors `±x ± x'`, `±2x`), then the roots are those of
`osp(4 | 2n)` for some `n ≥ 1`, of `D(2, 1; α)` or of `sl(n | n)` for some `n ≥ 3`.  The proof
finds three blocks, one frame and two frames with one direction, or two blocks, both simplices.

## Main statements

* `LieSuperalgebraB.SuperRootDatum.exists_isType_of_blocks`: the statement above.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

open SmallOrbit

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- A block of a root datum: the vectors of `X` have one non-zero length, `X` has at least two
members, the difference `z - y` of two members (a *move* from `y` to `z`) is in `Phi`, two
members `y ≠ z` have `(y, y) ≠ (y, z)`, and `(y, y) ≠ -(y, z)` unless `z = -y`; a vector
orthogonal to `X` is orthogonal to `Phi`. -/
structure IsBlock (B : LinearMap.BilinForm K V) (Phi X : Finset V) : Prop where
  form_self_ne_zero : ∀ y ∈ X, B y y ≠ 0
  form_self_eq : ∀ y ∈ X, ∀ z ∈ X, B z z = B y y
  exists_ne : ∀ y ∈ X, ∃ z ∈ X, z ≠ y
  sub_mem : ∀ y ∈ X, ∀ z ∈ X, z ≠ y → z - y ∈ Phi
  form_sub_ne_zero : ∀ y ∈ X, ∀ z ∈ X, z ≠ y → B y y - B y z ≠ 0
  form_add_ne_zero : ∀ y ∈ X, ∀ z ∈ X, z ≠ -y → B y y + B y z ≠ 0
  form_eq_zero : ∀ g ∈ Phi, ∀ w : V, (∀ y ∈ X, B y w = 0) → B g w = 0

section Shapes

variable {B : LinearMap.BilinForm K V} {Phi X : Finset V}

/-- A positive integer multiple of a non-zero scalar is not zero. -/
private theorem natCast_succ_mul_ne_zero [CharZero K] {a : K} (ha : a ≠ 0) (m : ℕ) :
    ((m : K) + 1) * a ≠ 0 :=
  mul_ne_zero (Nat.cast_add_one_ne_zero m) ha

/-- The opposite of a member of a block is another vector. -/
theorem IsBlock.neg_ne [CharZero K] (h : IsBlock B Phi X) {y : V} (hy : y ∈ X) : -y ≠ y := by
  intro h0
  have h1 : B (-y) y = B y y := by rw [h0]
  rw [map_neg, LinearMap.neg_apply] at h1
  refine h.form_self_ne_zero y hy ?_
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  exact mul_left_cancel₀ h2 (by rw [mul_zero]; linear_combination -h1)

/-! ### Simplices -/

/-- The pairings of the vertices of a simplex with `M + 3` vertices. -/
private theorem form_simplex [CharZero K] {M : ℕ} {x : Fin (M + 2 + 1) → V} {a : K}
    (hxx : ∀ i, B (x i) (x i) = ((M + 2 : ℕ) : K) * a)
    (hxy : ∀ i j, i ≠ j → B (x i) (x j) = -a) (i j : Fin (M + 2 + 1)) :
    B (x i) (x j) = if i = j then ((M : K) + 2) * a else -a := by
  split_ifs with hij
  · rw [hij, hxx]
    push_cast
    ring
  · exact hxy i j hij

/-- A simplex is a block. -/
theorem isBlock_of_isSimplexShape [CharZero K] (h : IsSimplexShape B Phi X) : IsBlock B Phi X := by
  obtain ⟨N, x, a, hN, ha, hinj, -, hxx, hxy, hX, hPhi⟩ := h
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hB := form_simplex hxx hxy
  have hne := natCast_succ_mul_ne_zero ha
  have hmem : ∀ i, x i ∈ X := fun i => (hX _).mpr ⟨i, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, rfl⟩ := (hX y).mp hy
    rw [hB, if_pos rfl]
    exact fun h0 => hne (M + 1) (by push_cast; linear_combination h0)
  · intro y hy z hz
    obtain ⟨i, rfl⟩ := (hX y).mp hy
    obtain ⟨j, rfl⟩ := (hX z).mp hz
    rw [hB, hB, if_pos rfl, if_pos rfl]
  · intro y hy
    obtain ⟨i, rfl⟩ := (hX y).mp hy
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
    exact ⟨x j, hmem j, fun h0 => hj (hinj h0)⟩
  · intro y hy z hz hzy
    obtain ⟨i, rfl⟩ := (hX y).mp hy
    obtain ⟨j, rfl⟩ := (hX z).mp hz
    exact (hPhi _).mpr ⟨j, i, fun h0 => hzy (by rw [h0]), rfl⟩
  · intro y hy z hz hzy
    obtain ⟨i, rfl⟩ := (hX y).mp hy
    obtain ⟨j, rfl⟩ := (hX z).mp hz
    have hij : i ≠ j := fun h0 => hzy (by rw [h0])
    rw [hB, hB, if_pos rfl, if_neg hij]
    exact fun h0 => hne (M + 2) (by push_cast; linear_combination h0)
  · intro y hy z hz hzy
    obtain ⟨i, rfl⟩ := (hX y).mp hy
    obtain ⟨j, rfl⟩ := (hX z).mp hz
    rw [hB, hB, if_pos rfl]
    split_ifs with hij
    · exact fun h0 => hne (2 * M + 3) (by push_cast; linear_combination h0)
    · exact fun h0 => hne M (by linear_combination h0)
  · intro g hg w hw
    obtain ⟨i, j, -, rfl⟩ := (hPhi g).mp hg
    rw [map_sub, LinearMap.sub_apply, hw _ (hmem i), hw _ (hmem j), sub_zero]

/-- No two vertices of a simplex are opposite. -/
theorem ne_neg_of_isSimplexShape [CharZero K] (h : IsSimplexShape B Phi X) {y z : V} (hy : y ∈ X)
    (hz : z ∈ X) : z ≠ -y := by
  obtain ⟨N, x, a, hN, ha, hinj, -, hxx, hxy, hX, hPhi⟩ := h
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hB := form_simplex hxx hxy
  have hne := natCast_succ_mul_ne_zero ha
  obtain ⟨i, rfl⟩ := (hX y).mp hy
  obtain ⟨j, rfl⟩ := (hX z).mp hz
  intro h0
  have h1 : B (x i) (x j) = -B (x i) (x i) := by rw [h0, map_neg]
  rw [hB, hB, if_pos rfl] at h1
  split_ifs at h1 with hij
  · exact hne (2 * M + 3) (by push_cast; linear_combination h1)
  · exact hne M (by linear_combination h1)

/-- The sum of two vertices of a simplex is not a root of the simplex. -/
theorem add_notMem_of_isSimplexShape [CharZero K] (h : IsSimplexShape B Phi X) {y z : V}
    (hy : y ∈ X) (hz : z ∈ X) : y + z ∉ Phi := by
  obtain ⟨N, x, a, hN, ha, hinj, -, hxx, hxy, hX, hPhi⟩ := h
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hB := form_simplex hxx hxy
  have hne := natCast_succ_mul_ne_zero ha
  obtain ⟨i, rfl⟩ := (hX y).mp hy
  obtain ⟨j, rfl⟩ := (hX z).mp hz
  intro hmem
  obtain ⟨k, l, hkl, h0⟩ := (hPhi _).mp hmem
  have h1 : B (x i + x j) (x i + x j) = B (x k - x l) (x k - x l) := by rw [h0]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hB, if_true,
    if_neg hkl, if_neg hkl.symm] at h1
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij.symm] at h1
    exact hne (2 * M + 1) (by push_cast; linear_combination h1)
  · rw [if_neg hij, if_neg (Ne.symm hij)] at h1
    exact hne 3 (by push_cast; linear_combination -h1)

/-! ### Frames -/

/-- The members of a frame block, with their signs. -/
private theorem exists_eq_smul_of_isFrame {n : ℕ} {x : Fin n → V} {a : K}
    (h : IsFrame B X x a) {y : V} (hy : y ∈ X) :
    ∃ i, ∃ s : K, (s = 1 ∨ s = -1) ∧ y = s • x i := by
  obtain ⟨i, rfl | rfl⟩ := (h.2.2.2 y).mp hy
  · exact ⟨i, 1, Or.inl rfl, (one_smul K _).symm⟩
  · exact ⟨i, -1, Or.inr rfl, (neg_one_smul K _).symm⟩

/-- The vectors `x i` of a frame and their opposites are members of the frame block. -/
private theorem smul_mem_of_isFrame {n : ℕ} {x : Fin n → V} {a : K}
    (h : IsFrame B X x a) (i : Fin n) {s : K} (hs : s = 1 ∨ s = -1) : s • x i ∈ X := by
  rcases hs with rfl | rfl
  · exact (h.2.2.2 _).mpr ⟨i, Or.inl (one_smul K _)⟩
  · exact (h.2.2.2 _).mpr ⟨i, Or.inr (neg_one_smul K _)⟩

/-- The pairing of two multiples of vectors of a frame. -/
private theorem form_smul_of_isFrame {n : ℕ} {x : Fin n → V} {a : K}
    (h : IsFrame B X x a) (i j : Fin n) (s t : K) :
    B (s • x i) (t • x j) = s * t * (if i = j then a else 0) := by
  have h0 : B (x i) (x j) = if i = j then a else 0 := by
    split_ifs with hij
    · rw [hij]
      exact h.2.1 j
    · exact h.2.2.1 i j hij
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h0]
  ring

/-- The square of a sign is one. -/
private theorem sign_mul_self {s : K} (hs : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases hs with rfl | rfl <;> ring

/-- Two signs are equal or opposite. -/
private theorem sign_eq_or {s t : K} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    t = s ∨ t = -s := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp

/-- The opposite of a sign is a sign. -/
private theorem sign_neg {s : K} (hs : s = 1 ∨ s = -1) : -s = 1 ∨ -s = -1 := by
  rcases hs with rfl | rfl <;> simp

/-- The roots `s x_i + t x_j` of a frame with the long roots. -/
private theorem smul_add_smul_mem_of_frame {n : ℕ} {x : Fin n → V}
    (hPhi : ∀ v, v ∈ Phi ↔ IsFrameRoot x v ∨ ∃ i, v = 2 • x i ∨ v = -(2 • x i)) {i j : Fin n}
    (hij : i ≠ j) {s t : K} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    s • x i + t • x j ∈ Phi := by
  refine (hPhi _).mpr (Or.inl ?_)
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact ⟨i, j, hij, Or.inl (by rw [one_smul, one_smul])⟩
  · exact ⟨i, j, hij, Or.inr (Or.inl (by rw [one_smul, neg_one_smul, sub_eq_add_neg]))⟩
  · exact ⟨j, i, hij.symm, Or.inr (Or.inl (by rw [one_smul, neg_one_smul]; abel))⟩
  · exact ⟨i, j, hij, Or.inr (Or.inr (by rw [neg_one_smul, neg_one_smul, neg_add]))⟩

/-- The roots `2 s x_i` of a frame with the long roots. -/
private theorem two_mul_smul_mem_of_frame {n : ℕ} {x : Fin n → V}
    (hPhi : ∀ v, v ∈ Phi ↔ IsFrameRoot x v ∨ ∃ i, v = 2 • x i ∨ v = -(2 • x i)) (i : Fin n)
    {s : K} (hs : s = 1 ∨ s = -1) : (2 * s) • x i ∈ Phi := by
  refine (hPhi _).mpr (Or.inr ⟨i, ?_⟩)
  rcases hs with rfl | rfl
  · exact Or.inl (by rw [mul_one, two_smul, two_nsmul])
  · exact Or.inr (by rw [mul_neg, mul_one, neg_smul, two_smul, two_nsmul])

/-- A frame with its long roots is a block. -/
theorem isBlock_of_isFrameShapeC [CharZero K] (h : IsFrameShapeC B Phi X) : IsBlock B Phi X := by
  obtain ⟨n, x, a, hfr, hPhi⟩ := h
  have ha : a ≠ 0 := hfr.1
  have h2a : a + a ≠ 0 := fun h0 => ha (by
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    exact mul_left_cancel₀ h2 (by rw [mul_zero]; linear_combination h0))
  have hrep := fun {y : V} (hy : y ∈ X) => exists_eq_smul_of_isFrame hfr hy
  have hB := form_smul_of_isFrame hfr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, s, hs, rfl⟩ := hrep hy
    rw [hB, if_pos rfl, sign_mul_self hs, one_mul]
    exact ha
  · intro y hy z hz
    obtain ⟨i, s, hs, rfl⟩ := hrep hy
    obtain ⟨j, t, ht, rfl⟩ := hrep hz
    rw [hB, hB, if_pos rfl, if_pos rfl, sign_mul_self hs, sign_mul_self ht]
  · intro y hy
    obtain ⟨i, s, hs, rfl⟩ := hrep hy
    refine ⟨(-s) • x i, smul_mem_of_isFrame hfr i (sign_neg hs), fun h0 => ?_⟩
    have h1 : B ((-s) • x i) (s • x i) = B (s • x i) (s • x i) := by rw [h0]
    rw [hB, hB, if_pos rfl, neg_mul, sign_mul_self hs] at h1
    exact h2a (by linear_combination -h1)
  · intro y hy z hz hzy
    obtain ⟨i, s, hs, rfl⟩ := hrep hy
    obtain ⟨j, t, ht, rfl⟩ := hrep hz
    by_cases hij : i = j
    · subst hij
      rcases sign_eq_or hs ht with rfl | rfl
      · exact absurd rfl hzy
      · have e : (-s) • x i - s • x i = (2 * -s) • x i := by
          rw [two_mul, add_smul, neg_smul]
          abel
        rw [e]
        exact two_mul_smul_mem_of_frame hPhi i (sign_neg hs)
    · have e : t • x j - s • x i = t • x j + (-s) • x i := by rw [neg_smul, sub_eq_add_neg]
      rw [e]
      exact smul_add_smul_mem_of_frame hPhi (Ne.symm hij) ht (sign_neg hs)
  · intro y hy z hz hzy
    obtain ⟨i, s, hs, rfl⟩ := hrep hy
    obtain ⟨j, t, ht, rfl⟩ := hrep hz
    rw [hB, hB, if_pos rfl, sign_mul_self hs, one_mul]
    by_cases hij : i = j
    · subst hij
      rcases sign_eq_or hs ht with rfl | rfl
      · exact absurd rfl hzy
      · rw [if_pos rfl, mul_neg, sign_mul_self hs]
        exact fun h0 => h2a (by linear_combination h0)
    · rw [if_neg hij, mul_zero, sub_zero]
      exact ha
  · intro y hy z hz hzy
    obtain ⟨i, s, hs, rfl⟩ := hrep hy
    obtain ⟨j, t, ht, rfl⟩ := hrep hz
    rw [hB, hB, if_pos rfl, sign_mul_self hs, one_mul]
    by_cases hij : i = j
    · subst hij
      rcases sign_eq_or hs ht with rfl | rfl
      · rw [if_pos rfl, sign_mul_self hs, one_mul]
        exact h2a
      · exact absurd (neg_smul s (x i)) hzy
    · rw [if_neg hij, mul_zero, add_zero]
      exact ha
  · intro g hg w hw
    have hxw : ∀ i, B (x i) w = 0 := fun i => hw _ ((hfr.2.2.2 _).mpr ⟨i, Or.inl rfl⟩)
    rcases (hPhi g).mp hg with ⟨i, j, -, rfl | rfl | rfl⟩ | ⟨i, rfl | rfl⟩
    · rw [map_add, LinearMap.add_apply, hxw, hxw, add_zero]
    · rw [map_sub, LinearMap.sub_apply, hxw, hxw, sub_zero]
    · rw [map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply, hxw, hxw, add_zero,
        neg_zero]
    · rw [two_nsmul, map_add, LinearMap.add_apply, hxw, add_zero]
    · rw [two_nsmul, map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply, hxw, add_zero,
        neg_zero]

/-- In a frame with its long roots, the opposite of a member is a member and its double is a
root. -/
theorem neg_mem_and_add_self_mem_of_isFrameShapeC (h : IsFrameShapeC B Phi X) {y : V}
    (hy : y ∈ X) : -y ∈ X ∧ y + y ∈ Phi := by
  obtain ⟨n, x, a, hfr, hPhi⟩ := h
  obtain ⟨i, s, hs, rfl⟩ := exists_eq_smul_of_isFrame hfr hy
  refine ⟨?_, ?_⟩
  · rw [← neg_smul]
    exact smul_mem_of_isFrame hfr i (sign_neg hs)
  · rw [← add_smul, ← two_mul]
    exact two_mul_smul_mem_of_frame hPhi i hs

/-- The members of a frame have the length of the frame. -/
private theorem form_self_of_isFrame {n : ℕ} {x : Fin n → V} {a : K} (h : IsFrame B X x a)
    {y : V} (hy : y ∈ X) : B y y = a := by
  obtain ⟨i, s, hs, rfl⟩ := exists_eq_smul_of_isFrame h hy
  rw [form_smul_of_isFrame h, if_pos rfl, sign_mul_self hs, one_mul]

/-- In a frame with its long roots, two members that are neither equal nor opposite are
orthogonal, and their sum is a root. -/
theorem form_eq_zero_and_add_mem_of_isFrameShapeC (h : IsFrameShapeC B Phi X) {y z : V}
    (hy : y ∈ X) (hz : z ∈ X) (hzy : z ≠ y) (hzy' : z ≠ -y) : B y z = 0 ∧ y + z ∈ Phi := by
  obtain ⟨n, x, a, hfr, hPhi⟩ := h
  obtain ⟨i, s, hs, rfl⟩ := exists_eq_smul_of_isFrame hfr hy
  obtain ⟨j, t, ht, rfl⟩ := exists_eq_smul_of_isFrame hfr hz
  have hij : i ≠ j := by
    rintro rfl
    rcases sign_eq_or hs ht with rfl | rfl
    · exact hzy rfl
    · exact hzy' (neg_smul s (x i))
  exact ⟨by rw [form_smul_of_isFrame hfr, if_neg hij, mul_zero],
    smul_add_smul_mem_of_frame hPhi hij hs ht⟩

/-- A frame with its long roots whose members are a vector `y` and its opposite has the roots
`2 y` and `-2 y`. -/
theorem mem_iff_of_isFrameShapeC (h : IsFrameShapeC B Phi X) {y : V} (hy : y ∈ X)
    (hall : ∀ z ∈ X, z = y ∨ z = -y) :
    (∀ v, v ∈ X ↔ v = y ∨ v = -y) ∧ ∀ v, v ∈ Phi ↔ v = 2 • y ∨ v = -(2 • y) := by
  have hneg := (neg_mem_and_add_self_mem_of_isFrameShapeC h hy).1
  obtain ⟨n, x, a, hfr, hPhi⟩ := h
  obtain ⟨i₀, s, hs, rfl⟩ := exists_eq_smul_of_isFrame hfr hy
  have hi : ∀ i, i = i₀ := by
    intro i
    by_contra hne
    have h1 : B (x i) (s • x i₀) = 0 := by
      have h0 := form_smul_of_isFrame hfr i i₀ 1 s
      rwa [one_smul, if_neg hne, mul_zero] at h0
    have h2 : B (x i) (x i) = a := hfr.2.1 i
    rcases hall (x i) ((hfr.2.2.2 _).mpr ⟨i, Or.inl rfl⟩) with h0 | h0
    · rw [← h0, h2] at h1
      exact hfr.1 h1
    · have h3 : s • x i₀ = -x i := by rw [h0, neg_neg]
      rw [h3, map_neg, h2, neg_eq_zero] at h1
      exact hfr.1 h1
  refine ⟨fun v => ⟨hall v, ?_⟩, fun v => ?_⟩
  · rintro (rfl | rfl)
    · exact hy
    · exact hneg
  · rw [hPhi]
    constructor
    · rintro (⟨i, j, hij, -⟩ | ⟨i, hv⟩)
      · exact absurd ((hi i).trans (hi j).symm) hij
      · rw [hi i] at hv
        rcases hs with rfl | rfl
        · rw [one_smul]
          exact hv
        · rw [neg_one_smul, smul_neg, neg_neg]
          exact hv.symm
    · intro hv
      refine Or.inr ⟨i₀, ?_⟩
      rcases hs with rfl | rfl
      · rw [one_smul] at hv
        exact hv
      · rw [neg_one_smul, smul_neg, neg_neg] at hv
        exact hv.symm

/-- A block with two roots `±g` and two members `±c g` is a frame with one direction and its
long roots, if some vector that pairs with the members as one of them does has Cartan number
`0`, `1` or `-1` with the roots. -/
theorem isFrameShapeC_of_isRankOneShape [CharZero K] (h : IsRankOneShape K Phi X)
    (hPhi0 : ∀ g ∈ Phi, B g g ≠ 0) {y v : V} (hy : y ∈ X) (hv : ∀ u ∈ X, B v u = B y u)
    (hmin : ∀ g ∈ Phi, B v g = 0 ∨ 2 * B v g = B g g ∨ 2 * B v g = -B g g) :
    IsFrameShapeC B Phi X := by
  obtain ⟨g, c, hc, hPhi, hX⟩ := h
  have hg : g ∈ Phi := (hPhi g).mpr (Or.inl rfl)
  have hgg := hPhi0 g hg
  have hvg : B v g = B y g := by
    have h0 := hv (c • g) ((hX _).mpr (Or.inl rfl))
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
    exact mul_left_cancel₀ hc h0
  have key : ∀ t : K, B y g = t * B g g → 2 * t = 1 ∨ 2 * t = -1 ∨ t = 0 := by
    intro t ht
    have h1 := hmin g hg
    rw [hvg, ht] at h1
    rcases h1 with h0 | h0 | h0
    · exact Or.inr (Or.inr ((mul_eq_zero.mp h0).resolve_right hgg))
    · exact Or.inl (mul_right_cancel₀ hgg (by linear_combination h0))
    · exact Or.inr (Or.inl (mul_right_cancel₀ hgg (by linear_combination h0)))
  have hc2 : 2 * c = 1 ∨ 2 * c = -1 := by
    rcases (hX y).mp hy with rfl | rfl
    · rcases key c (by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]) with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr h2
      · exact absurd h2 hc
    · rcases key (-c) (by
        rw [map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          neg_mul]) with h2 | h2 | h2
      · exact Or.inr (by linear_combination -h2)
      · exact Or.inl (by linear_combination -h2)
      · exact absurd (neg_eq_zero.mp h2) hc
  have h2g : 2 • (c • g) = g ∨ 2 • (c • g) = -g := by
    have e : 2 • (c • g) = (2 * c) • g := by rw [two_nsmul, ← add_smul, ← two_mul]
    rw [e]
    rcases hc2 with h0 | h0
    · exact Or.inl (by rw [h0, one_smul])
    · exact Or.inr (by rw [h0, neg_one_smul])
  refine ⟨1, fun _ => c • g, B (c • g) (c • g), ⟨?_, fun _ => rfl,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun v => ?_⟩, fun v => ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_ne_zero hc (mul_ne_zero hc hgg)
  · rw [hX]
    exact ⟨fun hv => ⟨0, hv⟩, fun ⟨_, hv⟩ => hv⟩
  · rw [hPhi]
    constructor
    · intro hv
      refine Or.inr ⟨0, ?_⟩
      rcases h2g with h0 | h0
      · rw [h0]
        exact hv
      · rw [h0, neg_neg]
        exact hv.symm
    · rintro (⟨i, j, hij, -⟩ | ⟨_, hv⟩)
      · exact absurd (Subsingleton.elim i j) hij
      · rcases h2g with h0 | h0
        · rw [h0] at hv
          exact hv
        · rw [h0, neg_neg] at hv
          exact hv.symm

end Shapes

/-! ### Systems of blocks -/

section Sums

variable {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]

/-- A sum over a type with exactly two members. -/
private theorem sum_eq_add_of_forall {i j : ι} (hij : i ≠ j) (hall : ∀ l, l = i ∨ l = j)
    (f : ι → M) : ∑ l, f l = f i + f j := by
  classical
  have h : (Finset.univ : Finset ι) = {i, j} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall l
  rw [h, Finset.sum_pair hij]

/-- A sum over a type with exactly three members. -/
private theorem sum_eq_add_add_of_forall {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hall : ∀ l, l = i ∨ l = j ∨ l = k) (f : ι → M) : ∑ l, f l = f i + f j + f k := by
  classical
  have h : (Finset.univ : Finset ι) = {i, j, k} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall l
  rw [h, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, add_assoc]

/-- The pairing of a sum of one member of each of mutually orthogonal sets with a member of one
of the sets. -/
private theorem form_sum_eq {B : LinearMap.BilinForm K V} {X : ι → Finset V}
    (horth : ∀ i j, i ≠ j → ∀ u ∈ X i, ∀ w ∈ X j, B u w = 0) {y : ι → V}
    (hy : ∀ i, y i ∈ X i) {l : ι} {u : V} (hu : u ∈ X l) : B (∑ k, y k) u = B (y l) u := by
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_single l (fun k _ hk => horth k l hk _ (hy k) _ hu)
    fun h => absurd (Finset.mem_univ l) h

end Sums

/-- A root datum all of whose odd roots have length zero, with its even roots in mutually
orthogonal blocks `Φ i` with sets `X i` of vectors, such that the odd roots are the sums of one
member of each `X i` and their opposites. -/
structure IsBlockSystem (D : SuperRootDatum K V) {ι : Type*} [Fintype ι]
    (Φ X : ι → Finset V) : Prop where
  form_self_eq_zero : ∀ a ∈ D.odd, D.form a a = 0
  form_eq_zero : ∀ i j, i ≠ j → ∀ u ∈ X i, ∀ w ∈ X j, D.form u w = 0
  mem_even_iff : ∀ v, v ∈ D.even ↔ ∃ i, v ∈ Φ i
  mem_odd_iff : ∀ v, v ∈ D.odd ↔
    ∃ y : ι → V, (∀ i, y i ∈ X i) ∧ (v = ∑ i, y i ∨ v = -∑ i, y i)
  isBlock : ∀ i, IsBlock D.form (Φ i) (X i)

namespace IsBlockSystem

variable {D : SuperRootDatum K V} {ι : Type*} [Fintype ι] {Φ X : ι → Finset V}

/-- An even root is orthogonal to one of two given blocks. -/
theorem form_eq_zero_or_of_mem_even (S : D.IsBlockSystem Φ X) {w : V} (hw : w ∈ D.even)
    {i j : ι} (hij : i ≠ j) {u u' : V} (hu : u ∈ X i) (hu' : u' ∈ X j) :
    D.form w u = 0 ∨ D.form w u' = 0 := by
  obtain ⟨k, hk⟩ := (S.mem_even_iff _).mp hw
  by_cases hki : k = i
  · exact Or.inr ((S.isBlock k).form_eq_zero _ hk u' fun v hv =>
      S.form_eq_zero k j (hki ▸ hij) v hv _ hu')
  · exact Or.inl ((S.isBlock k).form_eq_zero _ hk u fun v hv =>
      S.form_eq_zero k i hki v hv _ hu)

/-- An even root that is not orthogonal to a block lies in it. -/
theorem mem_of_form_ne_zero (S : D.IsBlockSystem Φ X) {w : V} (hw : w ∈ D.even) {i : ι}
    {u : V} (hu : u ∈ X i) (h : D.form w u ≠ 0) : w ∈ Φ i := by
  obtain ⟨k, hk⟩ := (S.mem_even_iff _).mp hw
  by_cases hki : k = i
  · exact hki ▸ hk
  · exact absurd ((S.isBlock k).form_eq_zero _ hk u fun v hv =>
      S.form_eq_zero k i hki v hv _ hu) h

/-- The odd roots of a system of two blocks. -/
theorem mem_odd_iff_of_two (S : D.IsBlockSystem Φ X) {i j : ι} (hij : i ≠ j)
    (hall : ∀ l, l = i ∨ l = j) (v : V) :
    v ∈ D.odd ↔ ∃ p q, p ∈ X i ∧ q ∈ X j ∧ (v = p + q ∨ v = -(p + q)) := by
  classical
  rw [S.mem_odd_iff]
  constructor
  · rintro ⟨y, hy, hv⟩
    rw [sum_eq_add_of_forall hij hall] at hv
    exact ⟨y i, y j, hy i, hy j, hv⟩
  · rintro ⟨p, q, hp, hq, hv⟩
    refine ⟨fun l => if l = i then p else q, fun l => ?_, ?_⟩
    · rcases hall l with h | h
      · simp only [h, if_true]
        exact hp
      · simp only [h, if_neg hij.symm]
        exact hq
    · rw [sum_eq_add_of_forall hij hall]
      simp only [if_true, if_neg hij.symm]
      exact hv

/-- The odd roots of a system of three blocks. -/
theorem mem_odd_iff_of_three (S : D.IsBlockSystem Φ X) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hall : ∀ l, l = i ∨ l = j ∨ l = k) (v : V) :
    v ∈ D.odd ↔ ∃ p q r, p ∈ X i ∧ q ∈ X j ∧ r ∈ X k ∧
      (v = p + q + r ∨ v = -(p + q + r)) := by
  classical
  rw [S.mem_odd_iff]
  constructor
  · rintro ⟨y, hy, hv⟩
    rw [sum_eq_add_add_of_forall hij hik hjk hall] at hv
    exact ⟨y i, y j, y k, hy i, hy j, hy k, hv⟩
  · rintro ⟨p, q, r, hp, hq, hr, hv⟩
    refine ⟨fun l => if l = i then p else if l = j then q else r, fun l => ?_, ?_⟩
    · rcases hall l with h | h | h
      · simp only [h, if_true]
        exact hp
      · simp only [h, if_neg hij.symm, if_true]
        exact hq
      · simp only [h, if_neg hik.symm, if_neg hjk.symm]
        exact hr
    · rw [sum_eq_add_add_of_forall hij hik hjk hall]
      simp only [if_true, if_neg hij.symm, if_neg hik.symm, if_neg hjk.symm]
      exact hv

section Base

variable (S : D.IsBlockSystem Φ X) {y : ι → V} (hy : ∀ i, y i ∈ X i)

include S hy

/-- The pairing of a sum of one member of each block with a member of a block. -/
theorem form_sum {l : ι} {u : V} (hu : u ∈ X l) : D.form (∑ k, y k) u = D.form (y l) u :=
  form_sum_eq S.form_eq_zero hy hu

/-- The sum of one member of each block is an odd root. -/
theorem sum_mem_odd : ∑ k, y k ∈ D.odd :=
  (S.mem_odd_iff _).mpr ⟨y, hy, Or.inl rfl⟩

/-- A move: one member of the sum is replaced by another member of its block. -/
theorem sum_sub_mem_odd {i : ι} {z : V} (hz : z ∈ X i) : ∑ k, y k - (y i - z) ∈ D.odd := by
  classical
  refine (S.mem_odd_iff _).mpr ⟨Function.update y i z, fun k => ?_, Or.inl ?_⟩
  · by_cases hk : k = i
    · subst hk
      rw [Function.update_self]
      exact hz
    · rw [Function.update_of_ne hk]
      exact hy k
  · rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.add_sum_erase _ y
      (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    abel

/-- The lengths of the members of the blocks add up to zero. -/
theorem sum_form_self : ∑ l, D.form (y l) (y l) = 0 := by
  have h := S.form_self_eq_zero _ (S.sum_mem_odd hy)
  rw [map_sum (D.form (∑ k, y k)) y Finset.univ] at h
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => (S.form_sum hy (hy l)).symm

/-- One block does not form a root datum. -/
theorem false_of_one {i : ι} (hall : ∀ l, l = i) : False := by
  have hq := S.sum_form_self hy
  rw [Fintype.sum_eq_single i fun l hl => absurd (hall l) hl] at hq
  exact (S.isBlock i).form_self_ne_zero _ (hy i) hq

/-- A move in one block is orthogonal to the members of every other block. -/
theorem form_move {i l : ι} {z u : V} (hz : z ∈ X i) (hu : u ∈ X l) (hl : l ≠ i) :
    D.form (y i - z) u = 0 := by
  rw [map_sub, LinearMap.sub_apply, S.form_eq_zero i l hl.symm _ (hy i) _ hu,
    S.form_eq_zero i l hl.symm _ hz _ hu, sub_zero]

/-- The length of a move from `y i` to `z` is twice its weight `(y i, y i) - (y i, z)`. -/
theorem form_move_self {i : ι} {z : V} (hz : z ∈ X i) :
    D.form (y i - z) (y i - z) = 2 * (D.form (y i) (y i) - D.form (y i) z) := by
  have h1 := (S.isBlock i).form_self_eq (y i) (hy i) z hz
  simp only [map_sub, LinearMap.sub_apply, D.form_symm z (y i), h1]
  ring

/-- The pair rule for two moves in different blocks: their weights are opposite, or the sum of
the two moved roots is an even root. -/
theorem pair [CharZero K] {i j : ι} (hij : i ≠ j) {z z' : V} (hz : z ∈ X i) (hzi : z ≠ y i)
    (hz' : z' ∈ X j) (hzj : z' ≠ y j) :
    D.form (y i) (y i) - D.form (y i) z + (D.form (y j) (y j) - D.form (y j) z') = 0 ∨
      (2 : K) • ∑ k, y k - (y i - z) - (y j - z') ∈ D.even := by
  have horth : D.form (y i - z) (y j - z') = 0 := by
    rw [(D.form (y i - z)).map_sub, S.form_move hy hz (hy j) hij.symm,
      S.form_move hy hz hz' hij.symm, sub_zero]
  have hsub : y i - z - (y j - z') ∉ D.even := by
    intro hev
    have h1 : D.form (y i - z - (y j - z')) (y i) = D.form (y i) (y i) - D.form (y i) z := by
      rw [map_sub, LinearMap.sub_apply, S.form_move hy hz' (hy i) hij, sub_zero, map_sub,
        LinearMap.sub_apply, D.form_symm z (y i)]
    have h2 : D.form (y i - z - (y j - z')) (y j) =
        -(D.form (y j) (y j) - D.form (y j) z') := by
      rw [map_sub, LinearMap.sub_apply, S.form_move hy hz (hy j) hij.symm, zero_sub, map_sub,
        LinearMap.sub_apply, D.form_symm z' (y j)]
    rcases S.form_eq_zero_or_of_mem_even hev hij (hy i) (hy j) with h0 | h0
    · rw [h1] at h0
      exact (S.isBlock i).form_sub_ne_zero _ (hy i) _ hz hzi h0
    · rw [h2, neg_eq_zero] at h0
      exact (S.isBlock j).form_sub_ne_zero _ (hy j) _ hz' hzj h0
  rcases D.add_eq_zero_or_two_smul_sub_mem_even S.form_self_eq_zero (S.sum_mem_odd hy)
    (S.sum_sub_mem_odd hy hz) (S.sum_sub_mem_odd hy hz') horth hsub with h | h
  · left
    rw [S.form_move_self hy hz, S.form_move_self hy hz'] at h
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    exact mul_left_cancel₀ h2 (by rw [mul_zero]; linear_combination h)
  · exact Or.inr h

/-- The pairing of the vector `2 ∑ y - (y i - z) - (y j - z')` of the pair rule with the
member `y l` of a third block. -/
theorem form_pair_far {i j l : ι} {z z' : V} (hli : l ≠ i) (hlj : l ≠ j) (hz : z ∈ X i)
    (hz' : z' ∈ X j) :
    D.form ((2 : K) • ∑ k, y k - (y i - z) - (y j - z')) (y l) = 2 * D.form (y l) (y l) := by
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, S.form_sum hy (hy l), S.form_move hy hz (hy l) hli,
    S.form_move hy hz' (hy l) hlj, sub_zero, sub_zero, smul_eq_mul]

/-- The pairing of the vector `2 ∑ y - (y i - z) - (y j - z')` of the pair rule with the
member `y i` of the first block. -/
theorem form_pair_left {i j : ι} {z z' : V} (hij : i ≠ j) (hz' : z' ∈ X j) :
    D.form ((2 : K) • ∑ k, y k - (y i - z) - (y j - z')) (y i) =
      D.form (y i) (y i) + D.form (y i) z := by
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, S.form_sum hy (hy i), S.form_move hy hz' (hy i) hij, sub_zero,
    smul_eq_mul, map_sub, LinearMap.sub_apply, D.form_symm z (y i)]
  ring

/-- The pairing of the vector `2 ∑ y - (y i - z) - (y j - z')` of the pair rule with the
member `y j` of the second block. -/
theorem form_pair_right {i j : ι} {z z' : V} (hij : i ≠ j) (hz : z ∈ X i) :
    D.form ((2 : K) • ∑ k, y k - (y i - z) - (y j - z')) (y j) =
      D.form (y j) (y j) + D.form (y j) z' := by
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, S.form_sum hy (hy j), S.form_move hy hz (hy j) hij.symm, sub_zero,
    smul_eq_mul, map_sub, LinearMap.sub_apply, D.form_symm z' (y j)]
  ring

variable [CharZero K]

/-- Two moves in different blocks have opposite weights if there are two further blocks. -/
theorem weight_add_eq_zero_of_far {i j k l : ι} {z z' : V} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) (hkl : k ≠ l) (hz : z ∈ X i) (hzi : z ≠ y i)
    (hz' : z' ∈ X j) (hzj : z' ≠ y j) :
    D.form (y i) (y i) - D.form (y i) z + (D.form (y j) (y j) - D.form (y j) z') = 0 := by
  rcases S.pair hy hij hz hzi hz' hzj with h | h
  · exact h
  · exfalso
    rcases S.form_eq_zero_or_of_mem_even h hkl (hy k) (hy l) with h0 | h0
    · rw [S.form_pair_far hy hki hkj hz hz'] at h0
      exact mul_ne_zero two_ne_zero ((S.isBlock k).form_self_ne_zero _ (hy k)) h0
    · rw [S.form_pair_far hy hli hlj hz hz'] at h0
      exact mul_ne_zero two_ne_zero ((S.isBlock l).form_self_ne_zero _ (hy l)) h0

/-- Two moves in different blocks have opposite weights if there is a further block and the
first move is not to the opposite vector. -/
theorem weight_add_eq_zero_of_ne_neg {i j k : ι} {z z' : V} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) (hz : z ∈ X i) (hzi : z ≠ y i) (hzs : z ≠ -y i) (hz' : z' ∈ X j)
    (hzj : z' ≠ y j) :
    D.form (y i) (y i) - D.form (y i) z + (D.form (y j) (y j) - D.form (y j) z') = 0 := by
  rcases S.pair hy hij hz hzi hz' hzj with h | h
  · exact h
  · exfalso
    rcases S.form_eq_zero_or_of_mem_even h hki (hy k) (hy i) with h0 | h0
    · rw [S.form_pair_far hy hki hkj hz hz'] at h0
      exact mul_ne_zero two_ne_zero ((S.isBlock k).form_self_ne_zero _ (hy k)) h0
    · rw [S.form_pair_left hy hij hz'] at h0
      exact (S.isBlock i).form_add_ne_zero _ (hy i) _ hz hzs h0

/-- Two moves in different blocks have opposite weights if neither is to the opposite
vector. -/
theorem weight_add_eq_zero_of_ne_neg_of_ne_neg {i j : ι} {z z' : V} (hij : i ≠ j)
    (hz : z ∈ X i) (hzi : z ≠ y i) (hzs : z ≠ -y i) (hz' : z' ∈ X j) (hzj : z' ≠ y j)
    (hzs' : z' ≠ -y j) :
    D.form (y i) (y i) - D.form (y i) z + (D.form (y j) (y j) - D.form (y j) z') = 0 := by
  rcases S.pair hy hij hz hzi hz' hzj with h | h
  · exact h
  · exfalso
    rcases S.form_eq_zero_or_of_mem_even h hij (hy i) (hy j) with h0 | h0
    · rw [S.form_pair_left hy hij hz'] at h0
      exact (S.isBlock i).form_add_ne_zero _ (hy i) _ hz hzs h0
    · rw [S.form_pair_right hy hij hz] at h0
      exact (S.isBlock j).form_add_ne_zero _ (hy j) _ hz' hzs' h0

/-- There are no four blocks. -/
theorem false_of_four {i₁ i₂ i₃ i₄ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄) : False := by
  obtain ⟨z₁, hz₁, hne₁⟩ := (S.isBlock i₁).exists_ne _ (hy i₁)
  obtain ⟨z₂, hz₂, hne₂⟩ := (S.isBlock i₂).exists_ne _ (hy i₂)
  obtain ⟨z₃, hz₃, hne₃⟩ := (S.isBlock i₃).exists_ne _ (hy i₃)
  have e12 := S.weight_add_eq_zero_of_far hy h12 h13.symm h23.symm h14.symm h24.symm h34
    hz₁ hne₁ hz₂ hne₂
  have e13 := S.weight_add_eq_zero_of_far hy h13 h12.symm h23 h14.symm h34.symm h24
    hz₁ hne₁ hz₃ hne₃
  have e23 := S.weight_add_eq_zero_of_far hy h23 h12 h13 h24.symm h34.symm h14
    hz₂ hne₂ hz₃ hne₃
  exact (S.isBlock i₁).form_sub_ne_zero _ (hy i₁) _ hz₁ hne₁
    (add_self_eq_zero.mp (by linear_combination e12 + e13 - e23))

/-- Of three blocks, at most one has a move that is not to the opposite vector. -/
theorem false_of_ne_neg_of_ne_neg {i j k : ι} {z z' : V} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hz : z ∈ X i) (hzi : z ≠ y i) (hzs : z ≠ -y i) (hz' : z' ∈ X j)
    (hzj : z' ≠ y j) (hzs' : z' ≠ -y j) : False := by
  obtain ⟨z'', hz'', hzk⟩ := (S.isBlock k).exists_ne _ (hy k)
  have e1 := S.weight_add_eq_zero_of_ne_neg hy hij hik.symm hjk.symm hz hzi hzs hz' hzj
  have e2 := S.weight_add_eq_zero_of_ne_neg hy hik hij.symm hjk hz hzi hzs hz'' hzk
  have e3 := S.weight_add_eq_zero_of_ne_neg hy hjk hij hik hz' hzj hzs' hz'' hzk
  exact (S.isBlock i).form_sub_ne_zero _ (hy i) _ hz hzi
    (add_self_eq_zero.mp (by linear_combination e1 + e2 - e3))

/-- In a system of three blocks with two moves to the opposite vectors, the lengths of these
two blocks are opposite, or the double of the member of the third block is a root. -/
theorem add_eq_zero_or_add_self_mem {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hall : ∀ l, l = i ∨ l = j ∨ l = k) (hi : -y i ∈ X i) (hj : -y j ∈ X j) :
    D.form (y i) (y i) + D.form (y j) (y j) = 0 ∨ y k + y k ∈ Φ k := by
  rcases S.pair hy hij hi ((S.isBlock i).neg_ne (hy i)) hj ((S.isBlock j).neg_ne (hy j))
    with h | h
  · left
    rw [map_neg, map_neg, sub_neg_eq_add, sub_neg_eq_add] at h
    exact add_self_eq_zero.mp (by linear_combination h)
  · right
    have e : (2 : K) • ∑ l, y l - (y i - -y i) - (y j - -y j) = y k + y k := by
      rw [sum_eq_add_add_of_forall hij hik hjk hall, two_smul]
      abel
    rw [e] at h
    refine S.mem_of_form_ne_zero h (hy k) ?_
    rw [map_add, LinearMap.add_apply]
    exact fun h0 => (S.isBlock k).form_self_ne_zero _ (hy k) (add_self_eq_zero.mp h0)

/-- In a system of two blocks, if the opposite of the member of one block is in that block,
the double of the member of the other block is not a root. -/
theorem add_self_notMem_of_two {i j : ι} (hij : i ≠ j) (hall : ∀ l, l = i ∨ l = j)
    (hj : -y j ∈ X j) : y i + y i ∉ Φ i := by
  intro hmem
  have hq := S.sum_form_self hy
  rw [sum_eq_add_of_forall hij hall] at hq
  have ha := S.sum_mem_odd hy
  have hb := S.sum_sub_mem_odd hy hj
  rw [sum_eq_add_of_forall hij hall] at ha hb
  have hab : D.form (y i + y j) (y i + y j - (y j - -y j)) ≠ 0 := by
    simp only [map_add, map_sub, map_neg, LinearMap.add_apply,
      S.form_eq_zero i j hij _ (hy i) _ (hy j), S.form_eq_zero j i hij.symm _ (hy j) _ (hy i)]
    intro h0
    exact (S.isBlock i).form_self_ne_zero _ (hy i)
      (add_self_eq_zero.mp (by linear_combination h0 + hq))
  rcases D.isotropic_odd _ ha (S.form_self_eq_zero _ ha) _ hb hab with ⟨-, h1⟩ | ⟨-, h1⟩
  · refine h1 (Or.inl ((S.mem_even_iff _).mpr ⟨j, ?_⟩))
    have e : y i + y j - (y j - -y j) - (y i + y j) = -y j - y j := by abel
    rw [e]
    exact (S.isBlock j).sub_mem _ (hy j) _ hj ((S.isBlock j).neg_ne (hy j))
  · refine h1 (Or.inl ((S.mem_even_iff _).mpr ⟨i, ?_⟩))
    have e : y i + y j - (y j - -y j) + (y i + y j) = y i + y i := by abel
    rw [e]
    exact hmem

/-! ### The shapes of the blocks -/

variable (hshape : ∀ l, IsSimplexShape D.form (Φ l) (X l) ∨ IsFrameShapeC D.form (Φ l) (X l))

include hshape

/-- A block whose only members are a vector and its opposite is a frame. -/
theorem isFrameShapeC_of_forall_eq_or {i : ι} (hi : ∀ z ∈ X i, z = y i ∨ z = -y i) :
    IsFrameShapeC D.form (Φ i) (X i) := by
  rcases hshape i with hS | hC
  · obtain ⟨z, hz, hne⟩ := (S.isBlock i).exists_ne _ (hy i)
    rcases hi z hz with h | h
    · exact absurd h hne
    · exact absurd h (ne_neg_of_isSimplexShape hS (hy i) hz)
  · exact hC

/-- Three blocks, each with two opposite members only: the roots of `D(2, 1; α)`. -/
theorem isTypeDTwoOne_of_forall_eq_or {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hall : ∀ l, l = i ∨ l = j ∨ l = k) (hi : ∀ z ∈ X i, z = y i ∨ z = -y i)
    (hj : ∀ z ∈ X j, z = y j ∨ z = -y j) (hk : ∀ z ∈ X k, z = y k ∨ z = -y k) :
    D.IsTypeDTwoOne (y i) (y j) (y k) := by
  obtain ⟨hXi, hPi⟩ := mem_iff_of_isFrameShapeC
    (S.isFrameShapeC_of_forall_eq_or hy hshape hi) (hy i) hi
  obtain ⟨hXj, hPj⟩ := mem_iff_of_isFrameShapeC
    (S.isFrameShapeC_of_forall_eq_or hy hshape hj) (hy j) hj
  obtain ⟨hXk, hPk⟩ := mem_iff_of_isFrameShapeC
    (S.isFrameShapeC_of_forall_eq_or hy hshape hk) (hy k) hk
  have hsum := S.sum_form_self hy
  rw [sum_eq_add_add_of_forall hij hik hjk hall] at hsum
  refine D.isTypeDTwoOne_of_three_pairs (y i) (y j) (y k)
    (S.form_eq_zero i j hij _ (hy i) _ (hy j)) (S.form_eq_zero i k hik _ (hy i) _ (hy k))
    (S.form_eq_zero j k hjk _ (hy j) _ (hy k)) hsum (fun v => ?_) fun v => ?_
  · rw [S.mem_even_iff]
    constructor
    · rintro ⟨l, hl⟩
      rcases hall l with h | h | h <;> rw [h] at hl
      · rcases (hPi v).mp hl with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (Or.inl h0)
      · rcases (hPj v).mp hl with h0 | h0
        · exact Or.inr (Or.inr (Or.inl h0))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
      · rcases (hPk v).mp hl with h0 | h0
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0))))
    · rintro (h0 | h0 | h0 | h0 | h0 | h0)
      · exact ⟨i, (hPi v).mpr (Or.inl h0)⟩
      · exact ⟨i, (hPi v).mpr (Or.inr h0)⟩
      · exact ⟨j, (hPj v).mpr (Or.inl h0)⟩
      · exact ⟨j, (hPj v).mpr (Or.inr h0)⟩
      · exact ⟨k, (hPk v).mpr (Or.inl h0)⟩
      · exact ⟨k, (hPk v).mpr (Or.inr h0)⟩
  · rw [S.mem_odd_iff_of_three hij hik hjk hall]
    constructor
    · rintro ⟨p, q, r, hp, hq, hr, hv⟩
      exact ⟨p, q, r, (hXi p).mp hp, (hXj q).mp hq, (hXk r).mp hr, hv⟩
    · rintro ⟨p, q, r, hp, hq, hr, hv⟩
      exact ⟨p, q, r, (hXi p).mpr hp, (hXj q).mpr hq, (hXk r).mpr hr, hv⟩

/-- Three blocks of which exactly one has a move that is not to the opposite vector: the roots
of `osp(4 | 2n)`. -/
theorem exists_isTypeD_two_of_ne_neg {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hall : ∀ l, l = i ∨ l = j ∨ l = k) {z : V} (hz : z ∈ X i) (hzi : z ≠ y i)
    (hzs : z ≠ -y i) (hj : ∀ z ∈ X j, z = y j ∨ z = -y j)
    (hk : ∀ z ∈ X k, z = y k ∨ z = -y k) :
    ∃ (n : ℕ) (ε : Fin 2 → V) (δ : Fin n → V) (c : K), 0 < n ∧ D.IsTypeD 2 n ε δ c := by
  obtain ⟨hXj, hPj⟩ := mem_iff_of_isFrameShapeC
    (S.isFrameShapeC_of_forall_eq_or hy hshape hj) (hy j) hj
  obtain ⟨hXk, hPk⟩ := mem_iff_of_isFrameShapeC
    (S.isFrameShapeC_of_forall_eq_or hy hshape hk) (hy k) hk
  have hnj : -y j ∈ X j := (hXj _).mpr (Or.inr rfl)
  have hnk : -y k ∈ X k := (hXk _).mpr (Or.inr rfl)
  have e1 := S.weight_add_eq_zero_of_ne_neg hy hij hik.symm hjk.symm hz hzi hzs hnj
    ((S.isBlock j).neg_ne (hy j))
  have e2 := S.weight_add_eq_zero_of_ne_neg hy hik hij.symm hjk hz hzi hzs hnk
    ((S.isBlock k).neg_ne (hy k))
  rw [map_neg, sub_neg_eq_add] at e1 e2
  -- the double of the member of the block `i` is a root
  have h2 : y i + y i ∈ Φ i := by
    have hall' : ∀ l, l = j ∨ l = k ∨ l = i := fun l => by
      rcases hall l with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    rcases S.add_eq_zero_or_add_self_mem hy hjk hij.symm hik.symm hall' hnj hnk with h0 | h0
    · exact absurd (add_self_eq_zero.mp (by linear_combination h0 + (1 / 2 : K) * e1 -
        (1 / 2 : K) * e2)) ((S.isBlock j).form_self_ne_zero _ (hy j))
    · exact h0
  rcases hshape i with hSi | hCi
  · exact absurd h2 (add_notMem_of_isSimplexShape hSi (hy i) (hy i))
  · have hzero := (form_eq_zero_and_add_mem_of_isFrameShapeC hCi (hy i) hz hzi hzs).1
    obtain ⟨n, x, a, hfr, hPhi⟩ := hCi
    have hyi : D.form (y i) (y i) = a := form_self_of_isFrame hfr (hy i)
    have hxmem : ∀ l, x l ∈ X i := fun l => (hfr.2.2.2 _).mpr ⟨l, Or.inl rfl⟩
    obtain ⟨l₀, -⟩ := (hfr.2.2.2 _).mp (hy i)
    rw [hyi, hzero] at e1 e2
    refine ⟨n, ![y j + y k, y j - y k], x, -a, l₀.pos,
      D.isTypeD_two_of_frame x (y j) (y k) a hfr.1 hfr.2.1 hfr.2.2.1
        (by linear_combination e1) (by linear_combination e2)
        (S.form_eq_zero j k hjk _ (hy j) _ (hy k))
        (fun l => S.form_eq_zero i j hij _ (hxmem l) _ (hy j))
        (fun l => S.form_eq_zero i k hik _ (hxmem l) _ (hy k)) (fun v => ?_) fun v => ?_⟩
    · rw [S.mem_even_iff]
      constructor
      · rintro ⟨l, hl⟩
        rcases hall l with h | h | h <;> rw [h] at hl
        · rcases (hPhi v).mp hl with h0 | h0
          · exact Or.inl h0
          · exact Or.inr (Or.inl h0)
        · rcases (hPj v).mp hl with h0 | h0
          · exact Or.inr (Or.inr (Or.inl h0))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
        · rcases (hPk v).mp hl with h0 | h0
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0))))
      · rintro (h0 | h0 | h0 | h0 | h0 | h0)
        · exact ⟨i, (hPhi v).mpr (Or.inl h0)⟩
        · exact ⟨i, (hPhi v).mpr (Or.inr h0)⟩
        · exact ⟨j, (hPj v).mpr (Or.inl h0)⟩
        · exact ⟨j, (hPj v).mpr (Or.inr h0)⟩
        · exact ⟨k, (hPk v).mpr (Or.inl h0)⟩
        · exact ⟨k, (hPk v).mpr (Or.inr h0)⟩
    · rw [S.mem_odd_iff_of_three hij hik hjk hall]
      constructor
      · rintro ⟨p, q, r, hp, hq, hr, hv⟩
        exact ⟨p, q, r, (hfr.2.2.2 p).mp hp, (hXj q).mp hq, (hXk r).mp hr, hv⟩
      · rintro ⟨p, q, r, hp, hq, hr, hv⟩
        exact ⟨p, q, r, (hfr.2.2.2 p).mpr hp, (hXj q).mpr hq, (hXk r).mpr hr, hv⟩

/-- A system of three blocks has the roots of `osp(4 | 2n)` or of `D(2, 1; α)`. -/
theorem exists_isType_of_three {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hall : ∀ l, l = i ∨ l = j ∨ l = k) :
    (∃ (n : ℕ) (ε : Fin 2 → V) (δ : Fin n → V) (c : K), 0 < n ∧ D.IsTypeD 2 n ε δ c) ∨
      ∃ u w t : V, D.IsTypeDTwoOne u w t := by
  have hall₂ : ∀ l, l = j ∨ l = i ∨ l = k := fun l => by
    rcases hall l with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hall₃ : ∀ l, l = k ∨ l = i ∨ l = j := fun l => by
    rcases hall l with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  by_cases si : ∀ z ∈ X i, z = y i ∨ z = -y i
  · by_cases sj : ∀ z ∈ X j, z = y j ∨ z = -y j
    · by_cases sk : ∀ z ∈ X k, z = y k ∨ z = -y k
      · exact Or.inr ⟨_, _, _,
          S.isTypeDTwoOne_of_forall_eq_or hy hshape hij hik hjk hall si sj sk⟩
      · push Not at sk
        obtain ⟨z, hz, h1, h2⟩ := sk
        exact Or.inl (S.exists_isTypeD_two_of_ne_neg hy hshape hik.symm hjk.symm hij hall₃ hz h1
          h2 si sj)
    · push Not at sj
      obtain ⟨z, hz, h1, h2⟩ := sj
      by_cases sk : ∀ z ∈ X k, z = y k ∨ z = -y k
      · exact Or.inl
          (S.exists_isTypeD_two_of_ne_neg hy hshape hij.symm hjk hik hall₂ hz h1 h2 si sk)
      · push Not at sk
        obtain ⟨z', hz', h1', h2'⟩ := sk
        exact (S.false_of_ne_neg_of_ne_neg hy hjk hij.symm hik.symm hz h1 h2 hz' h1' h2').elim
  · push Not at si
    obtain ⟨z, hz, h1, h2⟩ := si
    by_cases sj : ∀ z ∈ X j, z = y j ∨ z = -y j
    · by_cases sk : ∀ z ∈ X k, z = y k ∨ z = -y k
      · exact Or.inl (S.exists_isTypeD_two_of_ne_neg hy hshape hij hik hjk hall hz h1 h2 sj sk)
      · push Not at sk
        obtain ⟨z', hz', h1', h2'⟩ := sk
        exact (S.false_of_ne_neg_of_ne_neg hy hik hij hjk.symm hz h1 h2 hz' h1' h2').elim
    · push Not at sj
      obtain ⟨z', hz', h1', h2'⟩ := sj
      exact (S.false_of_ne_neg_of_ne_neg hy hij hik hjk hz h1 h2 hz' h1' h2').elim

omit hshape in
/-- A simplex and a block with the opposite of its member do not form a root datum. -/
theorem false_of_simplex_of_neg_mem {i j : ι} (hij : i ≠ j) (hall : ∀ l, l = i ∨ l = j)
    (hSi : IsSimplexShape D.form (Φ i) (X i)) (hj : -y j ∈ X j) : False := by
  obtain ⟨z, hz, hzi⟩ := (S.isBlock i).exists_ne _ (hy i)
  have hzs := ne_neg_of_isSimplexShape hSi (hy i) hz
  have hq := S.sum_form_self hy
  rw [sum_eq_add_of_forall hij hall] at hq
  have e : D.form (y i) (y i) - D.form (y i) z +
      (D.form (y j) (y j) - D.form (y j) (-y j)) = 0 := by
    rcases S.pair hy hij hz hzi hj ((S.isBlock j).neg_ne (hy j)) with h | h
    · exact h
    · exfalso
      have e' : (2 : K) • ∑ l, y l - (y i - z) - (y j - -y j) = y i + z := by
        rw [sum_eq_add_of_forall hij hall, two_smul]
        abel
      rw [e'] at h
      refine add_notMem_of_isSimplexShape hSi (hy i) hz (S.mem_of_form_ne_zero h (hy i) ?_)
      rw [map_add, LinearMap.add_apply, D.form_symm z (y i)]
      exact (S.isBlock i).form_add_ne_zero _ (hy i) _ hz hzs
  rw [map_neg, sub_neg_eq_add] at e
  obtain ⟨N, x, a, hN, ha, -, -, hxx, hxy, hX, -⟩ := hSi
  obtain ⟨p, hp⟩ := (hX _).mp (hy i)
  obtain ⟨q, hq'⟩ := (hX _).mp hz
  have hpq : p ≠ q := fun h0 => hzi (by rw [hq', hp, h0])
  rw [hp, hq', hxx, hxy p q hpq] at e
  rw [hp, hxx] at hq
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  exact natCast_succ_mul_ne_zero ha M (by push_cast at e hq ⊢; linear_combination -e + 2 * hq)

omit hshape in
/-- Two simplices: the roots of `sl(n | n)`. -/
theorem exists_isTypeA_of_simplex_of_simplex {i j : ι} (hij : i ≠ j)
    (hall : ∀ l, l = i ∨ l = j) (hSi : IsSimplexShape D.form (Φ i) (X i))
    (hSj : IsSimplexShape D.form (Φ j) (X j)) :
    ∃ (n : ℕ) (ε δ : Fin (n + 1) → V) (c : K), 2 ≤ n ∧ D.IsTypeA n n ε δ c := by
  obtain ⟨z, hz, hzi⟩ := (S.isBlock i).exists_ne _ (hy i)
  obtain ⟨z', hz', hzj⟩ := (S.isBlock j).exists_ne _ (hy j)
  have e := S.weight_add_eq_zero_of_ne_neg_of_ne_neg hy hij hz hzi
    (ne_neg_of_isSimplexShape hSi (hy i) hz) hz' hzj (ne_neg_of_isSimplexShape hSj (hy j) hz')
  have hq := S.sum_form_self hy
  rw [sum_eq_add_of_forall hij hall] at hq
  obtain ⟨N, x, a, hN, ha, -, -, hxx, hxy, hX, hPhi⟩ := hSi
  obtain ⟨N', x', a', hN', ha', -, -, hxx', hxy', hX', hPhi'⟩ := hSj
  obtain ⟨p, hp⟩ := (hX _).mp (hy i)
  obtain ⟨q, hq'⟩ := (hX _).mp hz
  obtain ⟨p', hp'⟩ := (hX' _).mp (hy j)
  obtain ⟨q', hq''⟩ := (hX' _).mp hz'
  have hpq : p ≠ q := fun h0 => hzi (by rw [hq', hp, h0])
  have hpq' : p' ≠ q' := fun h0 => hzj (by rw [hq'', hp', h0])
  rw [hp, hq', hp', hq'', hxx, hxy p q hpq, hxx', hxy' p' q' hpq'] at e
  rw [hp, hp', hxx, hxx'] at hq
  have haa : a + a' = 0 := by linear_combination e - hq
  have hNN : N = N' := by
    have h0 : ((N : K) - N') * a = 0 := by linear_combination hq - (N' : K) * haa
    exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right ha))
  subst hNN
  refine ⟨N, x, fun j => -x' j, (N + 1) * a, hN, D.isTypeA_of_two_simplices x x' a a' ha haa
    hxx hxy hxx' hxy'
    (fun p q => S.form_eq_zero i j hij _ ((hX _).mpr ⟨p, rfl⟩) _ ((hX' _).mpr ⟨q, rfl⟩))
    (fun v => ?_) fun v => ?_⟩
  · rw [S.mem_even_iff]
    constructor
    · rintro ⟨l, hl⟩
      rcases hall l with h | h <;> rw [h] at hl
      · exact Or.inl ((hPhi v).mp hl)
      · exact Or.inr ((hPhi' v).mp hl)
    · rintro (h0 | h0)
      · exact ⟨i, (hPhi v).mpr h0⟩
      · exact ⟨j, (hPhi' v).mpr h0⟩
  · rw [S.mem_odd_iff_of_two hij hall]
    constructor
    · rintro ⟨p, q, hp, hq, hv⟩
      exact ⟨p, q, (hX p).mp hp, (hX' q).mp hq, hv⟩
    · rintro ⟨p, q, hp, hq, hv⟩
      exact ⟨p, q, (hX p).mpr hp, (hX' q).mpr hq, hv⟩

/-- A system of two blocks has the roots of `sl(n | n)`. -/
theorem exists_isTypeA_of_two {i j : ι} (hij : i ≠ j) (hall : ∀ l, l = i ∨ l = j) :
    ∃ (n : ℕ) (ε δ : Fin (n + 1) → V) (c : K), 2 ≤ n ∧ D.IsTypeA n n ε δ c := by
  rcases hshape i with hSi | hCi
  · rcases hshape j with hSj | hCj
    · exact S.exists_isTypeA_of_simplex_of_simplex hy hij hall hSi hSj
    · exact (S.false_of_simplex_of_neg_mem hy hij hall hSi
        (neg_mem_and_add_self_mem_of_isFrameShapeC hCj (hy j)).1).elim
  · rcases hshape j with hSj | hCj
    · exact (S.false_of_simplex_of_neg_mem hy hij.symm (fun l => (hall l).symm) hSj
        (neg_mem_and_add_self_mem_of_isFrameShapeC hCi (hy i)).1).elim
    · exact (S.add_self_notMem_of_two hy hij hall
        (neg_mem_and_add_self_mem_of_isFrameShapeC hCj (hy j)).1
        (neg_mem_and_add_self_mem_of_isFrameShapeC hCi (hy i)).2).elim

end Base

end IsBlockSystem

/-- **Root data made of simplices and frames.**  Let a root datum have an odd root, let all its
odd roots have length zero, let the even roots fall into mutually orthogonal blocks `Φ i` with
sets `X i` of vectors, the odd roots being the sums of one member of each `X i` and their
opposites, and let every block be a pair of opposite roots with a pair of opposite vectors, a
simplex, or a frame with its long roots.  Then the roots are those of `osp(4 | 2n)` for some
`n ≥ 1`, of `D(2, 1; α)`, or of `sl(n + 1 | n + 1)` for some `n ≥ 2`. -/
theorem exists_isType_of_blocks [CharZero K] (D : SuperRootDatum K V)
    (h : ∀ a ∈ D.odd, D.form a a = 0) (hodd : D.odd.Nonempty) {ι : Type*} [Fintype ι]
    (Φ X : ι → Finset V)
    (horth : ∀ i j, i ≠ j → ∀ u ∈ X i, ∀ w ∈ X j, D.form u w = 0)
    (heven : ∀ v, v ∈ D.even ↔ ∃ i, v ∈ Φ i)
    (hoddX : ∀ v, v ∈ D.odd ↔
      ∃ y : ι → V, (∀ i, y i ∈ X i) ∧ (v = ∑ i, y i ∨ v = -∑ i, y i))
    (hshape : ∀ i, IsRankOneShape K (Φ i) (X i) ∨ IsSimplexShape D.form (Φ i) (X i) ∨
      IsFrameShapeC D.form (Φ i) (X i)) :
    (∃ (n : ℕ) (ε : Fin 2 → V) (δ : Fin n → V) (c : K), 0 < n ∧ D.IsTypeD 2 n ε δ c) ∨
      (∃ u w t : V, D.IsTypeDTwoOne u w t) ∨
      ∃ (n : ℕ) (ε δ : Fin (n + 1) → V) (c : K), 2 ≤ n ∧ D.IsTypeA n n ε δ c := by
  obtain ⟨v, hv⟩ := hodd
  obtain ⟨y, hy, -⟩ := (hoddX v).mp hv
  have hv0 : ∑ i, y i ∈ D.odd := (hoddX _).mpr ⟨y, hy, Or.inl rfl⟩
  -- a block with two roots is a frame with one direction
  have hshape' : ∀ i, IsSimplexShape D.form (Φ i) (X i) ∨ IsFrameShapeC D.form (Φ i) (X i) := by
    intro i
    rcases hshape i with h1 | h1 | h1
    · exact Or.inr (isFrameShapeC_of_isRankOneShape h1
        (fun g hg => D.form_self_ne_zero g ((heven g).mpr ⟨i, hg⟩)) (hy i)
        (fun u hu => form_sum_eq horth hy hu)
        fun g hg => D.two_mul_form_eq_of_forall_isotropic h hv0 ((heven g).mpr ⟨i, hg⟩))
    · exact Or.inl h1
    · exact Or.inr h1
  have S : D.IsBlockSystem Φ X := ⟨h, horth, heven, hoddX, fun i =>
    (hshape' i).elim isBlock_of_isSimplexShape isBlock_of_isFrameShapeC⟩
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₁⟩⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty] at hv0
    exact absurd hv0 D.zero_notMem_odd
  by_cases h2 : ∀ l, l = i₁
  · exact (S.false_of_one hy h2).elim
  push Not at h2
  obtain ⟨i₂, h21⟩ := h2
  by_cases h3 : ∀ l, l = i₁ ∨ l = i₂
  · exact Or.inr (Or.inr (S.exists_isTypeA_of_two hy hshape' (Ne.symm h21) h3))
  push Not at h3
  obtain ⟨i₃, h31, h32⟩ := h3
  by_cases h4 : ∀ l, l = i₁ ∨ l = i₂ ∨ l = i₃
  · exact (S.exists_isType_of_three hy hshape' (Ne.symm h21) (Ne.symm h31) (Ne.symm h32)
      h4).imp_right Or.inl
  push Not at h4
  obtain ⟨i₄, h41, h42, h43⟩ := h4
  exact (S.false_of_four hy (Ne.symm h21) (Ne.symm h31) (Ne.symm h41) (Ne.symm h32)
    (Ne.symm h42) (Ne.symm h43)).elim

end SuperRootDatum

end LieSuperalgebraB
