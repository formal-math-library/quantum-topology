/-
Positivity of the minors of flags spreads over a polygon by the octahedron relation.
-/
import Canon.Lemmas.FockGoncharov.TriangleFrame

/-!
# Positive minors of frames around a polygon

In a field with a set closed under sums, products and inverses and missing zero, call a triangle
of frames positive when its minors lie in a fixed multiple of the set.  By the octahedron
relation a flip of a quadrilateral keeps triangles positive, so positivity spreads from the
triangles of a polygon to all triples of its vertices.  Positive vertex and edge ratios make the
triangles of a triangulation positive after a scaling of the columns.

## Main statements

* `FockGoncharov.IsPosTriple.flip`, `flip'`: the two flips.
* `FockGoncharov.IsPosWindow.merge`, `IsPosWindow.close`: the spread over a polygon.
* `FockGoncharov.exists_posTriple`, `IsPosTriple.exists_extend`: the scalings.
-/

open Matrix

namespace FockGoncharov

variable {K : Type*} [Field K] {m : ℕ}

/-- A set that contains one, misses zero and is closed under sums, products and inverses. -/
structure IsPositivePart (P : Set K) : Prop where
  one_mem : (1 : K) ∈ P
  zero_notMem : (0 : K) ∉ P
  add_mem : ∀ {x y}, x ∈ P → y ∈ P → x + y ∈ P
  mul_mem : ∀ {x y}, x ∈ P → y ∈ P → x * y ∈ P
  inv_mem : ∀ {x}, x ∈ P → x⁻¹ ∈ P

theorem IsPositivePart.ne_zero {P : Set K} (hP : IsPositivePart P) {x : K} (h : x ∈ P) : x ≠ 0 :=
  fun h0 => hP.zero_notMem (h0 ▸ h)

theorem IsPositivePart.div_mem {P : Set K} (hP : IsPositivePart P) {x y : K} (hx : x ∈ P)
    (hy : y ∈ P) : x / y ∈ P :=
  div_eq_mul_inv x y ▸ hP.mul_mem hx (hP.inv_mem hy)

/-- The minor of four frames. -/
def quadMinor (A B C D : Matrix (Fin m) (Fin m) K) (a b c d : ℕ) : K :=
  rowsDet (prefixCols A a ++ (prefixCols B b ++ (prefixCols C c ++ prefixCols D d)))

/-- The minors of three frames lie in the multiple `ε` of `P`. -/
def IsPosTriple (P : Set K) (ε : K) (A B C : Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ a b c, a + b + c = m → frameMinor ![A, B, C] a b c / ε ∈ P

theorem IsPosTriple.minor_ne_zero {P : Set K} {ε : K} {A B C : Matrix (Fin m) (Fin m) K}
    (hP : IsPositivePart P) (h : IsPosTriple P ε A B C) {a b c : ℕ} (hs : a + b + c = m) :
    frameMinor ![A, B, C] a b c ≠ 0 := fun h0 => hP.zero_notMem <| by
  have := h a b c hs
  rwa [h0, zero_div] at this

/-- **The octahedron relation.** -/
theorem quadMinor_octahedron (A B C D : Matrix (Fin m) (Fin m) K) {a b c d : ℕ}
    (h : a + b + c + d + 2 = m) (h0 : quadMinor A B C D (a + 1) (b + 1) c d ≠ 0) :
    quadMinor A B C D (a + 1) b (c + 1) d * quadMinor A B C D a (b + 1) c (d + 1) =
      quadMinor A B C D (a + 1) (b + 1) c d * quadMinor A B C D a b (c + 1) (d + 1) +
        quadMinor A B C D (a + 1) b c (d + 1) * quadMinor A B C D a (b + 1) (c + 1) d := by
  set a' := prefixCols A a
  set b' := prefixCols B b
  set c' := prefixCols C c
  set d' := prefixCols D d
  set p := colVec A a
  set q := colVec B b
  set r := colVec C c
  set w := colVec D d
  set l := a' ++ (b' ++ (c' ++ d'))
  have hl : l.length + 2 = m := by simp [l, a', b', c', d']; omega
  have sq : ∀ n : ℕ, ((-1 : K) ^ n) ^ 2 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have move : ∀ (L L' R : List (Fin m → K)) (u : Fin m → K), L.length + L'.length < m →
      rowsDet (L ++ u :: (L' ++ R)) = (-1) ^ L'.length * rowsDet (L ++ (L' ++ u :: R)) :=
    rowsDet_move
  have eD : ∀ (L : List (Fin m → K)) (x : Fin m → K),
      rowsDet (L ++ (d' ++ [x, w])) = rowsDet (L ++ (d' ++ [x]) ++ [w]) := fun L x => by simp
  have e10 : quadMinor A B C D (a + 1) (b + 1) c d =
      (-1) ^ (b + c + d) * (-1) ^ (c + d) * rowsDet (l ++ [p, q]) := by
    have h2 := move (a' ++ p :: b') (c' ++ d') [] q (by simp [a', b', c', d']; omega)
    have h1 := move a' (b' ++ (c' ++ d')) [q] p (by simp [a', b', c', d']; omega)
    simp only [List.append_assoc, List.cons_append, List.length_append, List.append_nil,
      length_prefixCols, List.nil_append, quadMinor, prefixCols_succ, a', b', c', d', p, q, l,
      Nat.add_assoc] at h1 h2 ⊢
    rw [h2, h1]
    ring
  have e13 : quadMinor A B C D (a + 1) b (c + 1) d =
      (-1) ^ (b + c + d) * (-1) ^ d * rowsDet (l ++ [p, r]) := by
    have h2 := move (a' ++ p :: (b' ++ c')) d' [] r (by simp [a', b', c', d']; omega)
    have h1 := move a' (b' ++ (c' ++ d')) [r] p (by simp [a', b', c', d']; omega)
    simp only [List.append_assoc, List.cons_append, List.length_append, List.append_nil,
      length_prefixCols, List.nil_append, quadMinor, prefixCols_succ, a', b', c', d', p, r, l,
      Nat.add_assoc] at h1 h2 ⊢
    rw [h2, h1]
    ring
  have e14 : quadMinor A B C D (a + 1) b c (d + 1) =
      (-1) ^ (b + c + d) * rowsDet (l ++ [p, w]) := by
    have h1 := move a' (b' ++ (c' ++ d')) [w] p (by simp [a', b', c', d']; omega)
    simp only [List.append_assoc, List.cons_append, List.length_append,
      length_prefixCols, List.nil_append, quadMinor, prefixCols_succ, a', b', c', d', p, w, l,
      Nat.add_assoc] at h1 ⊢
    rw [h1]
  have e23 : quadMinor A B C D a (b + 1) (c + 1) d =
      (-1) ^ (c + d) * (-1) ^ d * rowsDet (l ++ [q, r]) := by
    have h2 := move (a' ++ (b' ++ q :: c')) d' [] r (by simp [a', b', c', d']; omega)
    have h1 := move (a' ++ b') (c' ++ d') [r] q (by simp [a', b', c', d']; omega)
    simp only [List.append_assoc, List.cons_append, List.length_append, List.append_nil,
      length_prefixCols, List.nil_append, quadMinor, prefixCols_succ, a', b', c', d', q, r, l] at h1 h2 ⊢
    rw [h2, h1]
    ring
  have e24 : quadMinor A B C D a (b + 1) c (d + 1) =
      (-1) ^ (c + d) * rowsDet (l ++ [q, w]) := by
    have h1 := move (a' ++ b') (c' ++ d') [w] q (by simp [a', b', c', d']; omega)
    simp only [List.append_assoc, List.cons_append, List.length_append,
      length_prefixCols, List.nil_append, quadMinor, prefixCols_succ, a', b', c', d', q, w, l] at h1 ⊢
    rw [h1]
  have e34 : quadMinor A B C D a b (c + 1) (d + 1) = (-1) ^ d * rowsDet (l ++ [r, w]) := by
    have h1 := move (a' ++ (b' ++ c')) d' [w] r (by simp [a', b', c', d']; omega)
    simp only [List.append_assoc, List.cons_append,
      length_prefixCols, List.nil_append, quadMinor, prefixCols_succ, a', b', c', d', r, w, l] at h1 ⊢
    rw [h1]
  have hpq : rowsDet (l ++ [p, q]) ≠ 0 := fun h1 => h0 (by rw [e10, h1, mul_zero])
  have hpl := rowsDet_plucker l hl p q r w hpq
  rw [rowsDet_swap l [] r p (by omega)] at hpl
  rw [e10, e13, e14, e23, e24, e34]
  simp only [pow_add] at *
  linear_combination (-(-1 : K) ^ b * ((-1) ^ c) ^ 2 * ((-1) ^ d) ^ 3) * hpl

variable {P : Set K} {ε : K}

/-- Every minor of a quadrilateral with two positive triangles is positive. -/
theorem IsPosTriple.quad_mem (hP : IsPositivePart P) {A B C D : Matrix (Fin m) (Fin m) K}
    (h₁ : IsPosTriple P ε A B C) (h₂ : IsPosTriple P ε A C D) :
    ∀ a b c d, a + b + c + d = m → quadMinor A B C D a b c d / ε ∈ P := by
  suffices ∀ n a b c d, b + d = n → a + b + c + d = m → quadMinor A B C D a b c d / ε ∈ P from
    fun a b c d h => this _ a b c d rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c d hn hs
  match b, d with
  | 0, d =>
    have := h₂ a c d (by omega)
    simpa [quadMinor, frameMinor] using this
  | b + 1, 0 =>
    have := h₁ a (b + 1) c (by omega)
    simpa [quadMinor, frameMinor] using this
  | b + 1, d + 1 =>
    have x₁ := ih (b + 1 + d) (by omega) (a + 1) (b + 1) c d rfl (by omega)
    have x₂ := ih (b + (d + 1)) (by omega) a b (c + 1) (d + 1) rfl (by omega)
    have x₃ := ih (b + (d + 1)) (by omega) (a + 1) b c (d + 1) rfl (by omega)
    have x₄ := ih (b + 1 + d) (by omega) a (b + 1) (c + 1) d rfl (by omega)
    have x₅ := ih (b + d) (by omega) (a + 1) b (c + 1) d rfl (by omega)
    have h0 : quadMinor A B C D (a + 1) (b + 1) c d ≠ 0 := fun h0 =>
      hP.zero_notMem (by rwa [h0, zero_div] at x₁)
    have hrel := quadMinor_octahedron A B C D (show a + b + c + d + 2 = m by omega) h0
    have hx := hP.ne_zero x₅
    have key : quadMinor A B C D a (b + 1) c (d + 1) / ε =
        (quadMinor A B C D (a + 1) (b + 1) c d / ε * (quadMinor A B C D a b (c + 1) (d + 1) / ε) +
          quadMinor A B C D (a + 1) b c (d + 1) / ε *
            (quadMinor A B C D a (b + 1) (c + 1) d / ε)) /
          (quadMinor A B C D (a + 1) b (c + 1) d / ε) := by
      rw [eq_div_iff hx, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div,
        ← hrel, mul_comm]
    rw [key]
    exact hP.div_mem (hP.add_mem (hP.mul_mem x₁ x₂) (hP.mul_mem x₃ x₄)) x₅

/-- **The flip of a diagonal.** -/
theorem IsPosTriple.flip (hP : IsPositivePart P) {A B C D : Matrix (Fin m) (Fin m) K}
    (h₁ : IsPosTriple P ε A B C) (h₂ : IsPosTriple P ε A C D) :
    IsPosTriple P ε A B D ∧ IsPosTriple P ε B C D :=
  ⟨fun a b d h => by
      simpa [quadMinor, frameMinor] using h₁.quad_mem hP h₂ a b 0 d (by omega),
    fun b c d h => by
      simpa [quadMinor, frameMinor] using h₁.quad_mem hP h₂ 0 b c d (by omega)⟩

/-! ### Scalings of columns -/

/-- The frame whose leading minors are multiplied by `s`, where `s 0 = 1`. -/
def scaleCols (A : Matrix (Fin m) (Fin m) K) (s : ℕ → K) : Matrix (Fin m) (Fin m) K :=
  A * Matrix.diagonal fun r : Fin m => s (r + 1) / s r

theorem diagProd_scale {s : ℕ → K} (hs0 : s 0 = 1) (hs : ∀ r, s r ≠ 0) {a : ℕ} (ha : a ≤ m) :
    HigherTeichmuller.diagProd (Matrix.diagonal fun r : Fin m => s (r + 1) / s r) a = s a := by
  rw [HigherTeichmuller.diagProd_eq_prod _ ha]
  simp only [Matrix.diagonal_apply_eq, Fin.val_castLE]
  rw [Fin.prod_univ_eq_prod_range (fun i => s (i + 1) / s i) a]
  clear ha
  induction a with
  | zero => simp [hs0]
  | succ a ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [hs a]

theorem rowsDet_scaleCols (A : Matrix (Fin m) (Fin m) K) {s : ℕ → K} (hs0 : s 0 = 1)
    (hs : ∀ r, s r ≠ 0) (a : ℕ) (l r : List (Fin m → K)) (h : l.length + a ≤ m) :
    rowsDet (l ++ (prefixCols (scaleCols A s) a ++ r)) =
      s a * rowsDet (l ++ (prefixCols A a ++ r)) := by
  rw [scaleCols, rowsDet_prefixCols_mul _ _ (Matrix.blockTriangular_diagonal _) a l r h,
    diagProd_scale hs0 hs (by omega)]

theorem frameMinor_scaleCols (A B C : Matrix (Fin m) (Fin m) K) {s t u : ℕ → K} (hs0 : s 0 = 1)
    (hs : ∀ r, s r ≠ 0) (ht0 : t 0 = 1) (ht : ∀ r, t r ≠ 0) (hu0 : u 0 = 1) (hu : ∀ r, u r ≠ 0)
    {a b c : ℕ} (h : a + b + c = m) :
    frameMinor ![scaleCols A s, scaleCols B t, scaleCols C u] a b c =
      s a * t b * u c * frameMinor ![A, B, C] a b c := by
  simp only [frameMinor, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := rowsDet_scaleCols A hs0 hs a []
    (prefixCols (scaleCols B t) b ++ prefixCols (scaleCols C u) c) (by simp; omega)
  have h2 := rowsDet_scaleCols B ht0 ht b (prefixCols A a) (prefixCols (scaleCols C u) c)
    (by simp; omega)
  have h3 := rowsDet_scaleCols C hu0 hu c (prefixCols A a ++ prefixCols B b) [] (by simp; omega)
  simp only [List.nil_append, List.append_nil, List.append_assoc] at h1 h2 h3
  rw [h1, h2, h3]
  ring

theorem scaleCols_one (A : Matrix (Fin m) (Fin m) K) : scaleCols A (fun _ => 1) = A := by
  simp [scaleCols]

theorem frameMinor_scaleCols_last (A B C : Matrix (Fin m) (Fin m) K) {u : ℕ → K} (hu0 : u 0 = 1)
    (hu : ∀ r, u r ≠ 0) {a b c : ℕ} (h : a + b + c = m) :
    frameMinor ![A, B, scaleCols C u] a b c = u c * frameMinor ![A, B, C] a b c := by
  have := frameMinor_scaleCols A B C (s := fun _ => 1) (t := fun _ => 1) rfl
    (fun _ => one_ne_zero) rfl (fun _ => one_ne_zero) hu0 hu h
  simpa [scaleCols_one] using this

/-- The frame with the sign `(-1)^(m-1)` on each column, which follows the last one in a cyclic
order. -/
def twistFrame (A : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  scaleCols A fun r => ((-1) ^ (m - 1)) ^ r

/-- The signs by which the frames are changed when their order is reversed. -/
def reverseFrame (A : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  scaleCols A fun r => (-1) ^ r.choose 2

theorem frameMinor_twistFrame (A B C : Matrix (Fin m) (Fin m) K) {a b c : ℕ}
    (h : a + b + c = m) :
    frameMinor ![B, C, twistFrame A] b c a = frameMinor ![A, B, C] a b c := by
  rw [twistFrame, frameMinor_scaleCols_last B C A (by simp) (fun r => by simp) (by omega)]
  simp only [frameMinor, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := rowsDet_append_comm [] (prefixCols A a) (prefixCols B b ++ prefixCols C c) []
    (by simp; omega)
  simp only [List.nil_append, List.append_nil, List.append_assoc, List.length_append,
    length_prefixCols] at h1
  rw [h1, ← pow_mul]
  congr 1
  rcases a with - | a
  · simp
  obtain rfl : m = a + 1 + (b + c) := by omega
  rw [show (a + 1 + (b + c) - 1) * (a + 1) = a * (a + 1) + (a + 1) * (b + c) by
    simp only [show a + 1 + (b + c) - 1 = a + (b + c) by omega]; ring,
    pow_add, (Nat.even_mul_succ_self a).neg_one_pow, one_mul]

theorem choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ', Nat.choose_one_right, ih,
      Nat.choose_succ_succ' b, Nat.choose_one_right]
    ring

theorem frameMinor_reverseFrame (A B C : Matrix (Fin m) (Fin m) K) {a b c : ℕ}
    (h : a + b + c = m) :
    frameMinor ![reverseFrame C, reverseFrame B, reverseFrame A] c b a =
      (-1) ^ m.choose 2 * frameMinor ![A, B, C] a b c := by
  rw [reverseFrame, reverseFrame, reverseFrame, frameMinor_scaleCols C B A (by simp)
    (fun r => by simp) (by simp) (fun r => by simp) (by simp) (fun r => by simp) (by omega)]
  simp only [frameMinor, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := rowsDet_append_comm [] (prefixCols A a) (prefixCols B b ++ prefixCols C c) []
    (by simp; omega)
  have h2 := rowsDet_append_comm [] (prefixCols B b) (prefixCols C c) (prefixCols A a)
    (by simp; omega)
  simp only [List.nil_append, List.append_nil, List.append_assoc, List.length_append,
    length_prefixCols] at h1 h2
  subst h
  rw [h1, h2, choose_two_add, choose_two_add]
  simp only [pow_add, mul_add, Nat.add_mul]
  ring_nf
  simp [pow_mul']

theorem isPosTriple_twist_iff {A B C : Matrix (Fin m) (Fin m) K} :
    IsPosTriple P ε B C (twistFrame A) ↔ IsPosTriple P ε A B C :=
  ⟨fun h a b c hs => frameMinor_twistFrame A B C hs ▸ h b c a (by omega),
    fun h b c a hs => (frameMinor_twistFrame A B C (show a + b + c = m by omega)).symm ▸
      h a b c (by omega)⟩

theorem IsPosTriple.rotate {A B C : Matrix (Fin m) (Fin m) K} (h : IsPosTriple P ε A B C) :
    IsPosTriple P ε B C (twistFrame A) :=
  isPosTriple_twist_iff.2 h

theorem IsPosTriple.reverse {A B C : Matrix (Fin m) (Fin m) K} (h : IsPosTriple P ε A B C) :
    IsPosTriple P ((-1) ^ m.choose 2 * ε) (reverseFrame C) (reverseFrame B) (reverseFrame A) :=
  fun c b a hs => by
    rw [frameMinor_reverseFrame A B C (show a + b + c = m by omega),
      mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : K) ≠ 0))]
    exact h a b c (by omega)

/-- **The flip of the other diagonal.** -/
theorem IsPosTriple.flip' (hP : IsPositivePart P) {A B C D : Matrix (Fin m) (Fin m) K}
    (h₁ : IsPosTriple P ε A B D) (h₂ : IsPosTriple P ε B C D) :
    IsPosTriple P ε A B C ∧ IsPosTriple P ε A C D :=
  (IsPosTriple.flip hP h₂ h₁.rotate).imp isPosTriple_twist_iff.1 isPosTriple_twist_iff.1

/-! ### Windows -/

variable {g : ℕ → Matrix (Fin m) (Fin m) K}

/-- All triples of the vertices from `u` to `w`, in their order, are positive. -/
def IsPosWindow (P : Set K) (ε : K) (g : ℕ → Matrix (Fin m) (Fin m) K) (u w : ℕ) : Prop :=
  ∀ i j k, u ≤ i → i < j → j < k → k ≤ w → IsPosTriple P ε (g i) (g j) (g k)

theorem IsPosWindow.mono {u w u' w' : ℕ} (h : IsPosWindow P ε g u w) (hu : u ≤ u') (hw : w' ≤ w) :
    IsPosWindow P ε g u' w' := fun i j k h1 h2 h3 h4 =>
  h i j k (hu.trans h1) h2 h3 (h4.trans hw)

theorem isPosWindow_succ (u : ℕ) : IsPosWindow P ε g u (u + 1) :=
  fun i j k h1 h2 h3 h4 => by omega

/-- **Two polygons on the two sides of a triangle.** -/
theorem IsPosWindow.merge (hP : IsPositivePart P) {u v w : ℕ} (huv : u < v) (hvw : v < w)
    (h₁ : IsPosWindow P ε g u v) (h₂ : IsPosWindow P ε g v w)
    (h : IsPosTriple P ε (g u) (g v) (g w)) : IsPosWindow P ε g u w := by
  have hleft : ∀ i, u ≤ i → i < v → IsPosTriple P ε (g i) (g v) (g w) := fun i hi hiv => by
    rcases hi.eq_or_lt with rfl | hi
    · exact h
    · exact ((h₁ u i v le_rfl hi hiv le_rfl).flip hP h).2
  have hmid : ∀ i k, u ≤ i → i < v → v < k → k ≤ w → IsPosTriple P ε (g i) (g v) (g k) := by
    intro i k hi hiv hvk hkw
    rcases hkw.eq_or_lt with rfl | hkw
    · exact hleft i hi hiv
    · exact ((hleft i hi hiv).flip' hP (h₂ v k w le_rfl hvk hkw le_rfl)).1
  intro i j k hi hij hjk hk
  rcases le_or_gt k v with hkv | hvk
  · exact h₁ i j k hi hij hjk hkv
  rcases le_or_gt v i with hvi | hiv
  · exact h₂ i j k hvi hij hjk hk
  rcases lt_trichotomy j v with hjv | rfl | hvj
  · exact ((h₁ i j v hi hij hjv le_rfl).flip hP (hmid i k hi hiv hvk hk)).1
  · exact hmid i k hi hiv hvk hk
  · exact ((hmid i k hi hiv hvk hk).flip' hP (h₂ v j k le_rfl hvj hjk hk)).2

/-- **Two polygons on the two sides of an edge.** -/
theorem IsPosWindow.close (hP : IsPositivePart P) {a N : ℕ} (ha : 0 < a)
    (hg : g N = twistFrame (g 0)) (h₁ : IsPosWindow P ε g 0 a) (h₂ : IsPosWindow P ε g a N) :
    ∀ i j k, i < j → j < k → k ≤ N → k < i + N → IsPosTriple P ε (g i) (g j) (g k) := by
  have hlt : ∀ k, k < N → IsPosWindow P ε g 0 k := fun k hk => by
    rcases le_or_gt k a with hka | hak
    · exact h₁.mono le_rfl hka
    · refine h₁.merge hP ha hak (h₂.mono le_rfl hk.le) (isPosTriple_twist_iff.1 ?_)
      rw [← hg]
      exact h₂ a k N le_rfl hak hk le_rfl
  intro i j k hij hjk hkN hk
  rcases hkN.eq_or_lt with rfl | hkN
  · rw [hg]
    exact (hlt j hjk 0 i j le_rfl (by omega) hij le_rfl).rotate
  · exact hlt k hkN i j k (Nat.zero_le _) hij hjk le_rfl

/-! ### Triangles from ratios -/

/-- Three lines of positive minors and the positive vertex ratios make a triangle positive. -/
theorem isPosTriple_of_lines (hP : IsPositivePart P) (hε : ε ≠ 0)
    {U W V : Matrix (Fin m) (Fin m) K} (hg : IsGenericFrames ![U, W, V])
    (hv : ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = m →
      frameVertexRatio ![U, W, V] a b c ∈ P)
    (h0 : ∀ a b, a + b = m → frameMinor ![U, W, V] a b 0 / ε ∈ P)
    (hb : ∀ a c, a + c = m → frameMinor ![U, W, V] a 0 c / ε ∈ P)
    (h1 : ∀ a b, a + b + 1 = m → frameMinor ![U, W, V] a b 1 / ε ∈ P) :
    IsPosTriple P ε U W V := by
  intro a b c
  induction c using Nat.strong_induction_on generalizing a b with
  | _ c ihc =>
  intro hs
  match c with
  | 0 => exact h0 a b hs
  | 1 => exact h1 a b hs
  | c + 2 =>
    induction b generalizing a with
    | zero => exact hb a (c + 2) hs
    | succ b ihb =>
      have hr := hv (a + 1) (b + 1) (c + 1) (by omega) (by omega) (by omega) (by omega)
      simp only [frameVertexRatio, Nat.add_sub_cancel] at hr
      have x₁ := ihc (c + 1) (by omega) a (b + 1 + 1) (by omega)
      have x₂ := ihb (a + 1) (by omega)
      have x₃ := ihc c (by omega) (a + 1 + 1) (b + 1) (by omega)
      have x₄ := ihc (c + 1) (by omega) (a + 1 + 1) b (by omega)
      have x₅ := ihc c (by omega) (a + 1) (b + 1 + 1) (by omega)
      have n₁ := hg a (b + 1) (c + 2) (by omega)
      have n₂ := hg (a + 1 + 1) b (c + 1) (by omega)
      have n₃ := hg (a + 1) (b + 1 + 1) c (by omega)
      have n₄ := hg a (b + 1 + 1) (c + 1) (by omega)
      have n₅ := hg (a + 1) b (c + 2) (by omega)
      have n₆ := hg (a + 1 + 1) (b + 1) c (by omega)
      convert hP.div_mem (hP.mul_mem (hP.mul_mem x₁ x₂) x₃)
        (hP.mul_mem hr (hP.mul_mem x₄ x₅)) using 1
      simp only [show c + 1 + 1 = c + 2 from rfl] at *
      field_simp

/-- The edge ratio of a triangle `U, W, V` next to the triangle `U, X, W`. -/
def frameEdgeFraction (U X W V : Matrix (Fin m) (Fin m) K) (a b : ℕ) : K :=
  frameMinor ![U, W, V] a (b - 1) 1 * frameMinor ![U, X, W] (a - 1) 1 b /
    (frameMinor ![U, W, V] (a - 1) b 1 * frameMinor ![U, X, W] a 1 (b - 1))

/-- **A triangle next to a positive one.** -/
theorem IsPosTriple.exists_extend (hP : IsPositivePart P) (hε : ε ≠ 0) (hm : 0 < m)
    {U X W V : Matrix (Fin m) (Fin m) K} (h : IsPosTriple P ε U X W)
    (hg : IsGenericFrames ![U, W, V])
    (hv : ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = m →
      frameVertexRatio ![U, W, V] a b c ∈ P)
    (he : ∀ a b, 1 ≤ a → 1 ≤ b → a + b = m → frameEdgeFraction U X W V a b ∈ P) :
    ∃ s : ℕ → K, s 0 = 1 ∧ (∀ r, s r ≠ 0) ∧ IsPosTriple P ε U W (scaleCols V s) := by
  classical
  let s : ℕ → K := fun c =>
    if 1 ≤ c ∧ c ≤ m then ε / frameMinor ![U, W, V] (m - c) 0 c else 1
  have hs0 : s 0 = 1 := by simp [s]
  have hs : ∀ r, s r ≠ 0 := fun r => by
    simp only [s]
    split_ifs with hr
    · exact div_ne_zero hε (hg _ _ _ (by omega))
    · exact one_ne_zero
  have hsc := fun {a b c : ℕ} (h : a + b + c = m) =>
    frameMinor_scaleCols_last U W V hs0 hs h
  have hg' : IsGenericFrames ![U, W, scaleCols V s] := fun a b c hsum => by
    rw [hsc hsum]
    exact mul_ne_zero (hs c) (hg a b c hsum)
  refine ⟨s, hs0, hs, isPosTriple_of_lines hP hε hg' (fun a b c ha hb hc hsum => ?_)
    (fun a b hsum => ?_) (fun a c hsum => ?_) fun a b hsum => ?_⟩
  · convert hv a b c ha hb hc hsum using 1
    simp only [frameVertexRatio]
    rw [hsc (by omega), hsc (by omega), hsc (by omega), hsc (by omega), hsc (by omega),
      hsc (by omega)]
    field_simp [hs]
  · have := h a 0 b (by omega)
    simpa [frameMinor] using this
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · have := h a 0 0 (by omega)
      simpa [frameMinor] using this
    · rw [hsc (by omega)]
      simp only [s, if_pos (show 1 ≤ c ∧ c ≤ m by omega)]
      rw [show m - c = a by omega, div_mul_cancel₀ _ (hg a 0 c (by omega)), div_self hε]
      exact hP.one_mem
  · induction b generalizing a with
    | zero =>
      rw [hsc (by omega)]
      simp only [s, if_pos (show 1 ≤ 1 ∧ 1 ≤ m by omega)]
      rw [show m - 1 = a by omega, div_mul_cancel₀ _ (hg a 0 1 (by omega)), div_self hε]
      exact hP.one_mem
    | succ b ih =>
      have x₁ := ih (a + 1) (by omega)
      have hr := he (a + 1) (b + 1) (by omega) (by omega) (by omega)
      simp only [frameEdgeFraction, Nat.add_sub_cancel] at hr
      have y₁ := h a 1 (b + 1) (by omega)
      have y₂ := h (a + 1) 1 b (by omega)
      rw [hsc (by omega)] at x₁ ⊢
      have n₁ := hg a (b + 1) 1 (by omega)
      have n₂ := hg (a + 1) b 1 (by omega)
      have n₃ := h.minor_ne_zero hP (show a + 1 + (b + 1) = m by omega)
      have n₄ := h.minor_ne_zero hP (show a + 1 + 1 + b = m by omega)
      have n₅ := hs 1
      convert hP.div_mem (hP.mul_mem x₁ y₁) (hP.mul_mem hr y₂) using 1
      field_simp

/-- **A first positive triangle.** -/
theorem exists_posTriple (hP : IsPositivePart P) (hm : 0 < m)
    {U W V : Matrix (Fin m) (Fin m) K} (hg : IsGenericFrames ![U, W, V])
    (hv : ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = m →
      frameVertexRatio ![U, W, V] a b c ∈ P) :
    ∃ (δ : K) (t r u : ℕ → K), δ ≠ 0 ∧ (t 0 = 1 ∧ ∀ i, t i ≠ 0) ∧ (r 0 = 1 ∧ ∀ i, r i ≠ 0) ∧
      (u 0 = 1 ∧ ∀ i, u i ≠ 0) ∧
      IsPosTriple P δ (scaleCols U t) (scaleCols W r) (scaleCols V u) := by
  classical
  let C : ℕ → K := fun a => if a + 2 ≤ m then
    frameMinor ![U, W, V] (a + 1) (m - 1 - a) 0 * frameMinor ![U, W, V] (m - 1) 0 1 /
      frameMinor ![U, W, V] a (m - 1 - a) 1 else 1
  have hC : ∀ a, C a ≠ 0 := fun a => by
    simp only [C]
    split_ifs with ha
    · exact div_ne_zero (mul_ne_zero (hg _ _ _ (by omega)) (hg _ _ _ (by omega)))
        (hg _ _ _ (by omega))
    · exact one_ne_zero
  let T : ℕ → K := fun a => (∏ i ∈ Finset.range a, C i)⁻¹
  have hT : ∀ a, T a ≠ 0 := fun a =>
    inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hC i)
  have hTs : ∀ a, T a = T (a + 1) * C a := fun a => by
    simp only [T, Finset.prod_range_succ]
    field_simp [hC a]
  set δ := T (m - 1)
  let t : ℕ → K := fun a => if a = m then δ / frameMinor ![U, W, V] m 0 0 else T a
  have ht : ∀ a, t a ≠ 0 := fun a => by
    simp only [t]
    split_ifs
    · exact div_ne_zero (hT _) (hg _ _ _ (by omega))
    · exact hT a
  have ht0 : t 0 = 1 := by simp [t, T, hm.ne]
  let r : ℕ → K := fun b =>
    if 1 ≤ b ∧ b ≤ m then δ / (t (m - b) * frameMinor ![U, W, V] (m - b) b 0) else 1
  let u : ℕ → K := fun c =>
    if 1 ≤ c ∧ c ≤ m then δ / (t (m - c) * frameMinor ![U, W, V] (m - c) 0 c) else 1
  have hr : ∀ b, r b ≠ 0 := fun b => by
    simp only [r]
    split_ifs
    · exact div_ne_zero (hT _) (mul_ne_zero (ht _) (hg _ _ _ (by omega)))
    · exact one_ne_zero
  have hu : ∀ b, u b ≠ 0 := fun b => by
    simp only [u]
    split_ifs
    · exact div_ne_zero (hT _) (mul_ne_zero (ht _) (hg _ _ _ (by omega)))
    · exact one_ne_zero
  have hr0 : r 0 = 1 := by simp [r]
  have hu0 : u 0 = 1 := by simp [u]
  have hsc := fun {a b c : ℕ} (h : a + b + c = m) =>
    frameMinor_scaleCols U W V ht0 ht hr0 hr hu0 hu h
  have htm : ∀ a, a = m → t a * frameMinor ![U, W, V] a 0 0 = δ := fun a ha => by
    subst ha
    simp only [t, if_pos]
    exact div_mul_cancel₀ _ (hg _ _ _ (by omega))
  refine ⟨δ, t, r, u, hT _, ⟨ht0, ht⟩, ⟨hr0, hr⟩, ⟨hu0, hu⟩,
    isPosTriple_of_lines hP (hT _) (fun a b c h => ?_) (fun a b c ha hb hc h => ?_)
      (fun a b h => ?_) (fun a c h => ?_) fun a b h => ?_⟩
  · rw [hsc h]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ht a) (hr b)) (hu c)) (hg a b c h)
  · convert hv a b c ha hb hc h using 1
    simp only [frameVertexRatio]
    rw [hsc (by omega), hsc (by omega), hsc (by omega), hsc (by omega), hsc (by omega),
      hsc (by omega)]
    field_simp [ht, hr, hu]
  all_goals rw [hsc (by omega)]
  · convert hP.one_mem using 1
    rw [hu0, mul_one, div_eq_one_iff_eq (hT _)]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [hr0, mul_one]
      exact htm a (by omega)
    · simp only [r, if_pos (show 1 ≤ b ∧ b ≤ m by omega), show m - b = a by omega]
      have := hg a b 0 (by omega)
      field_simp [ht a]
      ring
  · convert hP.one_mem using 1
    rw [hr0, mul_one, div_eq_one_iff_eq (hT _)]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [hu0, mul_one]
      exact htm a (by omega)
    · simp only [u, if_pos (show 1 ≤ c ∧ c ≤ m by omega), show m - c = a by omega]
      have := hg a 0 c (by omega)
      field_simp [ht a]
      ring
  · convert hP.one_mem using 1
    rw [div_eq_one_iff_eq (hT _)]
    have h1 : t (m - 1) = δ := by simp [t, show m - 1 ≠ m by omega, δ]
    have hu1 : u 1 = 1 / frameMinor ![U, W, V] (m - 1) 0 1 := by
      simp only [u, if_pos (show 1 ≤ 1 ∧ 1 ≤ m by omega), h1]
      field_simp [hT (m - 1), δ]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [hr0, mul_one, hu1, show a = m - 1 by omega, h1]
      have := hg (m - 1) 0 1 (by omega)
      field_simp
      ring
    · have hta : t a = T (a + 1) * C a := by
        simp only [t, if_neg (show a ≠ m by omega)]
        exact hTs a
      have hta' : t (a + 1) = T (a + 1) := by simp [t, show a + 1 ≠ m by omega]
      simp only [r, if_pos (show 1 ≤ b ∧ b ≤ m by omega), show m - b = a + 1 by omega, hta,
        hta', hu1, C, if_pos (show a + 2 ≤ m by omega), show m - 1 - a = b by omega]
      have := hg (a + 1) b 0 (by omega)
      have := hg (m - 1) 0 1 (by omega)
      have := hg a b 1 (by omega)
      have := hT (a + 1)
      field_simp
      ring

end FockGoncharov
