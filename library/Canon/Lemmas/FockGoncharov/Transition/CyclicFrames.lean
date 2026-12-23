/-
Positive frames at vertices of a polygon that follow each other cyclically, and minors as
polynomials.
-/
import Canon.Lemmas.FockGoncharov.Transition.Order

/-!
# Positive frames at chosen vertices

Positive frames around a polygon give positive frames at any three or four vertices that follow
each other cyclically, in either sense.  The minors of frames given by polynomial matrices are
polynomials.

## Main definitions and statements

* `FockGoncharov.exists_posFrames_of_cyclic`, `FockGoncharov.exists_posFrames_of_cyclicQuad`.
* `FockGoncharov.ringMinor`: the minor over a commutative ring.
-/

open Matrix

noncomputable section

namespace FockGoncharov

variable {K : Type*} [Field K] {m : ℕ} {Q : Set K}

theorem IsFrameOf.reverse {g : Matrix (Fin m) (Fin m) K} {H : Flag K m} (h : IsFrameOf g H) :
    IsFrameOf (reverseFrame g) H :=
  h.scale fun r => pow_ne_zero _ (by norm_num)

section cyclic

variable {ε : K} {N : ℕ} {g : ℕ → Matrix (Fin m) (Fin m) K} {H : ℕ → Flag K m}
  (hf : ∀ k ≤ N, IsFrameOf (g k) (H k))
  (hpos : ∀ i j k, i < j → j < k → k ≤ N → k < i + N → IsPosTriple Q ε (g i) (g j) (g k))

variable (g N) in
/-- The frames continued over a second period. -/
def periodFrame (j : ℕ) : Matrix (Fin m) (Fin m) K :=
  if j < N then g j else twistFrame (g (j - N))

include hpos in
theorem isPosTriple_periodFrame {i j k : ℕ} (hi : i < N) (hij : i < j) (hjk : j < k)
    (hk : k < i + N) :
    IsPosTriple Q ε (periodFrame N g i) (periodFrame N g j) (periodFrame N g k) := by
  simp only [periodFrame, if_pos hi]
  split_ifs with hj hk' hk'
  · exact hpos i j k hij hjk hk'.le hk
  · exact (hpos (k - N) i j (by omega) hij hj.le (by omega)).rotate
  · omega
  · exact (hpos (j - N) (k - N) i (by omega) (by omega) hi.le (by omega)).rotate.rotate

include hf in
theorem isFrameOf_periodFrame {j : ℕ} (hj : j < N) :
    IsFrameOf (periodFrame N g j) (H j) ∧ IsFrameOf (periodFrame N g (j + N)) (H j) := by
  simp only [periodFrame, if_pos hj]
  rw [if_neg (by omega), Nat.add_sub_cancel]
  exact ⟨hf j hj.le, (hf j hj.le).twist⟩

include hf hpos in
/-- **Positive frames at three vertices in cyclic order.** -/
theorem exists_posFrames_of_cyclic {a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N)
    (h : IsCyclicTriple a b c ∨ IsCyclicTriple c b a) :
    ∃ ε' A B C, IsFrameOf A (H a) ∧ IsFrameOf B (H b) ∧ IsFrameOf C (H c) ∧
      IsPosTriple Q ε' A B C := by
  have main : ∀ {a b c : ℕ}, a < N → b < N → c < N → IsCyclicTriple a b c →
      ∃ A B C, IsFrameOf A (H a) ∧ IsFrameOf B (H b) ∧ IsFrameOf C (H c) ∧
        IsPosTriple Q ε A B C := by
    intro a b c ha hb hc h
    obtain ⟨fa, fa'⟩ := isFrameOf_periodFrame hf ha
    obtain ⟨fb, fb'⟩ := isFrameOf_periodFrame hf hb
    obtain ⟨fc, fc'⟩ := isFrameOf_periodFrame hf hc
    rcases h with h | h | h
    · exact ⟨_, _, _, fa, fb, fc,
        isPosTriple_periodFrame hpos ha (by omega) (by omega) (by omega)⟩
    · exact ⟨_, _, _, fa, fb', fc',
        isPosTriple_periodFrame hpos ha (by omega) (by omega) (by omega)⟩
    · exact ⟨_, _, _, fa, fb, fc',
        isPosTriple_periodFrame hpos ha (by omega) (by omega) (by omega)⟩
  rcases h with h | h
  · exact ⟨ε, main ha hb hc h⟩
  · obtain ⟨C, B, A, hC, hB, hA, hpos'⟩ := main hc hb ha h
    exact ⟨_, _, _, _, hA.reverse, hB.reverse, hC.reverse, hpos'.reverse⟩

include hf hpos in
/-- **Positive frames at four vertices in cyclic order.** -/
theorem exists_posFrames_of_cyclicQuad {a b c d : ℕ} (ha : a < N) (hb : b < N) (hc : c < N)
    (hd : d < N) (h : IsCyclicQuad a b c d ∨ IsCyclicQuad d c b a) :
    ∃ ε' A B C D, IsFrameOf A (H a) ∧ IsFrameOf B (H b) ∧ IsFrameOf C (H c) ∧
      IsFrameOf D (H d) ∧ IsPosTriple Q ε' A B C ∧ IsPosTriple Q ε' A C D := by
  have main : ∀ {a b c d : ℕ}, a < N → b < N → c < N → d < N → IsCyclicQuad a b c d →
      ∃ A B C D, IsFrameOf A (H a) ∧ IsFrameOf B (H b) ∧ IsFrameOf C (H c) ∧
        IsFrameOf D (H d) ∧ IsPosTriple Q ε A B C ∧ IsPosTriple Q ε A C D ∧
        IsPosTriple Q ε A B D ∧ IsPosTriple Q ε B C D := by
    intro a b c d ha hb hc hd h
    obtain ⟨b', c', d', hab, hbc, hcd, hda, fb, fc, fd, hbN⟩ : ∃ b' c' d', a < b' ∧ b' < c' ∧
        c' < d' ∧ d' < a + N ∧ IsFrameOf (periodFrame N g b') (H b) ∧
        IsFrameOf (periodFrame N g c') (H c) ∧ IsFrameOf (periodFrame N g d') (H d) ∧
        (b' < N ∨ N ≤ b' ∧ IsFrameOf (periodFrame N g (b' - N)) (H b) ∧
          IsFrameOf (periodFrame N g (c' - N)) (H c) ∧
          IsFrameOf (periodFrame N g (d' - N)) (H d)) := by
      obtain ⟨fb, fb'⟩ := isFrameOf_periodFrame hf hb
      obtain ⟨fc, fc'⟩ := isFrameOf_periodFrame hf hc
      obtain ⟨fd, fd'⟩ := isFrameOf_periodFrame hf hd
      rcases h with h | h | h | h
      · exact ⟨b, c, d, by omega, by omega, by omega, by omega, fb, fc, fd, .inl hb⟩
      · exact ⟨b + N, c + N, d + N, by omega, by omega, by omega, by omega, fb', fc', fd',
          .inr ⟨by omega, by simpa using fb, by simpa using fc, by simpa using fd⟩⟩
      · exact ⟨b, c + N, d + N, by omega, by omega, by omega, by omega, fb, fc', fd', .inl hb⟩
      · exact ⟨b, c, d + N, by omega, by omega, by omega, by omega, fb, fc, fd', .inl hb⟩
    have fa := (isFrameOf_periodFrame hf ha).1
    have p := fun {j k : ℕ} (h1 : a < j) (h2 : j < k) (h3 : k < a + N) =>
      isPosTriple_periodFrame hpos ha h1 h2 h3
    refine ⟨_, _, _, _, fa, fb, fc, fd, p hab hbc (by omega), p (by omega) hcd hda,
      p hab (by omega) hda, ?_⟩
    rcases hbN with hbN | ⟨hbN, -, -, -⟩
    · exact isPosTriple_periodFrame hpos hbN hbc hcd (by omega)
    · have h3 := hpos (b' - N) (c' - N) (d' - N) (by omega) (by omega) (by omega) (by omega)
      have e : ∀ j, N ≤ j → periodFrame N g j = twistFrame (g (j - N)) := fun j hj => by
        simp only [periodFrame, if_neg (show ¬ j < N by omega)]
      rw [e b' hbN, e c' (by omega), e d' (by omega)]
      exact h3.rotate.rotate.rotate
  rcases h with h | h
  · obtain ⟨A, B, C, D, fA, fB, fC, fD, h1, h2, -, -⟩ := main ha hb hc hd h
    exact ⟨ε, A, B, C, D, fA, fB, fC, fD, h1, h2⟩
  · obtain ⟨D, C, B, A, fD, fC, fB, fA, -, -, h1, h2⟩ := main hd hc hb ha h
    exact ⟨_, _, _, _, _, fA.reverse, fB.reverse, fC.reverse, fD.reverse, h2.reverse, h1.reverse⟩

end cyclic

/-- The positive part gives positive vertex ratios. -/
theorem IsPosTriple.frameVertexRatio_mem (hQ : IsPositivePart Q) {ε : K}
    {A B C : Matrix (Fin m) (Fin m) K} (h : IsPosTriple Q ε A B C) {a b c : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hs : a + b + c = m) : frameVertexRatio ![A, B, C] a b c ∈ Q := by
  have hε : ε ≠ 0 := fun e => hQ.zero_notMem (by simpa [e] using h m 0 0 (by omega))
  have hr := hQ.div_mem
    (hQ.mul_mem (hQ.mul_mem (h (a - 1) (b + 1) c (by omega)) (h a (b - 1) (c + 1) (by omega)))
      (h (a + 1) b (c - 1) (by omega)))
    (hQ.mul_mem (hQ.mul_mem (h (a + 1) (b - 1) c (by omega)) (h a (b + 1) (c - 1) (by omega)))
      (h (a - 1) b (c + 1) (by omega)))
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    div_div_div_cancel_right₀ (mul_ne_zero (mul_ne_zero hε hε) hε)] at hr
  exact hr

/-- Two positive triangles along a diagonal give positive edge ratios. -/
theorem IsPosTriple.frameEdgeFraction_mem (hQ : IsPositivePart Q) {ε : K}
    {A B C D : Matrix (Fin m) (Fin m) K} (h : IsPosTriple Q ε A B C)
    (h' : IsPosTriple Q ε A C D) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : a + b = m) :
    frameEdgeFraction A B C D a b ∈ Q := by
  have hε : ε ≠ 0 := fun e => hQ.zero_notMem (by simpa [e] using h m 0 0 (by omega))
  have hr := hQ.div_mem (hQ.mul_mem (h' a (b - 1) 1 (by omega)) (h (a - 1) 1 b (by omega)))
    (hQ.mul_mem (h' (a - 1) b 1 (by omega)) (h a 1 (b - 1) (by omega)))
  rw [div_mul_div_comm, div_mul_div_comm, div_div_div_cancel_right₀ (mul_ne_zero hε hε)] at hr
  exact hr

/-- A triple with a positive frame is generic. -/
theorem IsPosTriple.isGenericFrames (hQ : IsPositivePart Q) {ε : K}
    {A B C : Matrix (Fin m) (Fin m) K} (h : IsPosTriple Q ε A B C) :
    IsGenericFrames ![A, B, C] := fun _ _ _ hs => h.minor_ne_zero hQ hs

/-! ### Minors over rings -/

variable {R : Type*} [CommRing R]

/-- The column `r` of a matrix over a ring, zero beyond the last one. -/
def ringCol (W : Matrix (Fin m) (Fin m) R) (r : ℕ) : Fin m → R :=
  if h : r < m then Wᵀ ⟨r, h⟩ else 0

/-- The minor of three matrices over a ring. -/
def ringMinor (W : Fin 3 → Matrix (Fin m) (Fin m) R) (a b c : ℕ) : R :=
  (Matrix.of fun i : Fin m => if (i : ℕ) < a then ringCol (W 0) i
    else if (i : ℕ) < a + b then ringCol (W 1) (i - a)
    else if (i : ℕ) < a + b + c then ringCol (W 2) (i - a - b) else 0).det

theorem map_ringMinor (φ : R →+* K) (W : Fin 3 → Matrix (Fin m) (Fin m) R) (a b c : ℕ) :
    φ (ringMinor W a b c) = frameMinor (fun i => (W i).map φ) a b c := by
  rw [ringMinor, RingHom.map_det, frameMinor, rowsDet]
  congr 1
  ext i j
  have key : ∀ (V : Matrix (Fin m) (Fin m) R) (r : ℕ),
      φ (ringCol V r j) = colVec (V.map φ) r j := fun V r => by
    simp only [ringCol, colVec]
    split_ifs <;> simp
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, rowsMatrix,
    List.getD_eq_getElem?_getD]
  split_ifs with h1 h2 h3
  · rw [key, List.getElem?_append_left (by simp; omega), prefixCols]
    simp [h1]
  · rw [key, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_left (by simp; omega), prefixCols]
    simp [show (i : ℕ) - a < b by omega, prefixCols]
  · rw [key, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    simp [show (i : ℕ) - a - b < c by omega, prefixCols]
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp

end FockGoncharov
