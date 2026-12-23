/-
The frame of a side of a triangle of flags and its dependence on the frames of the flags.
-/
import Canon.Lemmas.FockGoncharov.FrameDeterminant

/-!
# The frame of a side

Three frames `A, C, D` in generic position define a basis of linear forms: for `a + b = m - 1` the
form that vanishes on the first `a` vectors of `A` and the first `b` of `C`, with the value
`(-1)^a` on the first vector of `D`.  It is, up to a scalar, a function of the three flags, and it
commutes with changes of coordinates.

## Main definitions

* `FockGoncharov.frameRow g a b c`: the normalised form vanishing on the blocks `a, b, c`.
* `FockGoncharov.frameMatrix g`: the matrix of the forms with `c = 0`.
* `FockGoncharov.IsGenericFrames g`: all minors `Δ_{a,b,c}` are different from zero.
-/

open Matrix
open scoped MatrixGroups

namespace FockGoncharov

variable {K : Type*} [Field K] {m : ℕ}

/-- The minor `Δ_{a,b,c}` of three frames. -/
def frameMinor (g : Fin 3 → Matrix (Fin m) (Fin m) K) (a b c : ℕ) : K :=
  rowsDet (prefixCols (g 0) a ++ (prefixCols (g 1) b ++ prefixCols (g 2) c))

/-- Three frames are generic when all their minors are different from zero. -/
def IsGenericFrames (g : Fin 3 → Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ a b c, a + b + c = m → frameMinor g a b c ≠ 0

/-- The vertex ratio `X_{a,b,c}` of three frames. -/
def frameVertexRatio (g : Fin 3 → Matrix (Fin m) (Fin m) K) (a b c : ℕ) : K :=
  frameMinor g (a - 1) (b + 1) c * frameMinor g a (b - 1) (c + 1) *
      frameMinor g (a + 1) b (c - 1) /
    (frameMinor g (a + 1) (b - 1) c * frameMinor g a (b + 1) (c - 1) *
      frameMinor g (a - 1) b (c + 1))

/-- The linear form `w ↦ det [A_a, C_b, D_c, w]`. -/
def frameCovector (g : Fin 3 → Matrix (Fin m) (Fin m) K) (a b c : ℕ) : Fin m → K := fun j =>
  rowsDet (prefixCols (g 0) a ++ (prefixCols (g 1) b ++ (prefixCols (g 2) c ++ [Pi.single j 1])))

/-- The form `det [A_a, C_b, D_c, ·]` divided by `(-1)^a Δ_{a,b,c+1}`. -/
def frameRow (g : Fin 3 → Matrix (Fin m) (Fin m) K) (a b c : ℕ) : Fin m → K :=
  ((-1) ^ a / frameMinor g a b (c + 1)) • frameCovector g a b c

/-- The matrix of the basis of forms of the side from `A` to `C`. -/
def frameMatrix (g : Fin 3 → Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i => frameRow g i (m - 1 - i) 0

/-- The three frames in the next cyclic order. -/
def rotateFrames {α : Type*} (g : Fin 3 → α) : Fin 3 → α := fun i => g (i + 1)

theorem rotateFrames_zero {α : Type*} (g : Fin 3 → α) : rotateFrames g 0 = g 1 := rfl
theorem rotateFrames_one {α : Type*} (g : Fin 3 → α) : rotateFrames g 1 = g 2 := rfl
theorem rotateFrames_two {α : Type*} (g : Fin 3 → α) : rotateFrames g 2 = g 0 := rfl

variable {g : Fin 3 → Matrix (Fin m) (Fin m) K} {a b c : ℕ}

/-- The form evaluated on a vector is the determinant with that vector last. -/
theorem frameCovector_dotProduct (g : Fin 3 → Matrix (Fin m) (Fin m) K) (h : a + b + c + 1 = m)
    (w : Fin m → K) : frameCovector g a b c ⬝ᵥ w =
      rowsDet (prefixCols (g 0) a ++ (prefixCols (g 1) b ++ (prefixCols (g 2) c ++ [w]))) := by
  have hl : (prefixCols (g 0) a ++ (prefixCols (g 1) b ++ prefixCols (g 2) c)).length < m := by
    simp; omega
  have key : ∀ x, rowsDet (prefixCols (g 0) a ++ (prefixCols (g 1) b ++
      (prefixCols (g 2) c ++ [x]))) = rowsDetLinear _ [] hl x := fun x => by
    rw [rowsDetLinear_apply]
    simp
  conv_rhs => rw [key, pi_eq_sum_univ' w, map_sum]
  simp only [dotProduct, frameCovector, map_smul, smul_eq_mul, key]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem frameRow_dotProduct (g : Fin 3 → Matrix (Fin m) (Fin m) K) (h : a + b + c + 1 = m)
    (w : Fin m → K) : frameRow g a b c ⬝ᵥ w = (-1) ^ a / frameMinor g a b (c + 1) *
      rowsDet (prefixCols (g 0) a ++ (prefixCols (g 1) b ++ (prefixCols (g 2) c ++ [w]))) := by
  rw [frameRow, smul_dotProduct, frameCovector_dotProduct g h, smul_eq_mul]

/-- The rotation of the frames multiplies a minor by a sign. -/
theorem frameMinor_rotateFrames (g : Fin 3 → Matrix (Fin m) (Fin m) K) (h : a + b + c = m) :
    frameMinor (rotateFrames g) b c a = (-1) ^ (a * (b + c)) * frameMinor g a b c := by
  have h1 := rowsDet_append_comm [] (prefixCols (g 1) b ++ prefixCols (g 2) c)
    (prefixCols (g 0) a) [] (by simp; omega)
  simp only [List.nil_append, List.append_nil, List.length_append, length_prefixCols,
    List.append_assoc] at h1
  rw [frameMinor, rotateFrames_zero, rotateFrames_one, rotateFrames_two, h1, mul_comm (b + c)]
  rfl

theorem IsGenericFrames.rotate (hg : IsGenericFrames g) : IsGenericFrames (rotateFrames g) := by
  intro a b c h
  rw [frameMinor_rotateFrames g (by omega : c + a + b = m)]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hg c a b (by omega))

/-- The vertex ratio does not depend on the cyclic order. -/
theorem frameVertexRatio_rotateFrames (g : Fin 3 → Matrix (Fin m) (Fin m) K) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (h : a + b + c = m) :
    frameVertexRatio (rotateFrames g) b c a = frameVertexRatio g a b c := by
  unfold frameVertexRatio
  rw [frameMinor_rotateFrames g (by omega : a + (b - 1) + (c + 1) = m),
    frameMinor_rotateFrames g (by omega : (a + 1) + b + (c - 1) = m),
    frameMinor_rotateFrames g (by omega : (a - 1) + (b + 1) + c = m),
    frameMinor_rotateFrames g (by omega : a + (b + 1) + (c - 1) = m),
    frameMinor_rotateFrames g (by omega : (a - 1) + b + (c + 1) = m),
    frameMinor_rotateFrames g (by omega : (a + 1) + (b - 1) + c = m)]
  rw [show b - 1 + (c + 1) = b + c by omega, show b + (c - 1) = b + c - 1 by omega,
    show b + 1 + c = b + c + 1 by omega, show b + 1 + (c - 1) = b + c by omega,
    show b + (c + 1) = b + c + 1 by omega, show b - 1 + c = b + c - 1 by omega]
  have hs : ∀ n : ℕ, ((-1 : K) ^ n) ≠ 0 := fun n => pow_ne_zero _ (by norm_num)
  field_simp [hs]

/-- The frame takes the first flag to the standard flag. -/
theorem frameMatrix_mulVec_of_lt (g : Fin 3 → Matrix (Fin m) (Fin m) K) {i : Fin m} {r : ℕ}
    (hr : r < i) : (frameMatrix g *ᵥ colVec (g 0) r) i = 0 := by
  show frameRow g i (m - 1 - i) 0 ⬝ᵥ _ = 0
  rw [frameRow_dotProduct g (by omega)]
  simp only [prefixCols_zero, List.nil_append]
  rw [← List.append_assoc, rowsDet_eq_zero_of_mem _ []
    (List.mem_append.2 (Or.inl (colVec_mem_prefixCols _ hr))) (by simp; omega), mul_zero]

/-- The frame of a generic triple is a basis. -/
theorem det_frameMatrix_ne_zero (hg : IsGenericFrames g) : (frameMatrix g).det ≠ 0 := by
  have htri : (frameMatrix g * g 0).IsUpperTriangular := by
    intro i l hli
    have := frameMatrix_mulVec_of_lt g (i := i) (r := (l : ℕ)) hli
    rw [colVec, dif_pos l.2] at this
    exact this
  intro h0
  have h := Matrix.det_mul (frameMatrix g) (g 0)
  rw [h0, zero_mul, det_of_isUpperTriangular htri, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, -, hi⟩ := h
  have hi' : frameRow g i (m - 1 - i) 0 ⬝ᵥ colVec (g 0) i = 0 := by
    rw [colVec, dif_pos i.2]
    exact hi
  rw [frameRow_dotProduct g (by omega)] at hi'
  refine mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) (hg _ _ _ (by omega))) ?_ hi'
  have h1 := rowsDet_append_comm (prefixCols (g 0) i) (prefixCols (g 1) (m - 1 - i))
    [colVec (g 0) i] [] (by simp; omega)
  simp only [prefixCols_zero, List.nil_append, List.append_nil] at h1 ⊢
  rw [h1]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  have h2 := hg ((i : ℕ) + 1) (m - 1 - i) 0 (by omega)
  simp only [frameMinor, prefixCols_succ, prefixCols_zero, List.append_nil, List.append_assoc] at h2
  exact h2

/-- The first vector of the first frame goes to a multiple of the first basis vector. -/
theorem frameMatrix_mulVec_first (hg : IsGenericFrames g) (hm : 0 < m) :
    ∃ κ : K, κ ≠ 0 ∧ frameMatrix g *ᵥ colVec (g 0) 0 = Pi.single ⟨0, hm⟩ κ := by
  refine ⟨(frameMatrix g *ᵥ colVec (g 0) 0) ⟨0, hm⟩, ?_, funext fun i => ?_⟩
  · show frameRow g 0 (m - 1 - 0) 0 ⬝ᵥ _ ≠ 0
    rw [frameRow_dotProduct g (by omega)]
    refine mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) (hg _ _ _ (by omega))) ?_
    have h1 := rowsDet_append_comm [] (prefixCols (g 1) (m - 1 - 0)) [colVec (g 0) 0] []
      (by simp; omega)
    simp only [prefixCols_zero, List.nil_append, List.append_nil] at h1 ⊢
    rw [h1]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    have h2 := hg 1 (m - 1 - 0) 0 (by omega)
    simp only [frameMinor, prefixCols_succ, prefixCols_zero, List.nil_append,
      List.append_nil] at h2
    exact h2
  · by_cases hi : i = ⟨0, hm⟩
    · subst hi; simp
    · rw [Pi.single_eq_of_ne hi, frameMatrix_mulVec_of_lt g]
      exact Nat.pos_of_ne_zero fun h => hi (Fin.ext h)

/-- The first vector of the second frame goes to a multiple of the last basis vector. -/
theorem frameMatrix_mulVec_second (hg : IsGenericFrames g) (hm : 0 < m) :
    ∃ κ : K, κ ≠ 0 ∧
      frameMatrix g *ᵥ colVec (g 1) 0 = Pi.single ⟨m - 1, by omega⟩ κ := by
  refine ⟨(frameMatrix g *ᵥ colVec (g 1) 0) ⟨m - 1, by omega⟩, ?_, funext fun i => ?_⟩
  · show frameRow g (m - 1) (m - 1 - (m - 1)) 0 ⬝ᵥ _ ≠ 0
    rw [frameRow_dotProduct g (by omega), Nat.sub_self]
    refine mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) (hg _ _ _ (by omega))) ?_
    have h2 := hg (m - 1) 1 0 (by omega)
    simp only [frameMinor, prefixCols_succ, prefixCols_zero, List.nil_append,
      List.append_nil] at h2 ⊢
    exact h2
  · by_cases hi : i = ⟨m - 1, by omega⟩
    · subst hi; simp
    · rw [Pi.single_eq_of_ne hi]
      have hi' : (i : ℕ) < m - 1 := by
        have : (i : ℕ) ≠ m - 1 := fun h => hi (Fin.ext h)
        omega
      show frameRow g i (m - 1 - i) 0 ⬝ᵥ _ = 0
      rw [frameRow_dotProduct g (by omega)]
      simp only [prefixCols_zero, List.nil_append]
      rw [← List.append_assoc, rowsDet_eq_zero_of_mem _ [] (List.mem_append.2
        (Or.inr (colVec_mem_prefixCols _ (by omega)))) (by simp; omega), mul_zero]

/-- **The frame is a function of the flags and commutes with changes of coordinates.** -/
theorem frameMatrix_mul (g : Fin 3 → GL (Fin m) K) (A : GL (Fin m) K) (u : Fin 3 → GL (Fin m) K)
    (hu : ∀ i, u i ∈ HigherTeichmuller.borelUpper m K) :
    ∃ κ : K, κ ≠ 0 ∧
      frameMatrix (fun i => ((A * g i * u i : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) *
        (A : Matrix (Fin m) (Fin m) K) =
          κ • frameMatrix fun i => ((g i : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
  have hd : (A : Matrix (Fin m) (Fin m) K).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
  let d : Fin 3 → ℕ → K := fun i n => HigherTeichmuller.diagProd (u i : Matrix (Fin m) (Fin m) K) n
  have hd' : ∀ i n, d i n ≠ 0 := fun i n => HigherTeichmuller.diagProd_ne_zero (hu i) n
  refine ⟨(d 2 1)⁻¹, inv_ne_zero (hd' 2 1), ?_⟩
  set g' : Fin 3 → Matrix (Fin m) (Fin m) K := fun i =>
    ((A * g i * u i : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  have scale : ∀ (a b c : ℕ) (r : List (Fin m → K)), a + b + c ≤ m →
      rowsDet (prefixCols (g' 0) a ++ (prefixCols (g' 1) b ++ (prefixCols (g' 2) c ++
        r.map ((A : Matrix (Fin m) (Fin m) K) *ᵥ ·)))) =
        d 0 a * d 1 b * d 2 c * ((A : Matrix (Fin m) (Fin m) K).det *
          rowsDet (prefixCols (g 0 : Matrix (Fin m) (Fin m) K) a ++
            (prefixCols (g 1 : Matrix (Fin m) (Fin m) K) b ++
            (prefixCols (g 2 : Matrix (Fin m) (Fin m) K) c ++ r)))) := by
    intro a b c r h
    have e : ∀ i, g' i = ((A : Matrix (Fin m) (Fin m) K) * (g i : Matrix (Fin m) (Fin m) K)) *
        (u i : Matrix (Fin m) (Fin m) K) := fun i => by simp [g']
    rw [← rowsDet_map_mulVec, List.map_append, List.map_append, List.map_append, ← prefixCols_mul,
      ← prefixCols_mul, ← prefixCols_mul, e 0, e 1, e 2]
    set p0 := prefixCols ((A : Matrix (Fin m) (Fin m) K) * (g 0 : Matrix (Fin m) (Fin m) K)) a
    have h0 := fun r => rowsDet_prefixCols_mul
      ((A : Matrix (Fin m) (Fin m) K) * (g 0 : Matrix (Fin m) (Fin m) K))
      _ (hu 0) a [] r (by simp; omega)
    have h1 := fun r => rowsDet_prefixCols_mul
      ((A : Matrix (Fin m) (Fin m) K) * (g 1 : Matrix (Fin m) (Fin m) K))
      _ (hu 1) b p0 r (by simp [p0]; omega)
    have h2 := fun r => rowsDet_prefixCols_mul
      ((A : Matrix (Fin m) (Fin m) K) * (g 2 : Matrix (Fin m) (Fin m) K)) _ (hu 2) c
      (p0 ++ prefixCols ((A : Matrix (Fin m) (Fin m) K) * (g 1 : Matrix (Fin m) (Fin m) K)) b) r
      (by simp [p0]; omega)
    simp only [List.nil_append, List.append_assoc] at h0 h2
    rw [h0, h1, h2]
    simp only [d]
    ring
  have minor : ∀ a b c, a + b + c = m → frameMinor g' a b c = d 0 a * d 1 b * d 2 c *
      ((A : Matrix (Fin m) (Fin m) K).det *
        frameMinor (fun i => (g i : Matrix (Fin m) (Fin m) K)) a b c) := fun a b c h => by
    simpa [frameMinor] using scale a b c [] h.le
  have cov : ∀ a b c, a + b + c + 1 = m → ∀ w, frameCovector g' a b c ⬝ᵥ
      ((A : Matrix (Fin m) (Fin m) K) *ᵥ w) = d 0 a * d 1 b * d 2 c *
        ((A : Matrix (Fin m) (Fin m) K).det *
          (frameCovector (fun i => (g i : Matrix (Fin m) (Fin m) K)) a b c ⬝ᵥ w)) :=
    fun a b c h w => by
    rw [frameCovector_dotProduct _ h, frameCovector_dotProduct _ h]
    simpa using scale a b c [w] (by omega)
  ext i j
  have hij := cov i (m - 1 - i) 0 (by omega) (Pi.single j 1)
  simp only [dotProduct_single, mul_one, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
    at hij
  change frameRow g' i (m - 1 - i) 0 ⬝ᵥ (fun k => (A : Matrix (Fin m) (Fin m) K) k j) =
    (d 2 1)⁻¹ • frameRow (fun i => (g i : Matrix (Fin m) (Fin m) K)) i (m - 1 - i) 0 j
  simp only [frameRow, smul_dotProduct, Pi.smul_apply, smul_eq_mul,
    minor i (m - 1 - i) 1 (by omega)]
  change _ * (frameCovector g' i (m - 1 - i) 0 ⬝ᵥ (A : Matrix (Fin m) (Fin m) K).col j) = _
  rw [hij, show d 2 0 = 1 by simp [d, HigherTeichmuller.diagProd]]
  field_simp [hd, hd' 0 i, hd' 1 (m - 1 - i), hd' 2 1]

end FockGoncharov
