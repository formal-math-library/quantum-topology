/-
The saddle between two cubes of resolutions on the same states.
-/
import Canon.Lemmas.Khovanov.LeeCanonical

/-!
# The saddle between two cubes of resolutions

Setting of `Canon/Lemmas/Khovanov/LeeCube.lean`.  Let two cubes of resolutions have the same
states, the same points and the same pairs of points at the crossings, and let `u`, `w` be two
points such that, in every state, the circles of the second cube are those of the first with the
circles through `u` and `w` merged, or with their common circle cut in two: the two cubes are the
two faces of a larger cube, in the direction of a further crossing with strands through `u` and
`w`.  The edge maps of that direction form the *saddle matrix* from the first cube to the second.

* `KhovanovB.LeeCube.saddleMatrix`: the saddle matrix, with Lee's structure constants.
* `KhovanovB.LeeCube.leeMatrix_mul_saddleMatrix`: it commutes with Lee's incidence matrices.
* `KhovanovB.LeeCube.qDegree_of_saddleMatrix_ne_zero`: it lowers the degree by one or raises it by
  three.
* `KhovanovB.LeeCube.coord_vecMul_saddleMatrix`: in the basis of colourings it is diagonal, with
  weight `1` for a merge and `±2` for a split.
-/

namespace KhovanovB

namespace LeeCube

open Finset CubeCommutes

variable {n : ℕ} {X : Type*} [Fintype X] {CircA CircB : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (CircA s)] [∀ s, Fintype (CircA s)]
  [∀ s, DecidableEq (CircB s)] [∀ s, Fintype (CircB s)]

/-- The saddle matrix from a cube of resolutions to a second one with the same states: the entry
at a pair of enhanced states with the same state is the coefficient of the edge map between the
two families of circles, for the strands through `u` and `w`, with Lee's structure constants. -/
def saddleMatrix (cA : ∀ s, X → CircA s) (cB : ∀ s, X → CircB s) (u w : X) :
    Matrix (Σ s : Fin n → Bool, CircA s → Bool) (Σ s : Fin n → Bool, CircB s → Bool) ℚ :=
  fun x y =>
    if y.1 = x.1 then (edgeCoeff (cA x.1) (cB y.1) u w leeMul leeComul x.2 y.2 : ℚ) else 0

/-- The saddle matrix in the basis of colourings. -/
def saddleW (cA : ∀ s, X → CircA s) (cB : ∀ s, X → CircB s) (u w : X) :
    Matrix (Σ s : Fin n → Bool, CircA s → Bool) (Σ s : Fin n → Bool, CircB s → Bool) ℚ :=
  fun x y => if y.1 = x.1 then wCoeff (cA x.1) (cB y.1) u w x.2 y.2 else 0

/-- **Change of basis.** The character tables carry the saddle matrix to its weights. -/
theorem saddleMatrix_mul_charMatrix (cA : ∀ s, X → CircA s) (cB : ∀ s, X → CircB s) (u w : X)
    (hsA : ∀ s, Function.Surjective (cA s)) (hsB : ∀ s, Function.Surjective (cB s))
    (hS : ∀ s, MergeOrSplit (cA s) (cB s) u w) :
    saddleMatrix cA cB u w * charMatrix CircB = charMatrix CircA * saddleW cA cB u w := by
  ext x z
  obtain ⟨s, ε⟩ := x
  obtain ⟨s', κ'⟩ := z
  have hL : (saddleMatrix cA cB u w * charMatrix CircB) ⟨s, ε⟩ ⟨s', κ'⟩ =
      ∑ ε' : CircB s' → Bool, saddleMatrix cA cB u w ⟨s, ε⟩ ⟨s', ε'⟩ * chi ε' κ' := by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single s']
    · simp only [charMatrix, Matrix.blockDiagonal'_apply_eq, Matrix.of_apply]
    · intro t _ ht
      apply Finset.sum_eq_zero
      intro ε' _
      rw [charMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ ht, mul_zero]
    · intro h
      exact absurd (mem_univ _) h
  have hR : (charMatrix CircA * saddleW cA cB u w) ⟨s, ε⟩ ⟨s', κ'⟩ =
      ∑ κ : CircA s → Bool, chi ε κ * saddleW cA cB u w ⟨s, κ⟩ ⟨s', κ'⟩ := by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single s]
    · simp only [charMatrix, Matrix.blockDiagonal'_apply_eq, Matrix.of_apply]
    · intro t _ ht
      apply Finset.sum_eq_zero
      intro κ _
      rw [charMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm ht), zero_mul]
    · intro h
      exact absurd (mem_univ _) h
  rw [hL, hR]
  by_cases hs : s' = s
  · subst hs
    simp only [saddleMatrix, saddleW, if_true]
    exact sum_edgeCoeff_mul_chi (hS s') (hsA s') (hsB s') ε κ'
  · simp [saddleMatrix, saddleW, hs]

omit [∀ s, Fintype (CircA s)] [∀ s, Fintype (CircB s)] [∀ s, DecidableEq (CircB s)] in
/-- A weight of the saddle matrix is not zero exactly between two colourings of one state that
colour the points in the same way. -/
theorem saddleW_ne_zero_iff (cA : ∀ s, X → CircA s) (cB : ∀ s, X → CircB s) (u w : X)
    (x : Σ s : Fin n → Bool, CircA s → Bool) (y : Σ s : Fin n → Bool, CircB s → Bool) :
    saddleW cA cB u w x y ≠ 0 ↔ y.1 = x.1 ∧ col cB y = col cA x := by
  obtain ⟨s, κ⟩ := x
  obtain ⟨s', κ'⟩ := y
  unfold saddleW
  constructor
  · intro h
    have h1 : s' = s := by
      by_contra hc
      exact h (if_neg hc)
    subst h1
    rw [if_pos rfl] at h
    have h' : ∀ z, κ' (cB s' z) = κ (cA s' z) := wCoeff_ne_zero_iff.1 h
    exact ⟨rfl, funext h'⟩
  · rintro ⟨h1, h2⟩
    dsimp only at h1
    subst h1
    rw [if_pos rfl]
    have h' : ∀ z, κ' (cB s' z) = κ (cA s' z) := congrFun h2
    exact wCoeff_ne_zero_iff.2 h'

omit [∀ s, Fintype (CircA s)] [∀ s, Fintype (CircB s)] [∀ s, DecidableEq (CircB s)] in
/-- The weight of the saddle matrix: `1` for a merge and `2` times the colour for a split. -/
theorem saddleW_eq (cA : ∀ s, X → CircA s) (cB : ∀ s, X → CircB s) (u w : X)
    {x : Σ s : Fin n → Bool, CircA s → Bool} {y : Σ s : Fin n → Bool, CircB s → Bool}
    (h1 : y.1 = x.1) (h2 : col cB y = col cA x) :
    saddleW cA cB u w x y = if cA x.1 u = cA x.1 w then 2 * sg (col cA x u) else 1 := by
  obtain ⟨s, κ⟩ := x
  obtain ⟨s', κ'⟩ := y
  dsimp only at h1
  subst h1
  unfold saddleW wCoeff
  rw [if_pos rfl, if_pos (show ∀ z : X, κ' (cB s' z) = κ (cA s' z) from congrFun h2)]
  rfl

/-- A face of the larger cube commutes in the basis of colourings: the weights of an edge of the
first cube followed by the saddle, and of the saddle followed by the same edge of the second
cube, agree. -/
theorem sum_wEntry_mul_saddleW (cA : ∀ s, X → CircA s) (cB : ∀ s, X → CircB s)
    (p q : Fin n → X) (u w : X)
    (hsA : ∀ s, Function.Surjective (cA s)) (hsB : ∀ s, Function.Surjective (cB s))
    (hMSA : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (cA s) (cA s') (p c) (q c))
    (hMSB : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (cB s) (cB s') (p c) (q c))
    (hS : ∀ s, MergeOrSplit (cA s) (cB s) u w)
    (x : Σ s : Fin n → Bool, CircA s → Bool) (z : Σ s : Fin n → Bool, CircB s → Bool)
    (c : Fin n) :
    ∑ y : Σ s : Fin n → Bool, CircA s → Bool,
        ((edgeSign x.1 c : ℚ) * wEntry cA p q c x y) * saddleW cA cB u w y z =
      ∑ y : Σ s : Fin n → Bool, CircB s → Bool,
        saddleW cA cB u w x y * ((edgeSign y.1 c : ℚ) * wEntry cB p q c y z) := by
  classical
  have suppL : ∀ y : Σ s : Fin n → Bool, CircA s → Bool,
      wEntry cA p q c x y * saddleW cA cB u w y z ≠ 0 →
      (x.1 c = false ∧ z.1 = Function.update x.1 c true ∧ col cB z = col cA x ∧
        col cA x (p c) = col cA x (q c) ∧ col cA x u = col cA x w) ∧
      y.1 = Function.update x.1 c true ∧ col cA y = col cA x := by
    intro y h
    obtain ⟨a1, a2, a3⟩ := (wEntry_ne_zero_iff cA p q c x y).1 (left_ne_zero_of_mul h)
    obtain ⟨b1, b2⟩ := (saddleW_ne_zero_iff cA cB u w y z).1 (right_ne_zero_of_mul h)
    refine ⟨⟨a1, b1.trans a2, b2.trans a3, ?_, ?_⟩, a2, a3⟩
    · exact col_eq_of_mergeOrSplit (hMSA x.1 y.1 c a1 a2) (congrFun a3)
    · have h1 : col cA y u = col cA y w := by
        have hM : MergeOrSplit (cA y.1) (cB z.1) u w := by
          rw [b1]
          exact hS y.1
        exact col_eq_of_mergeOrSplit hM (congrFun b2)
      rw [← a3]
      exact h1
  have suppR : ∀ y : Σ s : Fin n → Bool, CircB s → Bool,
      saddleW cA cB u w x y * wEntry cB p q c y z ≠ 0 →
      (x.1 c = false ∧ z.1 = Function.update x.1 c true ∧ col cB z = col cA x ∧
        col cA x (p c) = col cA x (q c) ∧ col cA x u = col cA x w) ∧
      y.1 = x.1 ∧ col cB y = col cA x := by
    intro y h
    obtain ⟨a1, a2⟩ := (saddleW_ne_zero_iff cA cB u w x y).1 (left_ne_zero_of_mul h)
    obtain ⟨b1, b2, b3⟩ := (wEntry_ne_zero_iff cB p q c y z).1 (right_ne_zero_of_mul h)
    have hM : MergeOrSplit (cA x.1) (cB y.1) u w := by
      rw [a1]
      exact hS x.1
    refine ⟨⟨a1 ▸ b1, by rw [b2, a1], b3.trans a2, ?_, ?_⟩, a1, a2⟩
    · have h1 := col_eq_of_mergeOrSplit (hMSB y.1 z.1 c b1 b2) (congrFun b3)
      rw [← a2]
      exact h1
    · exact col_eq_of_mergeOrSplit hM (congrFun a2)
  by_cases G : x.1 c = false ∧ z.1 = Function.update x.1 c true ∧ col cB z = col cA x ∧
        col cA x (p c) = col cA x (q c) ∧ col cA x u = col cA x w
  swap
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro y _
      by_contra h
      refine G (suppR y fun h0 => h ?_).1
      have e : saddleW cA cB u w x y * ((edgeSign y.1 c : ℚ) * wEntry cB p q c y z) =
          (edgeSign y.1 c : ℚ) * (saddleW cA cB u w x y * wEntry cB p q c y z) := by ring
      rw [e, h0, mul_zero]
    · intro y _
      by_contra h
      refine G (suppL y fun h0 => h ?_).1
      have e : ((edgeSign x.1 c : ℚ) * wEntry cA p q c x y) * saddleW cA cB u w y z =
          (edgeSign x.1 c : ℚ) * (wEntry cA p q c x y * saddleW cA cB u w y z) := by ring
      rw [e, h0, mul_zero]
  obtain ⟨g1, g2, g3, g4, g5⟩ := G
  have M1 := hMSA x.1 (Function.update x.1 c true) c g1 rfl
  have M2 := hS x.1
  let y₁ : Σ s : Fin n → Bool, CircA s → Bool := ⟨Function.update x.1 c true, fun b =>
    x.2 (cA x.1 (Function.surjInv (hsA (Function.update x.1 c true)) b))⟩
  let y₂ : Σ s : Fin n → Bool, CircB s → Bool := ⟨x.1, fun b =>
    x.2 (cA x.1 (Function.surjInv (hsB x.1) b))⟩
  have hy₁ : col cA y₁ = col cA x :=
    funext fun pt => col_surjInv_of_mergeOrSplit M1 (hsA _) g4 pt
  have hy₂ : col cB y₂ = col cA x :=
    funext fun pt => col_surjInv_of_mergeOrSplit M2 (hsB _) g5 pt
  have M1' : MergeOrSplit (cB y₂.1) (cB z.1) (p c) (q c) := hMSB y₂.1 z.1 c g1 g2
  have M2' : MergeOrSplit (cA y₁.1) (cB z.1) u w := by
    rw [g2]
    exact hS _
  rw [Finset.sum_eq_single y₁, Finset.sum_eq_single y₂]
  · rw [wEntry_eq cA p q g1 rfl hy₁, saddleW_eq cA cB u w (x := y₁) g2 (g3.trans hy₁.symm),
      saddleW_eq cA cB u w (x := x) (y := y₂) rfl hy₂,
      wEntry_eq cB p q (x := y₂) g1 g2 (g3.trans hy₂.symm), hy₁, hy₂]
    have hw : (if cA x.1 (p c) = cA x.1 (q c) then 2 * sg (col cA x (p c)) else 1) *
        (if cA y₁.1 u = cA y₁.1 w then 2 * sg (col cA x u) else 1) =
        (if cA x.1 u = cA x.1 w then 2 * sg (col cA x u) else 1) *
        (if cB y₂.1 (p c) = cB y₂.1 (q c) then 2 * sg (col cA x (p c)) else 1) := by
      rcases face_types M1 M2 M1' M2' with ⟨i1, i2⟩ | ⟨n1, e1', n2, e2', hcl⟩ |
        ⟨e1, n1', e2, n2', hall⟩
      · by_cases S1 : cA x.1 (p c) = cA x.1 (q c) <;> by_cases S2 : cA x.1 u = cA x.1 w
        · rw [if_pos S1, if_pos S2, if_pos (i1.1 S1), if_pos (i2.1 S2)]
          ring
        · rw [if_pos S1, if_neg S2, if_pos (i1.1 S1), if_neg (fun h => S2 (i2.2 h))]
          ring
        · rw [if_neg S1, if_pos S2, if_neg (fun h => S1 (i1.2 h)), if_pos (i2.1 S2)]
          ring
        · rw [if_neg S1, if_neg S2, if_neg (fun h => S1 (i1.2 h)), if_neg (fun h => S2 (i2.2 h))]
      · rw [if_neg n1, if_pos e2', if_neg n2, if_pos e1']
        have hK : col cA x (p c) = col cA x u := by
          rcases hcl with ⟨ha, -⟩ | ⟨ha, -⟩
          · exact congrArg x.2 ha
          · exact (congrArg x.2 ha).trans g5.symm
        rw [hK]
      · rw [if_pos e1, if_neg n2', if_pos e2, if_neg n1']
        have hK : col cA x (p c) = col cA x u := congrArg x.2 hall
        rw [hK]
    linear_combination (exp := 1) (edgeSign x.1 c : ℚ) * hw
  · intro y _ hy
    by_contra h
    have h' : saddleW cA cB u w x y * wEntry cB p q c y z ≠ 0 := by
      intro h0
      apply h
      have e : saddleW cA cB u w x y * ((edgeSign y.1 c : ℚ) * wEntry cB p q c y z) =
          (edgeSign y.1 c : ℚ) * (saddleW cA cB u w x y * wEntry cB p q c y z) := by ring
      rw [e, h0, mul_zero]
    obtain ⟨-, k1, k2⟩ := suppR y h'
    exact hy (ext_of_col hsB k1 (k2.trans hy₂.symm))
  · intro h
    exact absurd (mem_univ _) h
  · intro y _ hy
    by_contra h
    have h' : wEntry cA p q c x y * saddleW cA cB u w y z ≠ 0 := by
      intro h0
      apply h
      have e : ((edgeSign x.1 c : ℚ) * wEntry cA p q c x y) * saddleW cA cB u w y z =
          (edgeSign x.1 c : ℚ) * (wEntry cA p q c x y * saddleW cA cB u w y z) := by ring
      rw [e, h0, mul_zero]
    obtain ⟨-, k1, k2⟩ := suppL y h'
    exact hy (ext_of_col hsA k1 (k2.trans hy₁.symm))
  · intro h
    exact absurd (mem_univ _) h

/-- In the basis of colourings the saddle matrix commutes with the weight matrices of the two
cubes. -/
theorem wMatrix_mul_saddleW (cA : ∀ s, X → CircA s) (cB : ∀ s, X → CircB s)
    (p q : Fin n → X) (u w : X)
    (hsA : ∀ s, Function.Surjective (cA s)) (hsB : ∀ s, Function.Surjective (cB s))
    (hMSA : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (cA s) (cA s') (p c) (q c))
    (hMSB : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (cB s) (cB s') (p c) (q c))
    (hS : ∀ s, MergeOrSplit (cA s) (cB s) u w) :
    wMatrix cA p q * saddleW cA cB u w = saddleW cA cB u w * wMatrix cB p q := by
  ext x z
  rw [Matrix.mul_apply, Matrix.mul_apply]
  unfold wMatrix
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ =>
    sum_wEntry_mul_saddleW cA cB p q u w hsA hsB hMSA hMSB hS x z c

/-- **The saddle matrix is a chain map.** It commutes with Lee's incidence matrices of the two
cubes. -/
theorem leeMatrix_mul_saddleMatrix (cA : ∀ s, X → CircA s) (cB : ∀ s, X → CircB s)
    (p q : Fin n → X) (u w : X)
    (hsA : ∀ s, Function.Surjective (cA s)) (hsB : ∀ s, Function.Surjective (cB s))
    (hMSA : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (cA s) (cA s') (p c) (q c))
    (hMSB : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (cB s) (cB s') (p c) (q c))
    (hS : ∀ s, MergeOrSplit (cA s) (cB s) u w) :
    leeMatrix cA p q * saddleMatrix cA cB u w = saddleMatrix cA cB u w * leeMatrix cB p q := by
  have hA : leeMatrix cA p q = charMatrix CircA * wMatrix cA p q * charInv CircA := by
    rw [← leeMatrix_mul_charMatrix cA p q hsA hMSA, Matrix.mul_assoc, charMatrix_mul_charInv,
      Matrix.mul_one]
  have hB : leeMatrix cB p q = charMatrix CircB * wMatrix cB p q * charInv CircB := by
    rw [← leeMatrix_mul_charMatrix cB p q hsB hMSB, Matrix.mul_assoc, charMatrix_mul_charInv,
      Matrix.mul_one]
  have hSd : saddleMatrix cA cB u w = charMatrix CircA * saddleW cA cB u w * charInv CircB := by
    rw [← saddleMatrix_mul_charMatrix cA cB u w hsA hsB hS, Matrix.mul_assoc,
      charMatrix_mul_charInv, Matrix.mul_one]
  rw [hA, hB, hSd]
  calc charMatrix CircA * wMatrix cA p q * charInv CircA *
        (charMatrix CircA * saddleW cA cB u w * charInv CircB)
      = charMatrix CircA * (wMatrix cA p q * (charInv CircA * charMatrix CircA) *
          saddleW cA cB u w) * charInv CircB := by
        simp only [Matrix.mul_assoc]
    _ = charMatrix CircA * (saddleW cA cB u w * (charInv CircB * charMatrix CircB) *
          wMatrix cB p q) * charInv CircB := by
        rw [charInv_mul_charMatrix, charInv_mul_charMatrix, Matrix.mul_one, Matrix.mul_one,
          wMatrix_mul_saddleW cA cB p q u w hsA hsB hMSA hMSB hS]
    _ = charMatrix CircA * saddleW cA cB u w * charInv CircB *
        (charMatrix CircB * wMatrix cB p q * charInv CircB) := by
        simp only [Matrix.mul_assoc]

omit [∀ s, DecidableEq (CircB s)] in
/-- **The degree along the saddle matrix.** A nonzero entry of the saddle matrix joins two
enhanced states with the same state, and the degree of the second is that of the first lowered
by one or raised by three. -/
theorem qDegree_of_saddleMatrix_ne_zero (cA : ∀ s, X → CircA s) (cB : ∀ s, X → CircB s) (u w : X)
    (hsA : ∀ s, Function.Surjective (cA s)) (hsB : ∀ s, Function.Surjective (cB s))
    (hS : ∀ s, MergeOrSplit (cA s) (cB s) u w)
    {x : Σ s : Fin n → Bool, CircA s → Bool} {y : Σ s : Fin n → Bool, CircB s → Bool}
    (h : saddleMatrix cA cB u w x y ≠ 0) :
    y.1 = x.1 ∧ (CubeDegree.qDegree y = CubeDegree.qDegree x - 1 ∨
      CubeDegree.qDegree y = CubeDegree.qDegree x + 3) := by
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨s', ℓ'⟩ := y
  have h1 : s' = s := by
    by_contra hc
    exact h (if_neg hc)
  subst h1
  refine ⟨rfl, ?_⟩
  have h2 : edgeCoeff (cA s') (cB s') u w leeMul leeComul ℓ ℓ' ≠ 0 := by
    intro h0
    apply h
    simp only [saddleMatrix, if_true, h0, Int.cast_zero]
  unfold edgeCoeff at h2
  have hoff : ∀ z : X, cA s' z ≠ cA s' u → cA s' z ≠ cA s' w → ℓ' (cB s' z) = ℓ (cA s' z) := by
    by_contra hc
    exact h2 (if_neg hc)
  rw [if_pos hoff] at h2
  have hh : CubeDegree.height (⟨s', ℓ'⟩ : Σ s : Fin n → Bool, CircB s → Bool) =
      CubeDegree.height (⟨s', ℓ⟩ : Σ s : Fin n → Bool, CircA s → Bool) := rfl
  have key2 : ∀ δ : ℤ, (∑ C : CircB s', (if ℓ' C = true then (-1 : ℤ) else 1)) =
      (∑ C : CircA s', (if ℓ C = true then (-1 : ℤ) else 1)) + δ →
      CubeDegree.qDegree (⟨s', ℓ'⟩ : Σ s : Fin n → Bool, CircB s → Bool) =
        CubeDegree.qDegree (⟨s', ℓ⟩ : Σ s : Fin n → Bool, CircA s → Bool) + δ := by
    intro δ hδ
    show (∑ C : CircB s', (if ℓ' C = true then (-1 : ℤ) else 1)) +
        CubeDegree.height (⟨s', ℓ'⟩ : Σ s : Fin n → Bool, CircB s → Bool) =
      (∑ C : CircA s', (if ℓ C = true then (-1 : ℤ) else 1)) +
        CubeDegree.height (⟨s', ℓ⟩ : Σ s : Fin n → Bool, CircA s → Bool) + δ
    rw [hδ, hh]
    ring
  suffices hsum : (∑ C : CircB s', (if ℓ' C = true then (-1 : ℤ) else 1)) =
      (∑ C : CircA s', (if ℓ C = true then (-1 : ℤ) else 1)) + (-1) ∨
      (∑ C : CircB s', (if ℓ' C = true then (-1 : ℤ) else 1)) =
      (∑ C : CircA s', (if ℓ C = true then (-1 : ℤ) else 1)) + 3 by
    rcases hsum with h3 | h3
    · exact Or.inl (key2 _ h3)
    · exact Or.inr (key2 _ h3)
  by_cases hpq : cA s' u = cA s' w
  · -- a split
    rw [if_pos hpq] at h2
    have R := (hS s').split hpq
    have key := CubeDegree.Refines.sum_label R (hsB s') (hsA s')
      (fun C => if ℓ' C = true then (-1 : ℤ) else 1) (fun C => if ℓ C = true then (-1 : ℤ) else 1)
      (fun z hz1 hz2 => by
        have hz : cA s' z ≠ cA s' u := fun hc =>
          ((R.coarse_eq_iff z).1 hc).elim hz1 hz2
        rw [hoff z hz (hpq ▸ hz)])
    have hc : xor (ℓ' (cB s' u)) (ℓ' (cB s' w)) = !ℓ (cA s' u) := by
      by_contra hc
      exact h2 (if_neg hc)
    generalize (∑ C : CircB s', (if ℓ' C = true then (-1 : ℤ) else 1)) = SB at key ⊢
    generalize (∑ C : CircA s', (if ℓ C = true then (-1 : ℤ) else 1)) = SA at key ⊢
    revert hc key
    cases ℓ (cA s' u) <;> cases ℓ' (cB s' u) <;> cases ℓ' (cB s' w) <;> simp <;> intros <;> omega
  · -- a merge
    rw [if_neg hpq] at h2
    have R := (hS s').merge hpq
    have key := CubeDegree.Refines.sum_label R (hsA s') (hsB s')
      (fun C => if ℓ C = true then (-1 : ℤ) else 1) (fun C => if ℓ' C = true then (-1 : ℤ) else 1)
      (fun z hz1 hz2 => by rw [hoff z hz1 hz2])
    have hc : ℓ' (cB s' u) = xor (ℓ (cA s' u)) (ℓ (cA s' w)) := by
      by_contra hc
      exact h2 (if_neg hc)
    generalize (∑ C : CircB s', (if ℓ' C = true then (-1 : ℤ) else 1)) = SB at key ⊢
    generalize (∑ C : CircA s', (if ℓ C = true then (-1 : ℤ) else 1)) = SA at key ⊢
    revert hc key
    cases ℓ (cA s' u) <;> cases ℓ (cA s' w) <;> cases ℓ' (cB s' u) <;> simp <;> intros <;> omega

/-- The value at a colouring of the image of a chain under the saddle matrix is the sum of the
values of the chain at the colourings of the same state, with the weights of the saddle. -/
theorem coord_vecMul_saddleMatrix (cA : ∀ s, X → CircA s) (cB : ∀ s, X → CircB s) (u w : X)
    (hsA : ∀ s, Function.Surjective (cA s)) (hsB : ∀ s, Function.Surjective (cB s))
    (hS : ∀ s, MergeOrSplit (cA s) (cB s) u w)
    (y : Σ s : Fin n → Bool, CircB s → Bool)
    (f : (Σ s : Fin n → Bool, CircA s → Bool) → ℚ) :
    coord y (Matrix.vecMul f (saddleMatrix cA cB u w)) =
      ∑ κ : CircA y.1 → Bool, coord ⟨y.1, κ⟩ f * wCoeff (cA y.1) (cB y.1) u w κ y.2 := by
  obtain ⟨s, κ'⟩ := y
  rw [coord_eq, Matrix.vecMul_vecMul, saddleMatrix_mul_charMatrix cA cB u w hsA hsB hS,
    ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun κ _ => ?_
    rw [coord_eq]
    simp only [saddleW, if_true]
  · intro t _ ht
    refine Finset.sum_eq_zero fun κ _ => ?_
    simp only [saddleW, if_neg (Ne.symm ht), mul_zero]
  · intro h
    exact absurd (mem_univ _) h

/-- **The merge on colourings.** If the circles of the second cube in a state are those of the
first with the circles through `u` and `w` merged, the value of the image of a chain under the
saddle matrix at a colouring is the value of the chain at the same colouring of the points. -/
theorem coord_vecMul_saddleMatrix_of_refines (cA : ∀ s, X → CircA s) (cB : ∀ s, X → CircB s)
    (u w : X) (hsA : ∀ s, Function.Surjective (cA s)) (hsB : ∀ s, Function.Surjective (cB s))
    (hS : ∀ s, MergeOrSplit (cA s) (cB s) u w)
    (y : Σ s : Fin n → Bool, CircB s → Bool) (hy : cA y.1 u ≠ cA y.1 w)
    (μ : CircA y.1 → CircB y.1) (hμ : ∀ z, μ (cA y.1 z) = cB y.1 z)
    (f : (Σ s : Fin n → Bool, CircA s → Bool) → ℚ) :
    coord y (Matrix.vecMul f (saddleMatrix cA cB u w)) = coord ⟨y.1, fun C => y.2 (μ C)⟩ f := by
  classical
  rw [coord_vecMul_saddleMatrix cA cB u w hsA hsB hS, Finset.sum_eq_single (fun C => y.2 (μ C))]
  · unfold wCoeff
    rw [if_pos (fun z => (congrArg y.2 (hμ z)).symm), if_neg hy, mul_one]
  · intro κ _ hκ
    unfold wCoeff
    rw [if_neg, mul_zero]
    intro hc
    apply hκ
    funext C
    obtain ⟨z, rfl⟩ := hsA y.1 C
    show κ (cA y.1 z) = y.2 (μ (cA y.1 z))
    rw [hμ, hc]
  · intro h
    exact absurd (mem_univ _) h

/-- **The split of an idempotent.** If the circles of the first cube in a state `s` are those of
the second with the circles through `u` and `w` merged, the saddle matrix sends the idempotent of
a colouring `κ` of the circles of the first cube to twice the idempotent of the induced colouring
of the circles of the second, up to the sign of the colour of the circle that is split. -/
theorem vecMul_canonicalCycle_saddleMatrix (cA : ∀ s, X → CircA s) (cB : ∀ s, X → CircB s)
    (u w : X) (hsA : ∀ s, Function.Surjective (cA s)) (hsB : ∀ s, Function.Surjective (cB s))
    (hS : ∀ s, MergeOrSplit (cA s) (cB s) u w)
    (s : Fin n → Bool) (hs : cA s u = cA s w)
    (μ : CircB s → CircA s) (hμ : ∀ z, μ (cB s z) = cA s z) (κ : CircA s → Bool) :
    Matrix.vecMul (canonicalCycle (⟨s, κ⟩ : Σ s : Fin n → Bool, CircA s → Bool))
        (saddleMatrix cA cB u w) =
      (2 * sg (κ (cA s u))) •
        canonicalCycle (⟨s, fun C => κ (μ C)⟩ : Σ s : Fin n → Bool, CircB s → Bool) := by
  classical
  have inj : ∀ f g : (Σ s : Fin n → Bool, CircB s → Bool) → ℚ,
      Matrix.vecMul f (charMatrix CircB) = Matrix.vecMul g (charMatrix CircB) → f = g := by
    intro f g hfg
    have h1 := congrArg (fun v => Matrix.vecMul v (charInv CircB)) hfg
    simpa only [Matrix.vecMul_vecMul, charMatrix_mul_charInv, Matrix.vecMul_one] using h1
  apply inj
  rw [Matrix.vecMul_vecMul, saddleMatrix_mul_charMatrix cA cB u w hsA hsB hS,
    ← Matrix.vecMul_vecMul, vecMul_canonicalCycle_charMatrix, Matrix.single_one_vecMul,
    Matrix.smul_vecMul, vecMul_canonicalCycle_charMatrix]
  funext y
  rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Matrix.row_apply]
  have hcol : col cB (⟨s, fun C => κ (μ C)⟩ : Σ s : Fin n → Bool, CircB s → Bool) =
      col cA (⟨s, κ⟩ : Σ s : Fin n → Bool, CircA s → Bool) :=
    funext fun z => congrArg κ (hμ z)
  by_cases hy : y = ⟨s, fun C => κ (μ C)⟩
  · subst hy
    rw [if_pos rfl, mul_one]
    show saddleW cA cB u w ⟨s, κ⟩ ⟨s, fun C => κ (μ C)⟩ = _
    rw [saddleW_eq cA cB u w rfl hcol, if_pos hs]
    rfl
  · rw [if_neg hy, mul_zero]
    by_contra h0
    obtain ⟨h1, h2⟩ := (saddleW_ne_zero_iff cA cB u w ⟨s, κ⟩ y).1 h0
    exact hy (ext_of_col hsB h1 (h2.trans hcol.symm))

end LeeCube

end KhovanovB
