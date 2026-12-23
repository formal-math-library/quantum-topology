import Canon.Lemmas.Knot.PolygonChain.Isotopy

/-!
# Separating axes for a triangle and a segment

The check of the triangle moves of a polygon tries finitely many integer functionals that may
separate a segment from a triangle.  They are enough: a segment that meets a triangle in nothing but
a common end with its base is separated from it by one of them.

The triangle has the vertices `0`, `a` and `b`, and the segment goes from `p` to `p + d`.

## Main results

* `Published3.Links.PolygonSteps.exists_separatedBy`: the completeness of the check.
-/

namespace Published3.Links.PolygonSteps

open Knot.PolygonChain

/-- A vector product is orthogonal to its first factor. -/
theorem dot_vecProd_left (u v : Point) : dot (vecProd u v) u = 0 := by
  simp only [dot, vecProd]; ring

/-- A vector product is orthogonal to its second factor. -/
theorem dot_vecProd_right (u v : Point) : dot (vecProd u v) v = 0 := by
  simp only [dot, vecProd]; ring

/-- The square of a vector is positive. -/
theorem dot_self_pos {w : Point} (h : w ≠ 0) : 0 < dot w w := by
  obtain ⟨x, y, z⟩ := w
  have h' : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra! hc
    exact h (by simp [hc])
  simp only [dot]
  rcases h' with h | h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg y, mul_self_nonneg z]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg x, mul_self_nonneg z]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg x, mul_self_nonneg y]

/-- The vector product is linear in the first factor. -/
theorem neg_vecProd (u v : Point) : vecProd (-u) v = -vecProd u v := by
  ext <;> simp [vecProd] <;> ring

/-- The vector product is linear in the second factor. -/
theorem vecProd_neg (u v : Point) : vecProd u (-v) = -vecProd u v := by
  ext <;> simp [vecProd] <;> ring

/-- The scalar product is linear in the second factor. -/
theorem dot_smul (c : ℤ) (w q : Point) : dot w (c • q) = c * dot w q := by
  simp [dot]; ring

/-- A vector parallel to `a`. -/
theorem dot_smul_of_vecProd {a q : Point} (h : vecProd a q = 0) : dot a a • q = dot a q • a := by
  have : dot a a • q = dot a q • a + vecProd (vecProd a q) a := by
    ext <;> simp [dot, vecProd] <;> ring
  rw [this, h]
  simp [vecProd]

/-- The values of a functional at the vertices `0`, `a`, `b` of a triangle are on one side of its
values at the ends `p` and `p + d` of a segment. -/
def Beside (w a b p d : Point) : Prop :=
  (0 < dot w p ∧ dot w a < dot w p ∧ dot w b < dot w p ∧ 0 < dot w p + dot w d ∧
      dot w a < dot w p + dot w d ∧ dot w b < dot w p + dot w d) ∨
    (dot w p < 0 ∧ dot w p < dot w a ∧ dot w p < dot w b ∧ dot w p + dot w d < 0 ∧
      dot w p + dot w d < dot w a ∧ dot w p + dot w d < dot w b)

/-- The triangle `0 a b` and the segment from `p` to `p + d` have no common point. -/
def Disjoint (a b p d : Point) : Prop :=
  ∀ M U V T : ℤ, 0 < M → 0 ≤ U → 0 ≤ V → U + V ≤ M → 0 ≤ T → T ≤ M →
    M • p + T • d ≠ U • a + V • b

/-- A segment that is not parallel to the plane of a triangle. -/
theorem exists_beside_of_transversal {a b p d : Point} (h : Disjoint a b p d)
    (hD : dot (vecProd a b) d ≠ 0) :
    Beside (vecProd a b) a b p d ∨ Beside (vecProd b d) a b p d ∨ Beside (vecProd a d) a b p d ∨
      Beside (vecProd (diff b a) d) a b p d := by
  have e1 : dot (vecProd b d) a = dot (vecProd a b) d := by simp only [dot, vecProd]; ring
  have e2 : dot (vecProd a d) b = -dot (vecProd a b) d := by simp only [dot, vecProd]; ring
  have e3 : dot (vecProd (diff b a) d) a = dot (vecProd a b) d := by
    simp only [dot, vecProd, diff]; ring
  have e4 : dot (vecProd (diff b a) d) b = dot (vecProd a b) d := by
    simp only [dot, vecProd, diff]; ring
  have e5 : dot (vecProd (diff b a) d) p = dot (vecProd b d) p - dot (vecProd a d) p := by
    simp only [dot, vecProd, diff]; ring
  have i1 : dot (vecProd a b) d • p + (-dot (vecProd a b) p) • d =
      dot (vecProd b d) p • a + (-dot (vecProd a d) p) • b := by
    ext <;> simp [dot, vecProd] <;> ring
  have i2 : (-dot (vecProd a b) d) • p + dot (vecProd a b) p • d =
      (-dot (vecProd b d) p) • a + dot (vecProd a d) p • b := by
    ext <;> simp [dot, vecProd] <;> ring
  simp only [Beside, dot_vecProd_left, dot_vecProd_right, e1, e2, e3, e4, e5]
  generalize dot (vecProd a b) d = D at *
  generalize dot (vecProd a b) p = H at *
  generalize dot (vecProd b d) p = X at *
  generalize dot (vecProd a d) p = Y at *
  rcases lt_or_gt_of_ne hD with hD | hD
  · by_cases c1 : H < 0
    · exact Or.inl (Or.inr (by omega))
    by_cases c2 : 0 < H + D
    · exact Or.inl (Or.inl (by omega))
    by_cases c3 : 0 < X
    · exact Or.inr (Or.inl (Or.inl (by omega)))
    by_cases c4 : Y < 0
    · exact Or.inr (Or.inr (Or.inl (Or.inr (by omega))))
    by_cases c5 : X - Y < D
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
    exact (h _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) i2).elim
  · by_cases c1 : 0 < H
    · exact Or.inl (Or.inl (by omega))
    by_cases c2 : H + D < 0
    · exact Or.inl (Or.inr (by omega))
    by_cases c3 : X < 0
    · exact Or.inr (Or.inl (Or.inr (by omega)))
    by_cases c4 : 0 < Y
    · exact Or.inr (Or.inr (Or.inl (Or.inl (by omega))))
    by_cases c5 : D < X - Y
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    exact (h _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) i1).elim

/-- The sign of a determinant. -/
theorem sign_of_mul {M L u₁ u₂ v₁ v₂ : ℤ} (hM : 0 < M) (h : M * L = u₂ * v₁ - u₁ * v₂)
    (h₁ : 0 ≤ v₁) (h₂ : 0 ≤ v₂) :
    (u₁ ≤ 0 → 0 ≤ u₂ → 0 ≤ L) ∧ (0 ≤ u₁ → u₂ ≤ 0 → L ≤ 0) := by
  constructor
  · intro a b
    by_contra! c
    nlinarith [mul_nonneg b h₁, mul_nonneg (neg_nonneg.2 a) h₂, mul_pos hM (neg_pos.2 c)]
  · intro a b
    by_contra! c
    nlinarith [mul_nonneg (neg_nonneg.2 b) h₁, mul_nonneg a h₂, mul_pos hM c]

/-- A segment in the plane of a triangle, in the coordinates `x` and `y` for which the triangle is
`0 ≤ x`, `0 ≤ y`, `x + y ≤ M`.  If none of the four lines through the edges and through the segment
separates them, then an end of the segment lies in the triangle or the segment crosses an edge. -/
theorem plane_cases {M x₁ y₁ x₂ y₂ K : ℤ} (hM : 0 < M) (hK : M * K = x₂ * y₁ - x₁ * y₂)
    (hx : ¬(x₁ < 0 ∧ x₂ < 0)) (hy : ¬(y₁ < 0 ∧ y₂ < 0)) (hz : ¬(M < x₁ + y₁ ∧ M < x₂ + y₂))
    (h1 : ¬(0 < K ∧ y₁ - y₂ < K ∧ x₂ - x₁ < K)) (h2 : ¬(K < 0 ∧ K < y₁ - y₂ ∧ K < x₂ - x₁)) :
    (0 ≤ x₁ ∧ 0 ≤ y₁ ∧ x₁ + y₁ ≤ M) ∨ (0 ≤ x₂ ∧ 0 ≤ y₂ ∧ x₂ + y₂ ≤ M) ∨
    (x₁ < 0 ∧ 0 ≤ x₂ ∧ 0 ≤ K ∧ K ≤ x₂ - x₁) ∨ (x₂ < 0 ∧ 0 ≤ x₁ ∧ K ≤ 0 ∧ x₂ - x₁ ≤ K) ∨
    (y₁ < 0 ∧ 0 ≤ y₂ ∧ K ≤ 0 ∧ y₁ - y₂ ≤ K) ∨ (y₂ < 0 ∧ 0 ≤ y₁ ∧ 0 ≤ K ∧ K ≤ y₁ - y₂) ∨
    (M < x₁ + y₁ ∧ x₂ + y₂ ≤ M ∧ x₂ - x₁ ≤ K ∧ K ≤ y₁ - y₂) ∨
    (M < x₂ + y₂ ∧ x₁ + y₁ ≤ M ∧ K ≤ x₂ - x₁ ∧ y₁ - y₂ ≤ K) := by
  have k1 := sign_of_mul (u₁ := x₁) (u₂ := x₂) (v₁ := y₁) (v₂ := y₂) hM hK
  have k2 := sign_of_mul (u₁ := x₁) (u₂ := x₂) (v₁ := M - x₁ - y₁) (v₂ := M - x₂ - y₂)
    (L := x₂ - x₁ - K) hM (by linear_combination -hK)
  have k3 := sign_of_mul (u₁ := y₁) (u₂ := y₂) (v₁ := M - x₁ - y₁) (v₂ := M - x₂ - y₂)
    (L := K + y₂ - y₁) hM (by linear_combination hK)
  clear hK
  grind

/-- A segment in the plane of a triangle. -/
theorem exists_beside_of_coplanar {a b p d : Point} (h : Disjoint a b p d)
    (hM : 0 < dot (vecProd a b) (vecProd a b)) (hD : dot (vecProd a b) d = 0)
    (hp : dot (vecProd a b) p = 0) :
    Beside (vecProd (vecProd a b) a) a b p d ∨ Beside (vecProd (vecProd a b) b) a b p d ∨
      Beside (vecProd (vecProd a b) (diff b a)) a b p d ∨
      Beside (vecProd (vecProd a b) d) a b p d := by
  -- the vectors `p` and `d` in the plane
  have i1 : ∀ q, dot (vecProd a b) q = 0 → dot (vecProd a b) (vecProd a b) • q =
      (-dot (vecProd (vecProd a b) b) q) • a + dot (vecProd (vecProd a b) a) q • b := by
    intro q hq
    have : dot (vecProd a b) (vecProd a b) • q = (-dot (vecProd (vecProd a b) b) q) • a +
        dot (vecProd (vecProd a b) a) q • b + dot (vecProd a b) q • vecProd a b := by
      ext <;> simp [dot, vecProd] <;> ring
    rw [this, hq, zero_smul, add_zero]
  have i2 : ∀ c, dot (vecProd a b) c = 0 → (-dot (vecProd (vecProd a b) c) d) • p +
      dot (vecProd (vecProd a b) c) p • d = dot (vecProd (vecProd a b) d) p • c := by
    intro c hc
    have : (-dot (vecProd (vecProd a b) c) d) • p + dot (vecProd (vecProd a b) c) p • d =
        dot (vecProd (vecProd a b) d) p • c - dot (vecProd a b) d • vecProd p c -
          dot (vecProd a b) p • vecProd c d - dot (vecProd a b) c • vecProd d p := by
      ext <;> simp [dot, vecProd] <;> ring
    rw [this, hc, hD, hp]
    simp
  have i3 := i2 (diff b a) (by
    rw [show dot (vecProd a b) (diff b a) = dot (vecProd a b) b - dot (vecProd a b) a by
      simp only [dot, diff]; ring, dot_vecProd_left, dot_vecProd_right, sub_zero])
  have ia := i2 a (dot_vecProd_left a b)
  have ib := i2 b (dot_vecProd_right a b)
  have ip := i1 p hp
  have id := i1 d hD
  have e1 : dot (vecProd (vecProd a b) a) b = dot (vecProd a b) (vecProd a b) := by
    simp only [dot, vecProd]; ring
  have e2 : dot (vecProd (vecProd a b) b) a = -dot (vecProd a b) (vecProd a b) := by
    simp only [dot, vecProd]; ring
  have e3 : dot (vecProd (vecProd a b) (diff b a)) a = -dot (vecProd a b) (vecProd a b) := by
    simp only [dot, vecProd, diff]; ring
  have e4 : dot (vecProd (vecProd a b) (diff b a)) b = -dot (vecProd a b) (vecProd a b) := by
    simp only [dot, vecProd, diff]; ring
  have e5 : ∀ q, dot (vecProd (vecProd a b) (diff b a)) q = dot (vecProd (vecProd a b) b) q -
      dot (vecProd (vecProd a b) a) q := fun q => by simp only [dot, vecProd, diff]; ring
  have e6 : dot (vecProd (vecProd a b) d) a = -dot (vecProd (vecProd a b) a) d := by
    simp only [dot, vecProd]; ring
  have e7 : dot (vecProd (vecProd a b) d) b = -dot (vecProd (vecProd a b) b) d := by
    simp only [dot, vecProd]; ring
  have hK : dot (vecProd a b) (vecProd a b) * dot (vecProd (vecProd a b) d) p =
      dot (vecProd (vecProd a b) a) d * dot (vecProd (vecProd a b) b) p -
      dot (vecProd (vecProd a b) b) d * dot (vecProd (vecProd a b) a) p := by
    simp only [dot, vecProd]; ring
  simp only [Beside, dot_vecProd_right, e1, e2, e3, e4, e5, e6, e7] at i3 ⊢
  clear e1 e2 e3 e4 e5 e6 e7 i1 i2
  rw [show diff b a = b - a from rfl] at i3
  generalize dot (vecProd a b) (vecProd a b) = M at *
  generalize dot (vecProd (vecProd a b) d) p = K at *
  generalize dot (vecProd (vecProd a b) a) p = y at *
  generalize dot (vecProd (vecProd a b) b) p = x at *
  generalize dot (vecProd (vecProd a b) a) d = v at *
  generalize dot (vecProd (vecProd a b) b) d = u at *
  by_contra! hcon
  obtain ⟨⟨-, c1⟩, ⟨c2, -⟩, ⟨-, c3⟩, c4, c5⟩ := hcon
  have g1 : ¬(-x < 0 ∧ -x - u < 0) := fun ⟨a, b⟩ => by
    linarith [c2 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)]
  have g2 : ¬(y < 0 ∧ y + v < 0) := fun ⟨a, b⟩ => by
    linarith [c1 a a (by linarith) b b]
  have g3 : ¬(M < -x + y ∧ M < -x - u + (y + v)) := fun ⟨a, b⟩ => by
    linarith [c3 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)]
  have g4 : ¬(0 < K ∧ y - (y + v) < K ∧ -x - u - -x < K) := fun ⟨a, b, c⟩ => by
    linarith [c4 a (by linarith) (by linarith) (by linarith) (by linarith)]
  have g5 : ¬(K < 0 ∧ K < y - (y + v) ∧ K < -x - u - -x) := fun ⟨a, b, c⟩ => by
    linarith [c5 a (by linarith) (by linarith) (by linarith) (by linarith)]
  clear c1 c2 c3 c4 c5
  rcases plane_cases hM (by linear_combination hK) g1 g2 g3 g4 g5 with
    g | g | g | g | g | g | g | g
  · exact h M (-x) y 0 hM g.1 g.2.1 g.2.2 le_rfl hM.le (by rw [ip]; module)
  · exact h M (-x - u) (y + v) M hM g.1 g.2.1 g.2.2 hM.le le_rfl (by rw [ip, id]; module)
  · exact h (-u) 0 K x (by linarith) le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [ib]; module)
  · exact h u 0 (-K) (-x) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
      (by linarith) (by rw [← neg_inj, neg_add, ← neg_smul, ← neg_smul, neg_neg, ib]; module)
  · exact h v (-K) 0 (-y) (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
      (by linarith) (by rw [← neg_inj, neg_add, ← neg_smul, ← neg_smul, neg_neg, ia]; module)
  · exact h (-v) K 0 y (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
      (by linarith) (by rw [ia]; module)
  · refine h (u - v) (K + u) (-K - v) (-x + y - M) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) ?_
    rw [show (u - v) • p + (-x + y - M) • d = -(-(u - v) • p + (x - y) • d) - M • d by module, i3,
      id]
    module
  · refine h (v - u) (-u - K) (K + v) (M + x - y) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) ?_
    rw [show (v - u) • p + (M + x - y) • d = (-(u - v) • p + (x - y) • d) + M • d by module, i3, id]
    module

/-- A segment and a triangle that is flat, with `b` between the ends of the edge `a`. -/
theorem exists_beside_of_flat {a b p d : Point} (h : Disjoint a b p d) (hd : d ≠ 0)
    (hN : vecProd a b = 0) (h0 : 0 < dot a b) (h1 : dot a b < dot a a) :
    Beside (vecProd a d) a b p d ∨ Beside (vecProd (vecProd a d) a) a b p d ∨
      Beside (vecProd (vecProd a d) d) a b p d ∨ Beside (vecProd (vecProd a p) a) a b p d ∨
      Beside a a b p d := by
  have hA : 0 < dot a a := h0.trans h1
  have n1 : ∀ q, dot (vecProd a b) q = 0 := fun q => by rw [hN]; simp [dot]
  have hb := dot_smul_of_vecProd hN
  by_cases he : vecProd a d = 0
  · have hd' := dot_smul_of_vecProd he
    have hδ : dot a d ≠ 0 := fun h2 => hd (by
      rw [h2, zero_smul] at hd'
      exact (smul_eq_zero.1 hd').resolve_left hA.ne')
    by_cases hg : vecProd a p = 0
    · have hp := dot_smul_of_vecProd hg
      refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      have i1 : dot a d • p = dot a p • d := smul_right_injective Point hA.ne' (by
        change dot a a • dot a d • p = dot a a • dot a p • d
        rw [smul_comm, hp, smul_comm _ _ d, hd', smul_comm])
      by_contra hB
      simp only [Beside, not_or, not_and, not_lt] at hB
      generalize dot a a = A at *
      generalize dot a b = B at *
      generalize dot a p = x at *
      generalize dot a d = y at *
      obtain ⟨c1, c2⟩ := hB
      by_cases g1 : 0 ≤ x ∧ x ≤ A
      · exact h A x 0 0 hA g1.1 le_rfl (by linarith) le_rfl hA.le (by rw [hp]; module)
      by_cases g2 : 0 ≤ x + y ∧ x + y ≤ A
      · exact h A (x + y) 0 A hA g2.1 le_rfl (by linarith) hA.le le_rfl (by rw [hp, hd']; module)
      rcases lt_or_gt_of_ne hδ with hy | hy
      · refine h (-y) 0 0 x (by linarith) le_rfl le_rfl (by linarith) ?_ ?_
          (by rw [neg_smul, i1]; module)
        · by_contra! g
          have := c2 g (by linarith) (by linarith) (by linarith) (by linarith)
          linarith
        · by_contra! g
          have g3 : A < x + y := by
            by_contra! g4
            exact g2 ⟨by linarith, g4⟩
          have := c1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          linarith
      · refine h y 0 0 (-x) hy le_rfl le_rfl (by linarith) ?_ ?_ (by rw [i1]; module)
        · by_contra! g
          have g3 : A < x := by
            by_contra! g4
            exact g1 ⟨by linarith, g4⟩
          have := c1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          linarith
        · by_contra! g
          have := c2 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          linarith
    · refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ?_))))
      have e1 : dot (vecProd (vecProd a p) a) b = dot (vecProd a b) (vecProd a p) := by
        simp only [dot, vecProd]; ring
      have e2 : dot (vecProd (vecProd a p) a) p = dot (vecProd a p) (vecProd a p) := by
        simp only [dot, vecProd]; ring
      have e3 : dot (vecProd (vecProd a p) a) d = dot (vecProd a p) (vecProd a d) := by
        simp only [dot, vecProd]; ring
      have := dot_self_pos hg
      rw [dot_vecProd_right, e1, e2, e3, n1, he, show dot (vecProd a p) 0 = 0 by simp [dot],
        add_zero]
      exact ⟨this, this, this, this, this, this⟩
  · have hE := dot_self_pos he
    have e1 : dot (vecProd a d) b = 0 := by
      rw [show dot (vecProd a d) b = -dot (vecProd a b) d by simp only [dot, vecProd]; ring, n1,
        neg_zero]
    by_cases hp : dot (vecProd a d) p = 0
    · have e2 : dot (vecProd (vecProd a d) a) b = 0 := by
        rw [show dot (vecProd (vecProd a d) a) b = dot (vecProd a b) (vecProd a d) by
          simp only [dot, vecProd]; ring, n1]
      have e3 : dot (vecProd (vecProd a d) a) d = dot (vecProd a d) (vecProd a d) := by
        simp only [dot, vecProd]; ring
      have e4 : dot (vecProd (vecProd a d) d) a = -dot (vecProd a d) (vecProd a d) := by
        simp only [dot, vecProd]; ring
      have e5 : dot a a * dot (vecProd (vecProd a d) d) b =
          -(dot a b * dot (vecProd a d) (vecProd a d)) := by
        have := congrArg (dot (vecProd (vecProd a d) d)) hb
        rw [dot_smul, dot_smul, e4] at this
        rw [this, mul_neg]
      have e6 : dot (vecProd a d) (vecProd a d) • p + (-dot (vecProd (vecProd a d) a) p) • d =
          (-dot (vecProd (vecProd a d) d) p) • a := by
        have : dot (vecProd a d) (vecProd a d) • p + (-dot (vecProd (vecProd a d) a) p) • d =
            (-dot (vecProd (vecProd a d) d) p) • a + dot (vecProd a d) p • vecProd a d := by
          ext <;> simp [dot, vecProd] <;> ring
        rw [this, hp, zero_smul, add_zero]
      have k1 : dot (vecProd (vecProd a d) d) b < 0 := by
        by_contra! hc
        nlinarith [mul_nonneg hA.le hc, mul_pos h0 hE]
      have k2 : -dot (vecProd a d) (vecProd a d) < dot (vecProd (vecProd a d) d) b := by
        by_contra! hc
        nlinarith [mul_le_mul_of_nonneg_left hc hA.le, mul_lt_mul_of_pos_right h1 hE]
      refine Or.inr ?_
      simp only [Beside, dot_vecProd_right, e2, e3, e4, add_zero]
      clear e1 e2 e3 e4 e5 hp
      generalize dot (vecProd a d) (vecProd a d) = E at *
      generalize dot (vecProd (vecProd a d) a) p = y at *
      generalize dot (vecProd (vecProd a d) d) p = x at *
      generalize dot (vecProd (vecProd a d) d) b = z at *
      by_cases g1 : 0 < y
      · exact Or.inl (Or.inl ⟨g1, g1, g1, by linarith, by linarith, by linarith⟩)
      by_cases g2 : y + E < 0
      · exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith, g2, g2, g2⟩)
      by_cases g3 : 0 < x
      · exact Or.inr (Or.inl (Or.inl ⟨g3, by linarith, by linarith, g3, by linarith, by linarith⟩))
      by_cases g4 : x < -E
      · exact Or.inr (Or.inl (Or.inr ⟨by linarith, g4, by linarith, by linarith, g4, by linarith⟩))
      exact (h E (-x) 0 (-y) hE (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
        (by rw [e6]; module)).elim
    · refine Or.inl ?_
      simp only [Beside, dot_vecProd_left, dot_vecProd_right, e1, add_zero]
      rcases lt_or_gt_of_ne hp with hp | hp
      · exact Or.inr ⟨hp, hp, hp, hp, hp, hp⟩
      · exact Or.inl ⟨hp, hp, hp, hp, hp, hp⟩


/-- A functional whose plane through the vertex `0` of a triangle `0 a b` supports it and has the
vector `d` on the other side. -/
def Supports (w a b d : Point) : Prop :=
  (dot w a ≤ 0 ∧ dot w b ≤ 0 ∧ 0 < dot w d) ∨ (0 ≤ dot w a ∧ 0 ≤ dot w b ∧ dot w d < 0)

/-- A vector that does not point into a triangle at one of its vertices. -/
theorem exists_supports {a b d : Point}
    (h : ∀ M U V : ℤ, 0 < M → 0 ≤ U → 0 ≤ V → M • d ≠ U • a + V • b)
    (hab : vecProd a b = 0 → 0 < dot a b) :
    Supports (vecProd a b) a b d ∨ Supports (vecProd (vecProd a b) a) a b d ∨
      Supports (vecProd (vecProd a b) b) a b d ∨ Supports (vecProd (vecProd a d) a) a b d ∨
      Supports a a b d := by
  by_cases hN : vecProd a b = 0
  · have hB := hab hN
    have ha : a ≠ 0 := by
      rintro rfl
      simp [dot] at hB
    have hA := dot_self_pos ha
    by_cases he : vecProd a d = 0
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hA.le, hB.le, ?_⟩))))
      by_contra! hd
      exact h _ _ 0 hA hd le_rfl (by rw [dot_smul_of_vecProd he, zero_smul, add_zero])
    · refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨(dot_vecProd_right _ _).le, ?_, ?_⟩))))
      · rw [show dot (vecProd (vecProd a d) a) b = dot (vecProd a b) (vecProd a d) by
          simp only [dot, vecProd]; ring, hN]
        simp [dot]
      · rw [show dot (vecProd (vecProd a d) a) d = dot (vecProd a d) (vecProd a d) by
          simp only [dot, vecProd]; ring]
        exact dot_self_pos he
  · have hM := dot_self_pos hN
    by_cases hD : dot (vecProd a b) d = 0
    · have i1 : dot (vecProd a b) (vecProd a b) • d =
          (-dot (vecProd (vecProd a b) b) d) • a + dot (vecProd (vecProd a b) a) d • b := by
        have : dot (vecProd a b) (vecProd a b) • d = (-dot (vecProd (vecProd a b) b) d) • a +
            dot (vecProd (vecProd a b) a) d • b + dot (vecProd a b) d • vecProd a b := by
          ext <;> simp [dot, vecProd] <;> ring
        rw [this, hD, zero_smul, add_zero]
      have e1 : dot (vecProd (vecProd a b) a) b = dot (vecProd a b) (vecProd a b) := by
        simp only [dot, vecProd]; ring
      have e2 : dot (vecProd (vecProd a b) b) a = -dot (vecProd a b) (vecProd a b) := by
        simp only [dot, vecProd]; ring
      rcases lt_or_ge (dot (vecProd (vecProd a b) a) d) 0 with hy | hy
      · exact Or.inr (Or.inl (Or.inr ⟨(dot_vecProd_right _ _).ge, e1 ▸ hM.le, hy⟩))
      rcases lt_or_ge 0 (dot (vecProd (vecProd a b) b) d) with hx | hx
      · exact Or.inr (Or.inr (Or.inl (Or.inl
          ⟨by rw [e2]; linarith, (dot_vecProd_right _ _).le, hx⟩)))
      · exact (h _ _ _ hM (neg_nonneg.2 hx) hy i1).elim
    · refine Or.inl ?_
      rw [Supports, dot_vecProd_left, dot_vecProd_right]
      rcases lt_or_gt_of_ne hD with hD | hD
      · exact Or.inr ⟨le_rfl, le_rfl, hD⟩
      · exact Or.inl ⟨le_rfl, le_rfl, hD⟩


/-- The difference of two values. -/
theorem dot_diff (w x y : Point) : dot w (diff x y) = dot w x - dot w y := by
  simp only [dot, diff]; ring

/-- The sign of the functional does not matter. -/
theorem supports_neg {w a b d : Point} : Supports (-w) a b d ↔ Supports w a b d := by
  have : ∀ q, dot (-w) q = -dot w q := fun q => by simp [dot]; ring
  simp only [Supports, this, neg_nonpos, neg_nonneg, neg_pos, neg_lt_zero]
  tauto

/-- **The candidates are enough.** A segment that meets a triangle in nothing but a common end is
separated from it by one of the candidates. -/
theorem exists_separatedBy {A B C P Q : Point} (hPQ : P ≠ Q)
    (hC : vecProd (diff B A) (diff C A) = 0 → 0 < dot (diff B A) (diff C A) ∧
      dot (diff B A) (diff C A) < dot (diff B A) (diff B A))
    (h : ∀ M U V T : ℤ, 0 < M → 0 ≤ U → 0 ≤ V → U + V ≤ M → 0 ≤ T → T ≤ M →
      M • diff P A + T • diff Q P = U • diff B A + V • diff C A →
      (T = 0 ∧ (P = A ∨ P = B)) ∨ (T = M ∧ (Q = A ∨ Q = B))) :
    ∃ w ∈ candidates A B C P Q, SeparatedBy w A B C P Q := by
  have sup : ∀ {w' a b d} w, Supports w' a b d → (w' = w ∨ w' = -w) → Supports w a b d := by
    rintro w' a b d w h1 (rfl | rfl)
    · exact h1
    · exact supports_neg.1 h1
  by_cases hPA : P = A
  · have key : ∀ w ∈ candidates A B C P Q, Supports w (diff B A) (diff C A) (diff Q P) →
        ∃ w ∈ candidates A B C P Q, SeparatedBy w A B C P Q := fun w hw hb => by
      refine ⟨w, hw, Or.inr (Or.inl ⟨Or.inl hPA, ?_⟩)⟩
      subst hPA
      simp only [Supports, dot_diff] at hb
      omega
    have h0 : diff P A = 0 := by simp [diff, hPA]
    rcases exists_supports (a := diff B A) (b := diff C A) (d := diff Q P)
      (fun M U V hM hU hV e => by
        have := h (M + U + V + 1) U V M (by linarith) hU hV (by linarith) hM.le (by linarith)
          (by rw [h0, smul_zero, zero_add, e])
        omega) (fun h1 => (hC h1).1) with h1 | h1 | h1 | h1 | h1 <;>
      exact key _ (by simp [candidates]) h1
  -- the triangle seen from its vertex `B`
  have hB : diff A B = -diff B A := by simp [diff]
  have hCB : diff C B = diff C A - diff B A := by simp [diff]
  have hQP : diff P Q = -diff Q P := by simp [diff]
  have hcross : vecProd (diff A B) (diff C B) = -vecProd (diff B A) (diff C A) := by
    rw [hB, hCB]
    ext <;> simp [vecProd] <;> ring
  have hC' : vecProd (diff A B) (diff C B) = 0 → 0 < dot (diff A B) (diff C B) := fun h1 => by
    have h2 := (hC (neg_eq_zero.1 (hcross ▸ h1))).2
    rw [hB, hCB, show dot (-diff B A) (diff C A - diff B A) =
      dot (diff B A) (diff B A) - dot (diff B A) (diff C A) by simp [dot]; ring]
    linarith
  by_cases hPB : P = B
  · have key : ∀ w ∈ candidates A B C P Q, Supports w (diff A B) (diff C B) (diff Q P) →
        ∃ w ∈ candidates A B C P Q, SeparatedBy w A B C P Q := fun w hw hb => by
      refine ⟨w, hw, Or.inr (Or.inl ⟨Or.inr hPB, ?_⟩)⟩
      subst hPB
      simp only [Supports, dot_diff] at hb
      omega
    have h0 : diff P A = diff B A := by rw [hPB]
    rcases exists_supports (a := diff A B) (b := diff C B) (d := diff Q P)
      (fun M U V hM hU hV e => by
        have := h (M + U + V + 1) (M + 1) V M (by linarith) (by linarith) hV (by linarith) hM.le
          (by linarith) (by rw [h0, e, hB, hCB]; module)
        omega) hC' with h1 | h1 | h1 | h1 | h1
    · exact key _ (by simp [candidates]) (sup (vecProd (diff B A) (diff C A)) h1 (Or.inr hcross))
    · exact key _ (by simp [candidates]) (sup (vecProd (vecProd (diff B A) (diff C A)) (diff B A))
        h1 (Or.inl (by rw [hcross, hB, neg_vecProd, vecProd_neg, neg_neg])))
    · exact key _ (by simp [candidates]) (sup (vecProd (vecProd (diff B A) (diff C A)) (diff C B))
        h1 (Or.inr (by rw [hcross, neg_vecProd])))
    · exact key _ (by simp [candidates]) (sup (vecProd (vecProd (diff B A) (diff Q P)) (diff B A))
        h1 (Or.inl (by rw [hB, neg_vecProd, neg_vecProd, vecProd_neg, neg_neg])))
    · exact key _ (by simp [candidates]) (sup (diff B A) h1 (Or.inr hB))
  by_cases hQA : Q = A
  · have key : ∀ w ∈ candidates A B C P Q, Supports w (diff B A) (diff C A) (diff P Q) →
        ∃ w ∈ candidates A B C P Q, SeparatedBy w A B C P Q := fun w hw hb => by
      refine ⟨w, hw, Or.inr (Or.inr ⟨Or.inl hQA, ?_⟩)⟩
      subst hQA
      simp only [Supports, dot_diff] at hb
      omega
    have h0 : diff P A = diff P Q := by rw [hQA]
    rcases exists_supports (a := diff B A) (b := diff C A) (d := diff P Q)
      (fun M U V hM hU hV e => by
        have := h (M + U + V + 1) U V (U + V + 1) (by linarith) hU hV (by linarith) (by linarith)
          (by linarith) (by rw [← e, h0, hQP]; module)
        omega) (fun h1 => (hC h1).1) with h1 | h1 | h1 | h1 | h1
    · exact key _ (by simp [candidates]) h1
    · exact key _ (by simp [candidates]) h1
    · exact key _ (by simp [candidates]) h1
    · exact key _ (by simp [candidates]) (sup (vecProd (vecProd (diff B A) (diff Q P)) (diff B A))
        h1 (Or.inr (by rw [hQP, vecProd_neg, neg_vecProd])))
    · exact key _ (by simp [candidates]) h1
  by_cases hQB : Q = B
  · have key : ∀ w ∈ candidates A B C P Q, Supports w (diff A B) (diff C B) (diff P Q) →
        ∃ w ∈ candidates A B C P Q, SeparatedBy w A B C P Q := fun w hw hb => by
      refine ⟨w, hw, Or.inr (Or.inr ⟨Or.inr hQB, ?_⟩)⟩
      subst hQB
      simp only [Supports, dot_diff] at hb
      omega
    have h0 : diff P A = diff P Q + diff B A := by rw [hQB]; simp [diff]
    rcases exists_supports (a := diff A B) (b := diff C B) (d := diff P Q)
      (fun M U V hM hU hV e => by
        have := h (M + U + V + 1) (M + 1) V (U + V + 1) (by linarith) (by linarith) hV (by linarith)
          (by linarith) (by linarith) (by
            rw [h0, show diff Q P = -diff P Q by rw [hQP, neg_neg],
              show (M + U + V + 1) • (diff P Q + diff B A) + (U + V + 1) • -diff P Q =
                M • diff P Q + (M + U + V + 1) • diff B A by module, e, hB, hCB]
            module)
        omega) hC' with h1 | h1 | h1 | h1 | h1
    · exact key _ (by simp [candidates]) (sup (vecProd (diff B A) (diff C A)) h1 (Or.inr hcross))
    · exact key _ (by simp [candidates]) (sup (vecProd (vecProd (diff B A) (diff C A)) (diff B A))
        h1 (Or.inl (by rw [hcross, hB, neg_vecProd, vecProd_neg, neg_neg])))
    · exact key _ (by simp [candidates]) (sup (vecProd (vecProd (diff B A) (diff C A)) (diff C B))
        h1 (Or.inr (by rw [hcross, neg_vecProd])))
    · exact key _ (by simp [candidates]) (sup (vecProd (vecProd (diff B A) (diff Q P)) (diff B A))
        h1 (Or.inr (by rw [hB, hQP]; simp only [neg_vecProd, vecProd_neg, neg_neg])))
    · exact key _ (by simp [candidates]) (sup (diff B A) h1 (Or.inr hB))
  have hdis : Disjoint (diff B A) (diff C A) (diff P A) (diff Q P) :=
    fun M U V T h1 h2 h3 h4 h5 h6 h7 => by
      simpa [hPA, hPB, hQA, hQB] using h M U V T h1 h2 h3 h4 h5 h6 h7
  have key : ∀ w ∈ candidates A B C P Q, Beside w (diff B A) (diff C A) (diff P A) (diff Q P) →
      ∃ w ∈ candidates A B C P Q, SeparatedBy w A B C P Q := fun w hw hb => by
    refine ⟨w, hw, Or.inl ?_⟩
    rw [beside_iff]
    simp only [Beside, dot_diff] at hb
    omega
  have hc : diff (diff C A) (diff B A) = diff C B := by
    simp [diff]
  by_cases hN : vecProd (diff B A) (diff C A) = 0
  · rcases exists_beside_of_flat hdis (fun h0 => hPQ (by
      simp only [diff, Prod.mk_eq_zero, sub_eq_zero] at h0
      exact (Prod.ext h0.1 (Prod.ext h0.2.1 h0.2.2)).symm)) hN (hC hN).1 (hC hN).2 with
      h1 | h1 | h1 | h1 | h1 <;> exact key _ (by simp [candidates]) h1
  by_cases hD : dot (vecProd (diff B A) (diff C A)) (diff Q P) = 0
  · by_cases hp : dot (vecProd (diff B A) (diff C A)) (diff P A) = 0
    · rcases exists_beside_of_coplanar hdis (dot_self_pos hN) hD hp with h1 | h1 | h1 | h1 <;>
        exact key _ (by simp [candidates, hc]) h1
    · refine key _ (by simp [candidates]) (?_ : Beside (vecProd (diff B A) (diff C A)) _ _ _ _)
      simp only [Beside, dot_vecProd_left, dot_vecProd_right, hD, add_zero]
      rcases lt_or_gt_of_ne hp with hp | hp
      · exact Or.inr ⟨hp, hp, hp, hp, hp, hp⟩
      · exact Or.inl ⟨hp, hp, hp, hp, hp, hp⟩
  · rcases exists_beside_of_transversal hdis hD with h1 | h1 | h1 | h1 <;>
      exact key _ (by simp [candidates, hc]) h1

end Published3.Links.PolygonSteps
