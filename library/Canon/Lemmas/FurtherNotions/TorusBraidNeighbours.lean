/-
The cross relation of the elliptic braid group at every pair of neighbouring points.
-/
import Canon.Topology.EllipticBraid.Presentation

/-!
# Neighbouring cycles of the elliptic braid group

The presentation of the elliptic braid group has the cross relation `X_1 Y_2 = Y_2 X_1 T_1²` at the
first two points. It follows at all neighbours: `X_i Y_{i+1} = Y_{i+1} X_i T_i²`, for any number of
points.
-/

namespace EllipticBraid.TorusBraidGroup

variable {n : ℕ}

private theorem mk_eq {a b : FreeGroup (Generator n)} (h : rel a b ∈ relators n) :
    PresentedGroup.mk (relators n) a = PresentedGroup.mk _ b := by
  have := PresentedGroup.one_of_mem h
  rwa [rel, map_mul, map_inv, mul_inv_eq_one] at this

/-- The step from the pair `(i, i + 1)` to the pair `(i + 1, i + 2)`: here `s`, `r` are `T_i`,
`T_{i+1}`, the elements `x`, `y` are `X_i`, `Y_{i+1}`, and `x'`, `y'` are `X_{i+1}`, `Y_{i+2}`. -/
private theorem cross_step {G : Type*} [Group G] {s r x y x' y' : G} (hb : s * r * s = r * s * r)
    (hx : r * x = x * r) (hy : s * y' = y' * s) (hx' : s * x * s = x') (hy' : r * y * r = y')
    (h : x * y = y * x * s ^ 2) : x' * y' = y' * x' * r ^ 2 := by
  have hs : s ^ 2 * r * s = r * s * r ^ 2 := by
    calc s ^ 2 * r * s = s * (s * r * s) := by simp only [pow_two, mul_assoc]
      _ = s * (r * s * r) := by rw [hb]
      _ = s * r * s * r := by simp only [mul_assoc]
      _ = r * s * r ^ 2 := by rw [hb, pow_two, mul_assoc _ r r]
  calc x' * y' = s * x * (r * y * r) * s := by rw [← hx', mul_assoc (s * x), hy, hy', mul_assoc,
        mul_assoc, mul_assoc]
    _ = s * (x * r) * y * r * s := by simp only [mul_assoc]
    _ = s * r * (x * y) * r * s := by rw [← hx]; simp only [mul_assoc]
    _ = s * r * y * x * (s ^ 2 * r * s) := by rw [h]; simp only [mul_assoc]
    _ = s * r * y * (x * r) * s * r ^ 2 := by rw [hs]; simp only [mul_assoc]
    _ = s * (r * y * r) * x * s * r ^ 2 := by rw [← hx]; simp only [mul_assoc]
    _ = y' * x' * r ^ 2 := by rw [hy', hy, ← hx']; simp only [mul_assoc]

/-- The cross relation of neighbouring points: `X_i Y_{i+1} = Y_{i+1} X_i T_i²`. -/
theorem x_mul_y_neighbour (i : Fin (n - 1)) (a b : Fin n) (ha : (a : ℕ) = i)
    (hb : (b : ℕ) = i + 1) : X a * Y b = Y b * X a * T i ^ 2 := by
  obtain ⟨i, hi⟩ := i
  induction i generalizing a b with
  | zero =>
    have h := mk_eq (n := n) (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨⟨0, hi⟩, a, b, rfl, ha, hb, rfl⟩)
    simp only [map_mul, map_pow] at h
    exact h
  | succ i ih =>
    have hT := mk_eq (n := n) (Or.inr <| Or.inr <| Or.inl ⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, rfl, rfl⟩)
    have hX := mk_eq (n := n) (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨⟨i + 1, hi⟩, ⟨i, by omega⟩, by simp, by simp; omega, Or.inl rfl⟩)
    have hY := mk_eq (n := n) (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨⟨i, by omega⟩, b, by simp at hb ⊢; omega, by simp at hb ⊢; omega, Or.inr rfl⟩)
    have hXa := mk_eq (n := n) (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨⟨i, by omega⟩, ⟨i, by omega⟩, a, rfl, ha, Or.inl rfl⟩)
    have hYb := mk_eq (n := n) (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨⟨i + 1, hi⟩, a, b, ha, hb, Or.inr rfl⟩)
    simp only [map_mul] at hT hX hY hXa hYb
    exact cross_step hT hX hY hXa hYb (ih ⟨i, by omega⟩ a (by omega) rfl ha)

end EllipticBraid.TorusBraidGroup
