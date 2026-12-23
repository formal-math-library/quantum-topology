/-
The nilHecke relations read from the other end of the strands, and the two idempotents of the
longest word.
-/
import Canon.Lemmas.KLR.NilHeckeDrag

/-!
# The flipped nilHecke relations

Let `X a`, `T a` satisfy the relations of the nilHecke ring on `n` strands
(`KLRAlgebra.IsNilHecke`).  Numbering the strands from the other end, the dots
`X (n - 1 - a)` and the opposites `-T (n - 2 - a)` of the crossings satisfy them again
(`KLRAlgebra.IsNilHecke.flip`).  The idempotent `nilStair * nilLong` of the longest word and the
one of the flipped relations absorb each other, each from the left
(`KLRAlgebra.IsNilHecke.stair_mul_long_mul_flip`,
`KLRAlgebra.IsNilHecke.flip_mul_stair_mul_long`), so they have the same image up to
isomorphism.

A map `M` that reverses products and keeps `1`, such as taking mates under a duality, sends the
staircase of dots to the staircase of the images of the dots
(`KLRAlgebra.map_nilStair_of_antiHom`), an ascending product of crossings to the descending
product of their images (`KLRAlgebra.map_nilCycUp_of_antiHom`), and the product of the crossings
of a nilHecke ring along the longest word to the same product of the images
(`KLRAlgebra.IsNilHecke.map_nilLong_of_antiHom`). If it sends the dots and crossings to the dots
and the opposites of the crossings of a second nilHecke ring, read from the other end, then the
image of the idempotent `nilLong * nilStair` and the idempotent `nilStair * nilLong` of the second
ring absorb each other (`KLRAlgebra.IsNilHecke.stair_mul_long_mul_map`,
`KLRAlgebra.IsNilHecke.map_mul_stair_mul_long`).
-/

namespace KLRAlgebra

variable {A : Type*} [Ring A] {X T : ℕ → A} {n : ℕ}

section Congr

/-- The product `nilDots X j` only depends on the first `j` dots. -/
theorem nilDots_congr {Y : ℕ → A} {j : ℕ} (hXY : ∀ a, a < j → X a = Y a) :
    nilDots X j = nilDots Y j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [nilDots_succ, nilDots_succ, ih fun a ha => hXY a (by omega), hXY j (by omega)]

/-- The staircase `nilStair X m` only depends on the dots `X a` with `a + 1 < m`. -/
theorem nilStair_congr {Y : ℕ → A} {m : ℕ} (hXY : ∀ a, a + 1 < m → X a = Y a) :
    nilStair X m = nilStair Y m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [nilStair_succ, nilStair_succ, ih fun a ha => hXY a (by omega),
      nilDots_congr fun a ha => hXY a (by omega)]

/-- The product `nilCyc T j` only depends on the first `j` crossings. -/
theorem nilCyc_congr {U : ℕ → A} {j : ℕ} (hTU : ∀ a, a < j → T a = U a) :
    nilCyc T j = nilCyc U j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [nilCyc_succ, nilCyc_succ, ih fun a ha => hTU a (by omega), hTU j (by omega)]

/-- The product `nilLong T m` only depends on the crossings `T a` with `a + 1 < m`. -/
theorem nilLong_congr {U : ℕ → A} {m : ℕ} (hTU : ∀ a, a + 1 < m → T a = U a) :
    nilLong T m = nilLong U m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [nilLong_succ, nilLong_succ, ih fun a ha => hTU a (by omega),
      nilCyc_congr fun a ha => hTU a (by omega)]

end Congr

namespace IsNilHecke

/-- The relations of the nilHecke ring, read from the other end of the `n` strands: the dots
`X (n - 1 - a)` and the opposites `-T (n - 2 - a)` of the crossings satisfy them. -/
theorem flip (h : IsNilHecke X T n) :
    IsNilHecke (fun a => X (n - 1 - a)) (fun a => -T (n - 2 - a)) n where
  dot_comm a b _ _ := h.dot_comm _ _ (by omega) (by omega)
  cross_sq a ha := by
    rw [neg_mul_neg]
    exact h.cross_sq _ (by omega)
  cross_comm a b hab hb := by
    rw [neg_mul_neg, neg_mul_neg]
    exact (h.cross_comm (n - 2 - b) (n - 2 - a) (by omega) (by omega)).symm
  cross_dot a b ha hb hba hba' := by
    rw [neg_mul, mul_neg]
    exact congrArg Neg.neg (h.cross_dot (n - 2 - a) (n - 1 - b) (by omega) (by omega) (by omega)
      (by omega))
  cross_dot_lo a ha := by
    have h1 := h.dot_cross_lo (n - 2 - a) (by omega)
    have h2 : n - 1 - a = n - 2 - a + 1 := by omega
    have h3 : n - 1 - (a + 1) = n - 2 - a := by omega
    simp only [h2, h3]
    rw [mul_neg, h1, neg_mul, neg_add, neg_add_cancel_right]
  dot_cross_lo a ha := by
    have h1 := h.cross_dot_lo (n - 2 - a) (by omega)
    have h2 : n - 1 - a = n - 2 - a + 1 := by omega
    have h3 : n - 1 - (a + 1) = n - 2 - a := by omega
    simp only [h2, h3]
    rw [neg_mul, h1, mul_neg, neg_add, neg_add_cancel_right]
  braid a ha := by
    have h1 := h.braid (n - 2 - (a + 1)) (by omega)
    have h2 : n - 2 - (a + 1) + 1 = n - 2 - a := by omega
    rw [h2] at h1
    simp only [neg_mul, mul_neg, neg_neg]
    exact congrArg Neg.neg h1.symm

/-- The idempotent of the longest word absorbs, on its right, the idempotent of the flipped
relations. -/
theorem stair_mul_long_mul_flip (h : IsNilHecke X T n) :
    nilStair X n * nilLong T n *
        (nilStair (fun a => X (n - 1 - a)) n * nilLong (fun a => -T (n - 2 - a)) n) =
      nilStair X n * nilLong T n := by
  have h1 := h.flip.mul_nilStair_mul_nilLong le_rfl (nilStair X n * nilLong T n) fun a ha => by
    rw [mul_neg, mul_assoc, h.nilLong_mul_cross (by omega) le_rfl, mul_zero, neg_zero]
  rw [← mul_assoc, h1]

/-- The idempotent of the flipped relations absorbs, on its right, the idempotent of the
longest word. -/
theorem flip_mul_stair_mul_long (h : IsNilHecke X T n) :
    nilStair (fun a => X (n - 1 - a)) n * nilLong (fun a => -T (n - 2 - a)) n *
        (nilStair X n * nilLong T n) =
      nilStair (fun a => X (n - 1 - a)) n * nilLong (fun a => -T (n - 2 - a)) n := by
  have h1 := h.mul_nilStair_mul_nilLong le_rfl
    (nilStair (fun a => X (n - 1 - a)) n * nilLong (fun a => -T (n - 2 - a)) n) fun a ha => by
      have h2 := h.flip.nilLong_mul_cross (a := n - 2 - a) (by omega) le_rfl
      have h3 : n - 2 - (n - 2 - a) = a := by omega
      simp only [h3, mul_neg, neg_eq_zero] at h2
      rw [mul_assoc, h2, mul_zero]
  rw [← mul_assoc, h1]

end IsNilHecke

section AntiHom

variable {B : Type*} [Ring B] (M : A → B) (hM : ∀ x y, M (x * y) = M y * M x)

include hM

/-- A map that reverses products and keeps `1` sends the ascending product of the first `j`
crossings to the descending product of their images. -/
theorem map_nilCycUp_of_antiHom (hM1 : M 1 = 1) (T : ℕ → A) (j : ℕ) :
    M (nilCycUp T j) = nilCyc (fun a => M (T a)) j := by
  induction j with
  | zero => exact hM1
  | succ j ih => rw [nilCycUp_succ, hM, ih, nilCyc_succ]

/-- A map that reverses products and keeps `1` sends a product of commuting dots to the
product of their images. -/
theorem map_nilDots_of_antiHom (hM1 : M 1 = 1)
    (hX : ∀ a b, a < n → b < n → X a * X b = X b * X a) {j : ℕ} (hj : j ≤ n) :
    M (nilDots X j) = nilDots (fun a => M (X a)) j := by
  induction j with
  | zero => exact hM1
  | succ j ih =>
    have hc : ∀ i, i ≤ j → M (X j) * nilDots (fun a => M (X a)) i =
        nilDots (fun a => M (X a)) i * M (X j) := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ihi =>
        rw [nilDots_succ, ← mul_assoc, ihi (by omega), mul_assoc, mul_assoc, ← hM, ← hM,
          hX j i (by omega) (by omega)]
    rw [nilDots_succ, hM, ih (by omega), hc j le_rfl, nilDots_succ]

/-- A map that reverses products and keeps `1` sends the staircase of commuting dots to the
staircase of their images. -/
theorem map_nilStair_of_antiHom (hM1 : M 1 = 1)
    (hX : ∀ a b, a < n → b < n → X a * X b = X b * X a) :
    M (nilStair X n) = nilStair (fun a => M (X a)) n := by
  have hY : ∀ a b, a < n → b < n → M (X a) * M (X b) = M (X b) * M (X a) := by
    intro a b ha hb
    rw [← hM, ← hM, hX a b ha hb]
  have hdd : ∀ i j, i ≤ n → j ≤ n →
      nilDots (fun a => M (X a)) i * nilDots (fun a => M (X a)) j =
        nilDots (fun a => M (X a)) j * nilDots (fun a => M (X a)) i := by
    intro i j hi hj
    induction i with
    | zero => simp
    | succ i ihi =>
      have hc : ∀ l, l ≤ n → M (X i) * nilDots (fun a => M (X a)) l =
          nilDots (fun a => M (X a)) l * M (X i) := by
        intro l hl
        induction l with
        | zero => simp
        | succ l ihl =>
          rw [nilDots_succ, ← mul_assoc, ihl (by omega), mul_assoc, mul_assoc,
            hY i l (by omega) (by omega)]
      rw [nilDots_succ, mul_assoc, hc j hj, ← mul_assoc, ihi (by omega), mul_assoc]
  have key : ∀ m, m ≤ n → M (nilStair X m) = nilStair (fun a => M (X a)) m ∧
      ∀ j, j ≤ n → nilDots (fun a => M (X a)) j * nilStair (fun a => M (X a)) m =
        nilStair (fun a => M (X a)) m * nilDots (fun a => M (X a)) j := by
    intro m hm
    induction m with
    | zero => exact ⟨hM1, fun j _ => by simp⟩
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      refine ⟨?_, fun j hj => ?_⟩
      · rw [nilStair_succ, hM, ih1, map_nilDots_of_antiHom M hM hM1 hX (by omega),
          ← ih2 m (by omega), nilStair_succ]
      · rw [nilStair_succ, ← mul_assoc, hdd j m hj (by omega), mul_assoc, ih2 j hj, mul_assoc]
  exact (key n le_rfl).1

/-- A map that reverses products and keeps `1` sends the product of the crossings of a nilHecke
ring along the longest word to the same product of their images. -/
theorem IsNilHecke.map_nilLong_of_antiHom (h : IsNilHecke X T n) (hM1 : M 1 = 1) :
    M (nilLong T n) = nilLong (fun a => M (T a)) n := by
  have key : ∀ m, m ≤ n → M (nilLong T m) = nilLong (fun a => M (T a)) m := by
    intro m hm
    induction m with
    | zero => exact hM1
    | succ m ih =>
      rw [h.nilLong_succ_eq_nilCycUp_mul hm, hM, ih (by omega),
        map_nilCycUp_of_antiHom M hM hM1, nilLong_succ]
  exact key n le_rfl

variable {X' T' : ℕ → B}

/-- Let `M` reverse products, keep `1` and send the dots `X a` and the crossings `T a` of a
nilHecke ring to the dots `X' (n - 1 - a)` and to the opposites `-T' (n - 2 - a)` of the
crossings of a second family. Then it sends the idempotent `nilLong T n * nilStair X n` to the
idempotent `nilStair * nilLong` of the second family read from the other end. -/
theorem IsNilHecke.map_long_mul_stair_of_antiHom (h : IsNilHecke X T n) (hM1 : M 1 = 1)
    (hMX : ∀ a, a < n → M (X a) = X' (n - 1 - a))
    (hMT : ∀ a, a + 1 < n → M (T a) = -T' (n - 2 - a)) :
    M (nilLong T n * nilStair X n) =
      nilStair (fun a => X' (n - 1 - a)) n * nilLong (fun a => -T' (n - 2 - a)) n := by
  rw [hM, map_nilStair_of_antiHom M hM hM1 h.dot_comm, h.map_nilLong_of_antiHom M hM hM1,
    nilStair_congr fun a ha => hMX a (by omega), nilLong_congr hMT]

/-- Let `M` reverse products, keep `1` and send the dots `X a` and the crossings `T a` of a
nilHecke ring to the dots `X' (n - 1 - a)` and to the opposites `-T' (n - 2 - a)` of the
crossings of a second nilHecke ring. Then the idempotent `nilStair X' n * nilLong T' n`
absorbs, on its right, the image of the idempotent `nilLong T n * nilStair X n`. -/
theorem IsNilHecke.stair_mul_long_mul_map (h : IsNilHecke X T n) (h' : IsNilHecke X' T' n)
    (hM1 : M 1 = 1) (hMX : ∀ a, a < n → M (X a) = X' (n - 1 - a))
    (hMT : ∀ a, a + 1 < n → M (T a) = -T' (n - 2 - a)) :
    nilStair X' n * nilLong T' n * M (nilLong T n * nilStair X n) =
      nilStair X' n * nilLong T' n := by
  rw [h.map_long_mul_stair_of_antiHom M hM hM1 hMX hMT, h'.stair_mul_long_mul_flip]

/-- In the same situation, the image of the idempotent `nilLong T n * nilStair X n` absorbs,
on its right, the idempotent `nilStair X' n * nilLong T' n`. -/
theorem IsNilHecke.map_mul_stair_mul_long (h : IsNilHecke X T n) (h' : IsNilHecke X' T' n)
    (hM1 : M 1 = 1) (hMX : ∀ a, a < n → M (X a) = X' (n - 1 - a))
    (hMT : ∀ a, a + 1 < n → M (T a) = -T' (n - 2 - a)) :
    M (nilLong T n * nilStair X n) * (nilStair X' n * nilLong T' n) =
      M (nilLong T n * nilStair X n) := by
  rw [h.map_long_mul_stair_of_antiHom M hM hM1 hMX hMT, h'.flip_mul_stair_mul_long]

end AntiHom

end KLRAlgebra
