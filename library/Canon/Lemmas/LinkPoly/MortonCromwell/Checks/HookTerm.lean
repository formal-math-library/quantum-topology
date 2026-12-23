import Canon.Lemmas.LinkPoly.MortonCromwell.Model
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.HookClosing
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.HookCrossing

/-!
# The diagonal term of the difference on the hook, checked by the kernel
-/

namespace LinkPoly.MortonCromwell

open Sparse

/-- The contribution of the labels `j % 20`, `j / 20` of the two closed strands to the diagonal
term. -/
noncomputable def hookTerm (j : ℕ) : ℕ :=
  colourWeight (j % 20) * colourWeight (j / 20) *
    diagonalTerm 20 13 tailWord (tableCol Tables.hookCross 20) (tableCol Tables.hookCrossInv 20)
      (tableCol Tables.hookCrossSq 20) (tableCol Tables.hookDiff 20) (20 * j) % 101

/-- The sum of the contributions of the labels from `lo` to `lo + n - 1`. -/
noncomputable def hookTermSum (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (hookTermSum lo n + hookTerm (lo + n)) % 101

/-- A sum of contributions is a residue. -/
theorem hookTermSum_lt (lo : ℕ) : ∀ n, hookTermSum lo n < 101
  | 0 => Nat.succ_pos 100
  | _ + 1 => Nat.mod_lt _ (by decide)

/-- Sums of contributions of adjacent ranges add up. -/
theorem hookTermSum_add (lo n : ℕ) :
    ∀ m, hookTermSum lo (n + m) = (hookTermSum lo n + hookTermSum (lo + n) m) % 101
  | 0 => (Nat.mod_eq_of_lt (hookTermSum_lt lo n)).symm
  | m + 1 => by
    show (hookTermSum lo (n + m) + hookTerm (lo + (n + m))) % 101 =
      (hookTermSum lo n + (hookTermSum (lo + n) m + hookTerm (lo + n + m)) % 101) % 101
    rw [hookTermSum_add lo n m, add_assoc lo n m]
    omega

/-- The contributions of the labels 0 to 24. -/
theorem hookTermSum_checked0 : hookTermSum 0 25 = 0 := by
  decide +kernel

/-- The contributions of the labels 25 to 49. -/
theorem hookTermSum_checked1 : hookTermSum 25 25 = 32 := by
  decide +kernel

/-- The contributions of the labels 50 to 74. -/
theorem hookTermSum_checked2 : hookTermSum 50 25 = 44 := by
  decide +kernel

/-- The contributions of the labels 75 to 99. -/
theorem hookTermSum_checked3 : hookTermSum 75 25 = 77 := by
  decide +kernel

/-- The contributions of the labels 100 to 124. -/
theorem hookTermSum_checked4 : hookTermSum 100 25 = 22 := by
  decide +kernel

/-- The contributions of the labels 125 to 149. -/
theorem hookTermSum_checked5 : hookTermSum 125 25 = 21 := by
  decide +kernel

/-- The contributions of the labels 150 to 174. -/
theorem hookTermSum_checked6 : hookTermSum 150 25 = 77 := by
  decide +kernel

/-- The contributions of the labels 175 to 199. -/
theorem hookTermSum_checked7 : hookTermSum 175 25 = 52 := by
  decide +kernel

/-- The contributions of the labels 200 to 224. -/
theorem hookTermSum_checked8 : hookTermSum 200 25 = 8 := by
  decide +kernel

/-- The contributions of the labels 225 to 249. -/
theorem hookTermSum_checked9 : hookTermSum 225 25 = 70 := by
  decide +kernel

/-- The contributions of the labels 250 to 274. -/
theorem hookTermSum_checked10 : hookTermSum 250 25 = 32 := by
  decide +kernel

/-- The contributions of the labels 275 to 299. -/
theorem hookTermSum_checked11 : hookTermSum 275 25 = 3 := by
  decide +kernel

/-- The contributions of the labels 300 to 324. -/
theorem hookTermSum_checked12 : hookTermSum 300 25 = 15 := by
  decide +kernel

/-- The contributions of the labels 325 to 349. -/
theorem hookTermSum_checked13 : hookTermSum 325 25 = 82 := by
  decide +kernel

/-- The contributions of the labels 350 to 374. -/
theorem hookTermSum_checked14 : hookTermSum 350 25 = 78 := by
  decide +kernel

/-- The contributions of the labels 375 to 399. -/
theorem hookTermSum_checked15 : hookTermSum 375 25 = 62 := by
  decide +kernel

/-- The total of the contributions is not zero. -/
theorem hookTermSum_checked : hookTermSum 0 400 = 69 := by
  rw [show 400 = 375 + 25 from rfl, hookTermSum_add 0 375 25, Nat.zero_add,
    hookTermSum_checked15]
  rw [show 375 = 350 + 25 from rfl, hookTermSum_add 0 350 25, Nat.zero_add,
    hookTermSum_checked14]
  rw [show 350 = 325 + 25 from rfl, hookTermSum_add 0 325 25, Nat.zero_add,
    hookTermSum_checked13]
  rw [show 325 = 300 + 25 from rfl, hookTermSum_add 0 300 25, Nat.zero_add,
    hookTermSum_checked12]
  rw [show 300 = 275 + 25 from rfl, hookTermSum_add 0 275 25, Nat.zero_add,
    hookTermSum_checked11]
  rw [show 275 = 250 + 25 from rfl, hookTermSum_add 0 250 25, Nat.zero_add,
    hookTermSum_checked10]
  rw [show 250 = 225 + 25 from rfl, hookTermSum_add 0 225 25, Nat.zero_add,
    hookTermSum_checked9]
  rw [show 225 = 200 + 25 from rfl, hookTermSum_add 0 200 25, Nat.zero_add,
    hookTermSum_checked8]
  rw [show 200 = 175 + 25 from rfl, hookTermSum_add 0 175 25, Nat.zero_add,
    hookTermSum_checked7]
  rw [show 175 = 150 + 25 from rfl, hookTermSum_add 0 150 25, Nat.zero_add,
    hookTermSum_checked6]
  rw [show 150 = 125 + 25 from rfl, hookTermSum_add 0 125 25, Nat.zero_add,
    hookTermSum_checked5]
  rw [show 125 = 100 + 25 from rfl, hookTermSum_add 0 100 25, Nat.zero_add,
    hookTermSum_checked4]
  rw [show 100 = 75 + 25 from rfl, hookTermSum_add 0 75 25, Nat.zero_add,
    hookTermSum_checked3]
  rw [show 75 = 50 + 25 from rfl, hookTermSum_add 0 50 25, Nat.zero_add,
    hookTermSum_checked2]
  rw [show 50 = 25 + 25 from rfl, hookTermSum_add 0 25 25, Nat.zero_add,
    hookTermSum_checked1]
  rw [hookTermSum_checked0]

end LinkPoly.MortonCromwell
