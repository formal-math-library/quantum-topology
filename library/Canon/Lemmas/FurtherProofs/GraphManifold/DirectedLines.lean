/-
Families of words with multiplicities as families of lines with directions.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LineFamilies
import Canon.Lemmas.FurtherProofs.GraphManifold.WordCount
import Canon.Lemmas.FurtherProofs.GraphManifold.WordRays

/-!
# Lines with directions

The words of a family have ranks and multiplicities of at most these absolute values.  A word is
read forwards or backwards if the multiplicity is the rank or its negative, and both ways otherwise.
The numbers of linked pairs of two families, with the ranks, add up to the absolute value of their
intersection number exactly when all passages of the lines have the same sign.

## Main definitions

* `Words.directedLines`: the lines of words with ranks and multiplicities.

## Main results

* `Words.exists_isOneWay_iff`: linked pairs and the intersection number.
-/

open Finset

namespace FurtherProofs.GraphManifold

/-- Numbers with bounds on their absolute values reach the sum of the bounds if all of them have one
sign and reach their bounds. -/
theorem sum_add_eq_abs_sum_iff {ι : Type*} [Fintype ι] {x y : ι → ℤ} (h : ∀ i, |x i| ≤ y i) {e : ℤ}
    (he : 0 ≤ e) : ∑ i, y i + e = |∑ i, x i| ↔ e = 0 ∧ ∃ ε : ℤˣ, ∀ i, y i = ε * x i := by
  constructor
  · intro hsum
    obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, |∑ i, x i| = ε * ∑ i, x i := by
      rcases abs_choice (∑ i, x i) with h | h
      · exact ⟨1, by rw [h]; simp⟩
      · exact ⟨-1, by rw [h]; simp⟩
    have hle : ∀ i ∈ univ, (0 : ℤ) ≤ y i - ε * x i := fun i _ => by
      have h1 := abs_le.1 (h i)
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> linarith
    have h0 : ∑ i, (y i - ε * x i) + e = 0 := by
      rw [sum_sub_distrib, ← mul_sum, ← hε]
      linarith
    have h1 := sum_nonneg hle
    exact ⟨by linarith, ε, fun i => sub_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg hle).1 (by linarith) i (mem_univ i))⟩
  · rintro ⟨rfl, ε, hε⟩
    rw [add_zero, sum_congr rfl fun i _ => hε i, ← mul_sum]
    have h1 : (0 : ℤ) ≤ ε * ∑ i, x i := by
      rw [mul_sum]
      exact sum_nonneg fun i _ => hε i ▸ (abs_nonneg _).trans (h i)
    rw [← abs_of_nonneg h1, abs_mul, Int.abs_eq_natAbs (ε : ℤ), Int.units_natAbs]
    simp

/-- The signs with which two kinds of pairs count. -/
theorem mul_add_eq_mul_sub_iff {n m : ℤ} (h : |m| ≤ n) (hn : 0 < n) (p q : ℕ) (ε : ℤˣ) :
    n * (p + q) = ε * (m * (p - q)) ↔ (0 < p → m = ε * n) ∧ (0 < q → m = -(ε * n)) := by
  have h1 := abs_le.1 h
  have key : n * (p + q) = ε * (m * (p - q)) ↔ (n - ε * m) * p + (n + ε * m) * q = 0 := by
    constructor <;> intro h <;> linarith
  have h2 : 0 ≤ (n - ε * m) * p := mul_nonneg
    (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> linarith) (Int.natCast_nonneg p)
  have h3 : 0 ≤ (n + ε * m) * q := mul_nonneg
    (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> linarith) (Int.natCast_nonneg q)
  rw [key, add_eq_zero_iff_of_nonneg h2 h3, mul_eq_zero, mul_eq_zero, Nat.cast_eq_zero,
    Nat.cast_eq_zero, Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> omega

namespace Words

variable {a b : ℤ → ZMod 4} {σ : ℤ}

/-- Passages of a line read backwards. -/
theorem passes_backwards_left : Passes σ (backwards a) b ↔ Passes (-σ) a b := by
  have key : ∀ {σ : ℤ} {a b : ℤ → ZMod 4}, (∃ n m T, IsPassage σ (backwards a) b n m T) ↔
      ∃ n m T, IsPassage σ a (backwards b) n m T := fun {σ a b} =>
    ⟨fun ⟨_, _, _, h⟩ => ⟨_, _, _, backwards_backwards a ▸ h.backwards⟩,
      fun ⟨_, _, _, h⟩ => ⟨_, _, _, by simpa only [backwards_backwards] using h.backwards⟩⟩
  rw [Passes, Passes, key, key, backwards_backwards, neg_neg, or_comm]

/-- The line `a` read forwards or backwards. -/
def turned (ε : ℤˣ) (a : ℤ → ZMod 4) : ℤ → ZMod 4 :=
  if ε = 1 then a else backwards a

/-- Passages of lines with directions. -/
theorem passes_turned (σ ε δ : ℤˣ) :
    Passes σ (turned ε a) (turned δ b) ↔ Passes (σ * ε * δ : ℤˣ) a b := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
    simp [turned, show (-1 : ℤˣ) ≠ 1 by decide, passes_backwards_left, passes_backwards]

/-- The lines of words with multiplicities `m` of absolute value at most `n`.  They run forwards if
`m = n`, backwards if `m = -n`, and otherwise both ways. -/
def directedLines {r : ℕ} {k : Fin r → ℕ} (w : ∀ c, Fin (k c + 1) → ZMod 4) (n m : Fin r → ℤ) :
    Set (ℤ → ZMod 4) :=
  {a | ∃ (c : Fin r) (ε : ℤˣ), m c ≠ -(ε * n c) ∧ a = turned ε (line (w c))}

/-- A direction of a word with multiplicity. -/
theorem exists_direction {n m : ℤ} (hn : 0 < n) : ∃ ε : ℤˣ, m ≠ -(ε * n) := by
  by_cases h : m = -n
  · exact ⟨-1, by simp; omega⟩
  · exact ⟨1, by simpa⟩

/-- Passages of one sign between two words with multiplicities. -/
theorem forall_passes_iff {n m n' m' : ℤ} (hn : 0 < n) (hn' : 0 < n') (h : |m| ≤ n) (h' : |m'| ≤ n')
    (ε : ℤˣ) : (∀ δ δ' σ : ℤˣ, m ≠ -(δ * n) → m' ≠ -(δ' * n') →
        Passes σ (turned δ a) (turned δ' b) → σ = ε) ↔
      ∀ σ : ℤˣ, Passes σ a b → m * m' = σ * ε * (n * n') := by
  have hm := abs_le.1 h
  have hm' := abs_le.1 h'
  constructor
  · intro hall σ hσ
    have key : ∀ δ δ' : ℤˣ, m ≠ -(δ * n) → m' ≠ -(δ' * n') → σ * δ * δ' = ε := fun δ δ' h1 h2 =>
      hall δ δ' _ h1 h2 ((passes_turned _ _ _).2 (by
        rcases Int.units_eq_one_or δ with rfl | rfl <;>
          rcases Int.units_eq_one_or δ' with rfl | rfl <;> simpa using hσ))
    obtain ⟨δ, hδ⟩ := exists_direction (m := m) hn
    obtain ⟨δ', hδ'⟩ := exists_direction (m := m') hn'
    have h1 : m = δ * n := by
      by_contra hne
      have e1 := key δ δ' hδ hδ'
      have e2 := key (-δ) δ' (by simpa using hne) hδ'
      rw [← e1] at e2
      simp at e2
    have h2 : m' = δ' * n' := by
      by_contra hne
      have e1 := key δ δ' hδ hδ'
      have e2 := key δ (-δ') hδ (by simpa using hne)
      rw [← e1] at e2
      simp at e2
    rw [← key δ δ' hδ hδ', h1, h2]
    have e : (σ * σ : ℤ) = 1 := Int.units_coe_mul_self σ
    push_cast
    linear_combination -(δ * δ' * n * n' : ℤ) * e
  · intro hall δ δ' σ h1 h2 hσ
    have h3 := hall _ ((passes_turned _ _ _).1 hσ)
    have h4 : |m| * |m'| = n * n' := by
      rw [← abs_mul, h3, ← Units.val_mul, abs_mul, Int.abs_eq_natAbs, Int.units_natAbs,
        Nat.cast_one, one_mul, abs_of_pos (mul_pos hn hn')]
    have h5 : |m| = n := le_antisymm h (by nlinarith [abs_nonneg m])
    have h6 : |m'| = n' := mul_left_cancel₀ hn.ne' (by rw [← h4, h5])
    have key : ∀ {δ : ℤˣ} {m n : ℤ}, |m| = n → m ≠ -(δ * n) → m = δ * n := fun {δ m n} e h => by
      rcases Int.units_eq_one_or δ with rfl | rfl <;>
        rcases (abs_eq (e ▸ abs_nonneg m)).1 e with e | e <;> simp_all
    rw [key h5 h1, key h6 h2] at h3
    have h7 : ((δ * δ' : ℤˣ) : ℤ) = ((σ * δ * δ' * ε : ℤˣ) : ℤ) :=
      mul_right_cancel₀ (mul_pos hn hn').ne' (by
        push_cast at h3 ⊢
        linear_combination h3)
    have key' : ∀ δ δ' σ ε : ℤˣ, δ * δ' = σ * δ * δ' * ε → σ = ε := by decide
    exact key' _ _ _ _ (Units.ext h7)

/-- **The numbers of linked pairs agree with the intersection number** of two families of words with
multiplicities when all passages have one sign. -/
theorem exists_isOneWay_iff {r r' : ℕ} {k : Fin r → ℕ} {k' : Fin r' → ℕ}
    {w : ∀ c, Fin (k c + 1) → ZMod 4} {w' : ∀ c, Fin (k' c + 1) → ZMod 4} {n m : Fin r → ℤ}
    {n' m' : Fin r' → ℤ} (hn : ∀ c, 0 < n c) (hn' : ∀ c, 0 < n' c) (h : ∀ c, |m c| ≤ n c)
    (h' : ∀ c, |m' c| ≤ n' c) {i : Fin r → Fin r' → ℕ}
    (hi : ∀ c d, ∃ p q : ℕ, i c d = p + q ∧ crossNumber (w c) (w' d) = p - q ∧
      (0 < p ↔ Passes 1 (line (w c)) (line (w' d))) ∧
        (0 < q ↔ Passes (-1) (line (w c)) (line (w' d)))) {e : ℤ} (he : 0 ≤ e) :
    ∑ c, ∑ d, n c * n' d * i c d + e = |∑ c, ∑ d, m c * m' d * crossNumber (w c) (w' d)| ∧
        ∑ c, ∑ d, m c * m' d * crossNumber (w c) (w' d) ≠ 0 ↔
      e = 0 ∧ ∃ ε, IsOneWay ε (directedLines w n m) (directedLines w' n' m') := by
  choose p q hi hc hp hq using hi
  have hnn : ∀ c d, 0 < n c * n' d := fun c d => mul_pos (hn c) (hn' d)
  have hmm : ∀ c d, |m c * m' d| ≤ n c * n' d := fun c d => by
    rw [abs_mul]
    exact mul_le_mul (h c) (h' d) (abs_nonneg _) (hn c).le
  have hle : ∀ x : Fin r × Fin r', |m x.1 * m' x.2 * (p x.1 x.2 - q x.1 x.2 : ℤ)| ≤
      n x.1 * n' x.2 * (p x.1 x.2 + q x.1 x.2 : ℤ) := fun x => by
    rw [abs_mul]
    refine mul_le_mul (hmm _ _) (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) (hnn _ _).le <;> omega
  simp only [hi, hc, Nat.cast_add, ← Fintype.sum_prod_type']
  rw [sum_add_eq_abs_sum_iff hle he, and_assoc, ← exists_and_right]
  refine and_congr_right fun _ => exists_congr fun ε => ?_
  have key : (∀ x : Fin r × Fin r', n x.1 * n' x.2 * (p x.1 x.2 + q x.1 x.2 : ℤ) =
      ε * (m x.1 * m' x.2 * (p x.1 x.2 - q x.1 x.2 : ℤ))) ↔
      ∀ a ∈ directedLines w n m, ∀ b ∈ directedLines w' n' m', ∀ σ : ℤˣ, Passes σ a b → σ = ε := by
    have h1 : ∀ c d, n c * n' d * (p c d + q c d : ℤ) = ε * (m c * m' d * (p c d - q c d : ℤ)) ↔
        ∀ δ δ' σ : ℤˣ, m c ≠ -(δ * n c) → m' d ≠ -(δ' * n' d) →
          Passes σ (turned δ (line (w c))) (turned δ' (line (w' d))) → σ = ε := fun c d => by
      rw [mul_add_eq_mul_sub_iff (hmm c d) (hnn c d), forall_passes_iff (hn c) (hn' d) (h c) (h' d),
        hp, hq]
      refine ⟨fun h σ hσ => ?_, fun h => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
      · rcases Int.units_eq_one_or σ with rfl | rfl
        · simpa using h.1 hσ
        · simpa using h.2 hσ
      · simpa using h 1 h1
      · simpa using h (-1) h1
    constructor
    · rintro hx _ ⟨c, δ, hδ, rfl⟩ _ ⟨d, δ', hδ', rfl⟩ σ
      exact (h1 c d).1 (hx (c, d)) δ δ' σ hδ hδ'
    · exact fun hall x => (h1 x.1 x.2).2 fun δ δ' σ hδ hδ' =>
        hall _ ⟨_, δ, hδ, rfl⟩ _ ⟨_, δ', hδ', rfl⟩ σ
  constructor
  · rintro ⟨hx, h0⟩
    refine ⟨key.1 hx, ?_⟩
    obtain ⟨⟨c, d⟩, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h0
    obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, Passes σ (line (w c)) (line (w' d)) := by
      by_contra! h2
      have h3 := (hp c d).not.2 (h2 1)
      have h4 := (hq c d).not.2 (h2 (-1))
      refine h1 ?_
      simp [show p c d = 0 by omega, show q c d = 0 by omega]
    obtain ⟨δ, hδ⟩ := exists_direction (m := m c) (hn c)
    obtain ⟨δ', hδ'⟩ := exists_direction (m := m' d) (hn' d)
    have h2 : Passes ((σ * δ * δ' : ℤˣ) : ℤ) (turned δ (line (w c))) (turned δ' (line (w' d))) :=
      (passes_turned _ _ _).2 (by
        have key : ∀ σ δ δ' : ℤˣ, σ * δ * δ' * δ * δ' = σ := by decide
        rwa [key])
    have h3 := key.1 hx _ ⟨c, δ, hδ, rfl⟩ _ ⟨d, δ', hδ', rfl⟩ _ h2
    exact ⟨_, ⟨c, δ, hδ, rfl⟩, _, ⟨d, δ', hδ', rfl⟩, h3 ▸ h2⟩
  · rintro ⟨hall, _, ⟨c, δ, hδ, rfl⟩, _, ⟨d, δ', hδ', rfl⟩, hab⟩
    have hx := key.2 hall
    refine ⟨hx, fun h0 => ?_⟩
    have h1 : ∑ x : Fin r × Fin r', n x.1 * n' x.2 * (p x.1 x.2 + q x.1 x.2 : ℤ) = 0 := by
      rw [sum_congr rfl fun x _ => hx x, ← mul_sum, h0, mul_zero]
    have h2 := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hnn x.1 x.2).le (by omega)).1 h1
      (c, d) (mem_univ _)
    have h3 := (mul_eq_zero.1 h2).resolve_left (hnn c d).ne'
    dsimp only at h3
    have h4 := (passes_turned _ _ _).1 hab
    rcases Int.units_eq_one_or (ε * δ * δ') with e | e <;> rw [e] at h4
    · have := (hp c d).2 h4
      omega
    · have := (hq c d).2 h4
      omega

end Words

end FurtherProofs.GraphManifold
