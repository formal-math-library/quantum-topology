/-
The table of modified 6j-symbols of quantum `sl(2)` at the sixth root of unity.
-/
import Canon.Models.FurtherTheory.ModifiedSixJ.Misprints

/-!
# The table of modified 6j-symbols at the sixth root of unity

The modified 6j-symbols of the chosen vectors have the values of the published table at
`q = exp (π i / 3)`, with two changes to the table as we read it: the second row holds for `l = n - j - 2` and
`m = n + i`, and in the third the exponent `i + j + n` and its negative replace `-i + j + n` and its
negative. As we read and formalise it, the printed table fails in Lean: no function at all has its values, as its third row
contradicts the symmetries that it states, and the second row fails for the chosen vectors.

## Main definitions

* `FurtherTheory.PublishedSixJ.IsTable`: the corrected table.
* `FurtherTheory.PublishedSixJ.IsPrintedTable`: the table as printed.

## Main results

* `FurtherTheory.PublishedSixJ.isTable_slTwoChoice`: the symbols have these values.
* `FurtherTheory.PublishedSixJ.exists_isTable`: the same for the published dimension function.
* `FurtherTheory.PublishedSixJ.not_isPrintedTable`: Lean contradicts our formal reading of the printed table.
* `FurtherTheory.PublishedSixJ.exists_ne_printed_mixed`: its second row, as we read it, fails by itself.
-/

open CategoryTheory CGP RelativeModular
open QuantumGroup.SemiRestricted QuantumGroup.SemiRestricted.WeightRep

namespace FurtherTheory.PublishedSixJ

/-- The published table of modified 6j-symbols at `q = exp (π i / 3)`, corrected: its three rows,
the symmetries of the tetrahedron, which carry them to other indices, and zero unless the sums at
the four vertices are `-2`, `0` or `2`.

See more: gpt-modified-6j-symbols p.19
Convention: rows 2 and 3 are corrected; as we read and formalise it, the printed table fails in Lean (`not_isPrintedTable`, `exists_ne_printed_mixed`). -/
structure IsTable (S : SixIndexFunction) : Prop where
  /-- The first row, as printed. -/
  top : ∀ i j k l m n : NonInteger, (k : ℂ) = i + j + 2 → (l : ℂ) = n - j - 2 →
    (m : ℂ) = n + i + 2 → S i j k l m n = qBrace 3 (n + 1) * qBrace 3 (n + 2)
  /-- The second row, printed for `l = n - j` and `m = n + i + 2`. -/
  mixed : ∀ i j k l m n : NonInteger, (k : ℂ) = i + j → (l : ℂ) = n - j - 2 →
    (m : ℂ) = n + i → S i j k l m n = qBrace 3 (j + 2) * qBrace 3 (n + 1)
  /-- The third row, printed with `-i + j + n` and its negative for `i + j + n` and its negative. -/
  mid : ∀ i j k l m n : NonInteger, (k : ℂ) = i + j → (l : ℂ) = n - j → (m : ℂ) = n + i →
    S i j k l m n = -(qPow 3 (i + j - n) + qPow 3 (i - j + n) + qPow 3 (i + j + n) +
      qPow 3 (-(i + j - n)) + qPow 3 (-(i - j + n)) + qPow 3 (-(i + j + n)))
  /-- The symmetries of the tetrahedron. -/
  isTetrahedral : IsTetrahedral S
  /-- The other values are zero. -/
  eq_zero : ∀ i j k l m n : NonInteger, ¬((i + j - k : ℂ) ∈ ({-2, 0, 2} : Set ℂ) ∧
    (k + l - m : ℂ) ∈ ({-2, 0, 2} : Set ℂ) ∧ (n - l - j : ℂ) ∈ ({-2, 0, 2} : Set ℂ) ∧
      (m - n - i : ℂ) ∈ ({-2, 0, 2} : Set ℂ)) → S i j k l m n = 0

/-- **The modified 6j-symbols of the chosen vectors have the values of the table.** -/
theorem isTable_slTwoChoice {d : WeightRep 3 → ℂ}
    (hC : IsAmbidextrousSpherical ℂ (hasDegree 3) integralDegrees d)
    (hd : ∀ c : ℂ, (∀ z : ℤ, c ≠ z) → d (typical 3 c) = (qBrace 3 (c - 1) * qBrace 3 (c - 2))⁻¹) :
    IsTable (slTwoChoice.symbol ℂ genericModules d) where
  top i j k l m n hk hl hm := slTwoChoice_symbol_eq hC hd (.inr hk)
    (.inr (by rw [hk, hl, hm]; ring)) (.inr (by rw [hl]; ring)) (.inr (by rw [hm]; ring))
      fun _ hx => hx.modifiedSixJ_top (isGenericSimple_typical m.2) m.2 n.2 (hd n.1 n.2) hk hl hm
  mixed i j k l m n hk hl hm := slTwoChoice_symbol_eq hC hd (.inl hk)
    (.inr (by rw [hk, hl, hm]; ring)) (.inr (by rw [hl]; ring)) (.inl (by rw [hm]; ring))
      fun _ hx => hx.modifiedSixJ_mid_top (isGenericSimple_typical m.2) m.2 n.2 (hd n.1 n.2) hk hl
        hm
  mid i j k l m n hk hl hm := slTwoChoice_symbol_eq hC hd (.inl hk)
    (.inl (by rw [hk, hl, hm]; ring)) (.inl (by rw [hl]; ring)) (.inl (by rw [hm]; ring))
      fun _ hx => hx.modifiedSixJ_mid (isGenericSimple_typical m.2) m.2 n.2 (hd n.1 n.2) hk hl hm
  isTetrahedral := isTetrahedral_symbol hC slTwoChoice
  eq_zero _ _ _ _ _ _ h := slTwoChoice_symbol_zero hC h

/-- **The table holds for the published dimension function** `d(V_c) = 1 / ({c - 1} {c - 2})`, which
exists. -/
theorem exists_isTable : ∃ d : WeightRep 3 → ℂ,
    (IsAmbidextrousSpherical ℂ (hasDegree 3) integralDegrees d ∧ ∀ c : NonInteger,
      d (weightModule c) = (qBrace 3 (c - 1) * qBrace 3 (c - 2))⁻¹) ∧
        IsTable (slTwoChoice.symbol ℂ genericModules d) := by
  obtain ⟨d, hC, hd⟩ := exists_isRelativeSpherical_three
  exact ⟨d, ⟨hC, fun c => hd c.1 c.2⟩, isTable_slTwoChoice hC hd⟩

/-- The published table of modified 6j-symbols at `q = exp (π i / 3)`, exactly as printed.

See more: gpt-modified-6j-symbols p.19 -/
structure IsPrintedTable (S : SixIndexFunction) : Prop where
  /-- Row 1. -/
  top : ∀ i j k l m n : NonInteger, (k : ℂ) = i + j + 2 → (l : ℂ) = n - j - 2 →
    (m : ℂ) = n + i + 2 → S i j k l m n = qBrace 3 (n + 1) * qBrace 3 (n + 2)
  /-- Row 2. -/
  mixed : ∀ i j k l m n : NonInteger, (k : ℂ) = i + j → (l : ℂ) = n - j → (m : ℂ) = n + i + 2 →
    S i j k l m n = qBrace 3 (j + 2) * qBrace 3 (n + 1)
  /-- Row 3. -/
  mid : ∀ i j k l m n : NonInteger, (k : ℂ) = i + j → (l : ℂ) = n - j → (m : ℂ) = n + i →
    S i j k l m n = -(qPow 3 (i + j - n) + qPow 3 (i - j + n) + qPow 3 (-i + j + n) +
      qPow 3 (i - j - n) + qPow 3 (-i + j - n) + qPow 3 (-i - j + n))
  /-- Row 4: the permutations of the tetrahedron keep the values. -/
  isTetrahedral : IsTetrahedral S
  /-- Row 4: the other values are zero. -/
  eq_zero : ∀ i j k l m n : NonInteger, ¬((i + j - k : ℂ) ∈ ({-2, 0, 2} : Set ℂ) ∧
    (k + l - m : ℂ) ∈ ({-2, 0, 2} : Set ℂ) ∧ (n - l - j : ℂ) ∈ ({-2, 0, 2} : Set ℂ) ∧
      (m - n - i : ℂ) ∈ ({-2, 0, 2} : Set ℂ)) → S i j k l m n = 0

/-- **Lean contradicts our formal reading of the printed table**: no function of six indices has its values. So no choice of
vectors gives it. -/
theorem not_isPrintedTable (S : SixIndexFunction) : ¬IsPrintedTable S := fun h =>
  not_isTetrahedral_mid h.mid h.isTetrahedral

/-- **The second printed row, as we read it, fails by itself**: the symbols of the chosen vectors, which satisfy
the published orthonormality relation, do not have its values. -/
theorem exists_ne_printed_mixed {d : WeightRep 3 → ℂ}
    (hC : IsAmbidextrousSpherical ℂ (hasDegree 3) integralDegrees d)
    (hd : ∀ c : ℂ, (∀ z : ℤ, c ≠ z) → d (typical 3 c) = (qBrace 3 (c - 1) * qBrace 3 (c - 2))⁻¹) :
    ∃ i j k l m n : NonInteger, ((k : ℂ) = i + j ∧ (l : ℂ) = n - j ∧ (m : ℂ) = n + i + 2) ∧
      slTwoChoice.symbol ℂ genericModules d i j k l m n ≠ qBrace 3 (j + 2) * qBrace 3 (n + 1) := by
  by_contra! h
  have ho := isOrthonormal_slTwoChoice hC hd
  rw [show (fun c : NonInteger => d (weightModule c)) =
    fun c : NonInteger => (qBrace 3 (c - 1) * qBrace 3 (c - 2))⁻¹ from
      funext fun c => hd c.1 c.2] at ho
  exact not_isOrthonormal_top_mid (fun i j k l m n hk hl hm => h i j k l m n ⟨hk, hl, hm⟩)
    (isTetrahedral_symbol hC slTwoChoice) ho

end FurtherTheory.PublishedSixJ
