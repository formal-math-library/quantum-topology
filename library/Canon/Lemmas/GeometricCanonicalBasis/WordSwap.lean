import Canon.Lemmas.GeometricCanonicalBasis.WordMap

/-!
# Exchanging neighbouring letters

The dimensions of the schemes of complete flags of a subrepresentation for two sequences of vertices
that differ by an exchange of neighbours.

## Main results

* `card_chartIndex_wordType_swap`: the difference of the dimensions.
-/

universe u

namespace ComparisonTheorems.GeometricCanonicalBasis

section Sum

variable {n : ℕ} {a b : Fin n} (hab : a.1 + 1 = b.1) (g : Fin n → Fin n → ℕ)
include hab

/-- Sums over the pairs of places in a given order change by one term when neighbours are
exchanged. -/
theorem sum_le_swap :
    (∑ r, ∑ s, if s ≤ r then g (Equiv.swap a b r) (Equiv.swap a b s) else 0) + g b a =
      (∑ r, ∑ s, if s ≤ r then g r s else 0) + g a b := by
  have h (r s : Fin n) : (if Equiv.swap a b s ≤ Equiv.swap a b r then g r s else 0) +
      (if r = b then if s = a then g r s else 0 else 0) = (if s ≤ r then g r s else 0) +
        if r = a then if s = b then g r s else 0 else 0 := by
    simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.le_def]
    split_ifs <;> first | rfl | omega
  have h₁ : (∑ r, ∑ s, if s ≤ r then g (Equiv.swap a b r) (Equiv.swap a b s) else 0) =
      ∑ r, ∑ s, if Equiv.swap a b s ≤ Equiv.swap a b r then g r s else 0 := by
    rw [← Equiv.sum_comp (Equiv.swap a b)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Equiv.sum_comp (Equiv.swap a b)]
    simp
  have h₂ := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = _) fun r _ =>
    Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = _) fun s _ => h r s
  simpa [Finset.sum_add_distrib, h₁] using h₂

/-- The same for pairs of different places. -/
theorem sum_lt_swap :
    (∑ r, ∑ s, if r < s then g (Equiv.swap a b r) (Equiv.swap a b s) else 0) + g a b =
      (∑ r, ∑ s, if r < s then g r s else 0) + g b a := by
  have h (g : Fin n → Fin n → ℕ) : (∑ r, ∑ s, if s ≤ r then g r s else 0) +
      ∑ r, ∑ s, (if r < s then g r s else 0) = ∑ r, ∑ s, g r s := by
    simp_rw [← Finset.sum_add_distrib, ← not_le]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp_all
  have h₁ := h fun r s => g (Equiv.swap a b r) (Equiv.swap a b s)
  rw [Equiv.sum_comp (Equiv.swap a b) fun r => ∑ s, g r (Equiv.swap a b s)] at h₁
  simp_rw [Equiv.sum_comp (Equiv.swap a b)] at h₁
  have h₂ := h g
  have h₃ := sum_le_swap hab g
  omega

end Sum

variable {I Ω : Type u} [Finite I] [Finite Ω] (out inn : Ω → I) (t : I → ℕ) {n : ℕ} (w : Fin n → I)

/-- If neighbouring letters `w a` and `w b` are exchanged, the arrows from `w b` to `w a` add to the
dimension and those from `w a` to `w b` do not any more. -/
theorem card_chartIndex_wordType_swap {a b : Fin n} (hab : a.1 + 1 = b.1) :
    Nat.card (ChartIndex out inn (wordType t (w ∘ Equiv.swap a b))) +
        Nat.card {h // out h = w a ∧ inn h = w b} =
      Nat.card (ChartIndex out inn (wordType t w)) +
        Nat.card {h // out h = w b ∧ inn h = w a} := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite Ω
  let ν := flagType fun r => (w r, 1)
  have hν (r : Fin n) (i : I) : ν r i = if i = w r then 1 else 0 := by
    simp [ν, flagType, Pi.single_apply]
  have hcard (i j : I) : Nat.card {h // out h = i ∧ inn h = j} =
      ∑ h, (if inn h = j then 1 else 0) * if out h = i then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs <;> simp_all
  have h₁ (i : I) := sum_lt_swap hab fun r s => ν r i * ν s i
  have h₂ (h : Ω) := sum_le_swap hab fun r s => ν r (inn h) * ν s (out h)
  have h₁ := Finset.sum_congr (rfl : (Finset.univ : Finset I) = _) fun i _ => h₁ i
  have h₂ := Finset.sum_congr (rfl : (Finset.univ : Finset Ω) = _) fun h _ => h₂ h
  have h₃ := card_chartIndex_wordType (out := out) (inn := inn) (t := t) (w := w)
    (d := ∑ r, ν r) rfl
  have h₄ := card_chartIndex_wordType (out := out) (inn := inn) (t := t)
    (w := w ∘ Equiv.swap a b) (d := ∑ r, ν r) (Equiv.sum_comp (Equiv.swap a b) ν)
  have h₅ := card_chartIndex (out := out) (inn := inn) (ν := ν)
  have h₆ := card_chartIndex (out := out) (inn := inn) (ν := fun r => ν (Equiv.swap a b r))
  simp only [Finset.sum_add_distrib, fun i => mul_comm (ν b i) (ν a i)] at h₁ h₂
  simp_rw [hcard, ← hν]
  change _ = _ + Nat.card (ChartIndex out inn ν) + _ at h₃
  change _ = _ + Nat.card (ChartIndex out inn fun r => ν (Equiv.swap a b r)) + _ at h₄
  omega

end ComparisonTheorems.GeometricCanonicalBasis
