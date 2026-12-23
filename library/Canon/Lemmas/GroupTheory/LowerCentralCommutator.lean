import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# The commutator in the quotients of the lower central series

The commutator of the terms `i` and `j` of the lower central series lies in the term
`i + j + 1` (numbered from zero).  Modulo the term `i + j + 2` it is multiplicative in each
entry, and the cyclic product of triple commutators lies one term below its weight.
-/

namespace Group.LowerCentralGraded

open scoped commutatorElement

variable {G : Type*} [Group G] {i j l : ℕ}

/-- The commutator of the terms `i` and `j` lies in the term `i + j + 1`. -/
theorem commutator_le (i j : ℕ) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries i, (⊤ : Subgroup G).lowerCentralSeries j⁆ ≤
      (⊤ : Subgroup G).lowerCentralSeries (i + j + 1) := by
  induction j generalizing i with
  | zero => exact le_rfl
  | succ j ih =>
    set f := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (i + (j + 1) + 1)) with hf
    have key : ∀ A B C : Subgroup G, ⁅⁅A, B⁆, C⁆ ≤
        (⊤ : Subgroup G).lowerCentralSeries (i + (j + 1) + 1) ↔
          ⁅⁅A.map f, B.map f⁆, C.map f⁆ = ⊥ := fun A B C => by
      rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, hf,
        QuotientGroup.ker_mk']
    rw [Subgroup.lowerCentralSeries_succ _ j, Subgroup.commutator_comm]
    refine (key _ _ _).2 (Subgroup.commutator_commutator_eq_bot_of_rotate
      ((key _ _ _).1 ?_) ((key _ _ _).1 ?_))
    · rw [Subgroup.commutator_comm ⊤, ← Subgroup.lowerCentralSeries_succ,
        show i + (j + 1) + 1 = i + 1 + j + 1 by omega]
      exact ih (i + 1)
    · rw [show i + (j + 1) + 1 = i + j + 1 + 1 by omega,
        Subgroup.lowerCentralSeries_succ ⊤ (i + j + 1)]
      exact Subgroup.commutator_mono (ih i) le_rfl

/-- The commutator of elements of the terms `i` and `j` lies in each term up to `i + j + 1`. -/
theorem commutator_mem {k : ℕ} {a b : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries i)
    (hb : b ∈ (⊤ : Subgroup G).lowerCentralSeries j) (h : k ≤ i + j + 1) :
    ⁅a, b⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries k :=
  Subgroup.lowerCentralSeries_antitone ⊤ h
    (commutator_le i j (Subgroup.commutator_mem_commutator ha hb))

/-- Elements of the terms `i` and `j` commute modulo each term up to `i + j + 1`. -/
theorem commute_mk {k : ℕ} {a b : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries i)
    (hb : b ∈ (⊤ : Subgroup G).lowerCentralSeries j) (h : k ≤ i + j + 1) :
    Commute (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries k) a)
      (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries k) b) := by
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]
  exact commutator_mem ha hb h

/-- A commutator is multiplicative in its first entry modulo the term after its weight. -/
theorem mk_commutator_mul_left {a a' b : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries i)
    (ha' : a' ∈ (⊤ : Subgroup G).lowerCentralSeries i)
    (hb : b ∈ (⊤ : Subgroup G).lowerCentralSeries j) :
    QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (i + j + 2)) ⁅a * a', b⁆ =
      QuotientGroup.mk' _ ⁅a, b⁆ * QuotientGroup.mk' _ ⁅a', b⁆ := by
  have c1 := commute_mk (k := i + j + 2) ha (commutator_mem ha' hb le_rfl) (by omega)
  have c2 := commute_mk (k := i + j + 2) (commutator_mem ha hb le_rfl)
    (commutator_mem ha' hb le_rfl) (by omega)
  rw [show ⁅a * a', b⁆ = a * ⁅a', b⁆ * a⁻¹ * ⁅a, b⁆ by simp only [commutatorElement_def]; group,
    map_mul, map_mul, map_mul, c1.eq, map_inv, mul_inv_cancel_right, c2.eq]

/-- A commutator is multiplicative in its second entry modulo the term after its weight. -/
theorem mk_commutator_mul_right {a b b' : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries i)
    (hb : b ∈ (⊤ : Subgroup G).lowerCentralSeries j)
    (hb' : b' ∈ (⊤ : Subgroup G).lowerCentralSeries j) :
    QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (i + j + 2)) ⁅a, b * b'⁆ =
      QuotientGroup.mk' _ ⁅a, b⁆ * QuotientGroup.mk' _ ⁅a, b'⁆ := by
  have c1 := commute_mk (k := i + j + 2) hb (commutator_mem ha hb' le_rfl) (by omega)
  rw [show ⁅a, b * b'⁆ = ⁅a, b⁆ * (b * ⁅a, b'⁆ * b⁻¹) by simp only [commutatorElement_def]; group,
    map_mul, map_mul, map_mul, c1.eq, map_inv, mul_inv_cancel_right]

/-- The Jacobi identity: the cyclic product of a triple commutator lies one term below its
weight. -/
theorem mk_hallWitt {a b c : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries i)
    (hb : b ∈ (⊤ : Subgroup G).lowerCentralSeries j)
    (hc : c ∈ (⊤ : Subgroup G).lowerCentralSeries l) :
    ⁅⁅a, b⁆, c⁆ * ⁅⁅b, c⁆, a⁆ * ⁅⁅c, a⁆, b⁆ ∈
      (⊤ : Subgroup G).lowerCentralSeries (i + j + l + 3) := by
  set K := (⊤ : Subgroup G).lowerCentralSeries (i + j + l + 3)
  have hmove : ∀ {s q r : ℕ} {p x y : G}, p ∈ (⊤ : Subgroup G).lowerCentralSeries s →
      x ∈ (⊤ : Subgroup G).lowerCentralSeries q → y ∈ (⊤ : Subgroup G).lowerCentralSeries r →
      i + j + l + 3 ≤ s + q + r + 2 →
      QuotientGroup.mk' K ⁅p, x * y * x⁻¹⁆ = QuotientGroup.mk' K ⁅p, y⁆ := by
    intro s q r p x y hp hx hy hle
    have hd := commutator_mem hx hy le_rfl
    have h1 : QuotientGroup.mk' K ⁅p, ⁅x, y⁆⁆ = 1 :=
      (QuotientGroup.eq_one_iff _).2 (commutator_mem hp hd (by omega))
    have h2 := commute_mk (k := i + j + l + 3) hd (commutator_mem hp hy le_rfl) (by omega)
    rw [show ⁅p, x * y * x⁻¹⁆ = ⁅p, ⁅x, y⁆⁆ * (⁅x, y⁆ * ⁅p, y⁆ * ⁅x, y⁆⁻¹) by
      simp only [commutatorElement_def]; group, map_mul, map_mul, map_mul, map_inv, h1, one_mul,
      h2.eq, mul_inv_cancel_right]
  have hid : ⁅⁅a, b⁆, b * c * b⁻¹⁆ * ⁅⁅b, c⁆, c * a * c⁻¹⁆ * ⁅⁅c, a⁆, a * b * a⁻¹⁆ = 1 := by
    simp only [commutatorElement_def]; group
  rw [← QuotientGroup.eq_one_iff (N := K), ← QuotientGroup.mk'_apply, map_mul, map_mul,
    ← hmove (commutator_mem ha hb le_rfl) hb hc (by omega),
    ← hmove (commutator_mem hb hc le_rfl) hc ha (by omega),
    ← hmove (commutator_mem hc ha le_rfl) ha hb (by omega), ← map_mul, ← map_mul, hid, map_one]

end Group.LowerCentralGraded
