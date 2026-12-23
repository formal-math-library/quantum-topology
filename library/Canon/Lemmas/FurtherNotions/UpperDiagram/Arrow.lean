/-
A type D structure with two generators and one arrow.
-/
import Canon.Lemmas.BorderedKnot.Assembly.EmptyLine

/-!
# A type D structure with one arrow

For a pure element whose differential is zero there is a type D structure with two generators and
one arrow, whose coefficient is this element.  It serves as an example.

## Main definitions

* `ComparisonTheorems.IteratedProduct.typeDArrow`: the type D structure.

## Main results

* `ComparisonTheorems.IteratedProduct.typeDArrow_isDABimodule`: it satisfies the structure equation.
-/

namespace ComparisonTheorems.IteratedProduct

open BorderedKnot SliceAlgebra DAOperations

variable {m k : ℕ} {S : Finset ℕ}

/-- The element `U_t` on the state `z`, which occupies an interval next to the point `t`. -/
def pointWeight (S : Finset ℕ) (z : IdemState m k) {t : ℕ} (ht : t ∈ Finset.Icc 1 m)
    (hz : t - 1 ∈ z.1 ∨ t ∈ z.1) : PureElement m k S where
  left := z
  right := z
  weight u := if u = t then 2 else 0
  gens := ∅
  min_le u := by simpa using by split_ifs <;> simp
  parity u := by split_ifs <;> simp
  support u hu := if_neg (by rw [Finset.mem_Icc] at ht; omega)
  gens_subset := Finset.empty_subset _
  not_vanishes := by
    rintro (h | ⟨i, j, hij, -, hi, hj, h⟩)
    · exact SliceState.not_vanishes_zero m z.1 (.inl h)
    · rw [Finset.inter_self] at hi hj
      have h1 : i + 1 = t := by
        have := (h (i + 1) (by omega) hij).2
        by_contra hne
        simp [hne] at this
      have h2 : j = t := by
        have := (h j hij le_rfl).2
        by_contra hne
        simp [hne] at this
      subst h2
      rw [← h1, Nat.add_sub_cancel] at hz
      exact hz.elim hi (h1 ▸ hj)

/-- Two generators on a line, and an arrow from the first to the second one whose coefficient is the
pure element `b`. -/
noncomputable abbrev typeDArrow (b : PureElement m k S) : DAOperations m k S 0 0 ∅ where
  Gen := Bool
  fintype := inferInstance
  left g := if g then b.right else b.left
  right _ := ⟨∅, by simp⟩
  maslov g := if g then 0 else b.maslov + 1
  alexander g := if g then 0 else b.alexander
  op g as h :=
    match as with
    | [] => if g = false ∧ h = true then basisElem b else 0
    | [_] => if g = h then basisElem (.idem (if g then b.right else b.left)) else 0
    | _ => 0

variable {b : PureElement m k S}

/-- The coefficients of the operations. -/
theorem typeDArrow_coeff {g h : Bool} {as : List (PureElement 0 0 ∅)} {c : PureElement m k S}
    (hc : coeff ((typeDArrow b).op g as h) c ≠ 0) :
    (as = [] ∧ g = false ∧ h = true ∧ c = b) ∨
      (as.length = 1 ∧ g = h ∧ c = .idem (if g then b.right else b.left)) := by
  rcases as with _ | ⟨a, _ | ⟨a', r⟩⟩
  · by_cases hgh : g = false ∧ h = true
    · refine .inl ⟨rfl, hgh.1, hgh.2, by_contra fun hne => hc ?_⟩
      simp only [if_pos hgh]
      exact Finsupp.single_eq_of_ne hne
    · exact absurd (by simp only [if_neg hgh]; rfl) hc
  · by_cases hgh : g = h
    · refine .inr ⟨rfl, hgh, by_contra fun hne => hc ?_⟩
      simp only [if_pos hgh]
      exact Finsupp.single_eq_of_ne hne
    · exact absurd (by simp only [if_neg hgh]; rfl) hc
  · exact absurd rfl hc

/-- **The arrow satisfies the structure equation** if its coefficient has differential zero. -/
theorem typeDArrow_isDABimodule (hb : differential (basisElem b) = 0) :
    (typeDArrow b).IsDABimodule := by
  have hsub : Subsingleton (IdemState 0 0) := subsingleton_idemState_zero
  have hgr : ∀ a : PureElement 0 0 ∅, a.maslov = 0 ∧ a.alexander = 0 := fun a => by
    rw [eq_idem_zero a ⟨∅, by simp⟩]
    exact ⟨(PureElement.idem_gradings _).1, (PureElement.idem_gradings _).2.1⟩
  have hid : ∀ x : IdemState m k,
      differential (basisElem (PureElement.idem x : PureElement m k S)) = 0 := fun x => by
    simp [differential, PureElement.idem]
  have hcomp : ∀ (as : List (PureElement 0 0 ∅)) (x y : IdemState 0 0), Composable x as y := by
    intro as
    induction as with
    | nil => exact fun x y => Subsingleton.elim x y
    | cons a as ih => exact fun x y => ⟨Subsingleton.elim _ _, ih _ _⟩
  have hlong : ∀ g as h, 2 ≤ as.length → (typeDArrow b).op g as h = 0 := fun g as h has => by
    rcases as with _ | ⟨a, _ | ⟨a', r⟩⟩
    · simp at has
    · simp at has
    · rfl
  refine ⟨fun g as h c hc => ?_, fun g as h _ => hcomp as _ _, fun g => if_pos rfl,
    fun g h hgh => if_neg hgh, fun g as h has _ => hlong g as h has, fun g as h c hc => ?_,
    fun g as h c hc => ?_, fun g as h => ?_⟩
  · rcases typeDArrow_coeff hc with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · simp
    · exact ⟨rfl, rfl⟩
  · rcases typeDArrow_coeff hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨has, rfl, rfl⟩
    · simp
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 has
      simp [(PureElement.idem_gradings _).1, hgr a]
  · rcases typeDArrow_coeff hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨has, rfl, rfl⟩
    · simp
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 has
      simp [(PureElement.idem_gradings _).2.1, hgr a]
  · have hterm : ∀ c p : PureElement m k S, coeff (basisElem c) p ≠ 0 → p = c := fun c p hp =>
      by_contra fun hne => hp (Finsupp.single_eq_of_ne hne)
    have hl : basisElem (.idem b.left) * basisElem b = basisElem b :=
      idem_mul_of_left fun p hp => congrArg PureElement.left (hterm b p hp)
    have hr : basisElem b * basisElem (.idem b.right) = basisElem b :=
      mul_idem_of_right fun p hp => congrArg PureElement.right (hterm b p hp)
    have hi : ∀ x : IdemState m k,
        (basisElem (.idem x) * basisElem (.idem x) : SliceAlgebra m k S) = basisElem (.idem x) :=
      fun x => idem_mul_of_left fun p hp => congrArg PureElement.left (hterm _ p hp)
    have hd : ∀ a : PureElement 0 0 ∅, differential (basisElem a) = 0 := fun a => by
      rw [eq_idem_zero a ⟨∅, by simp⟩]
      simp [differential, PureElement.idem]
    match as with
    | [] =>
      rw [relation_nil]
      cases g <;> cases h <;> simp [hb]
    | [a] =>
      rw [relation_single, hd, map_zero]
      cases g <;> cases h <;> simp [hl, hr, hid, ZModModule.add_self]
    | [a, a'] =>
      rw [relation_pair, hd, hd, eq_idem_zero a ⟨∅, by simp⟩, eq_idem_zero a' ⟨∅, by simp⟩,
        basisElem_idem_mul_self, extend_basisElem]
      cases g <;> cases h <;> simp [hi, ZModModule.add_self]
    | a :: a' :: a'' :: r => exact relation_eq_zero_of_long _ 2 hlong g _ h (by simp) (by simp)

end ComparisonTheorems.IteratedProduct
