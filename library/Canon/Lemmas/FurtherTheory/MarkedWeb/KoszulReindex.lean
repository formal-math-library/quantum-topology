import Canon.Lemmas.FoamCategories.ColouredKR.KoszulExact
import Mathlib.Logic.Equiv.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Renaming the indices of a Koszul factorization

A bijection `π` of the indices takes `e_S` to `± e_{π S}`, the sign being that of sorting `π S`,
and carries the Koszul differential of two families to that of the renamed families.

## Main definitions

* `FurtherTheory.Koszul.reindex`: the renaming, as a linear equivalence.

## Main results

* `FurtherTheory.Koszul.reindex_differential`: it commutes with the differentials.
-/

noncomputable section

namespace FurtherTheory.Koszul

open FoamCat.Koszul

variable {R : Type*} [CommRing R] {m n : ℕ} (π : Fin m ≃ Fin n)

/-- The sign `-1` for two indices in increasing order whose images are not. -/
def pairSign (x y : Fin m) : R :=
  if x < y ∧ π y < π x then -1 else 1

/-- The sign of sorting the image of a set. -/
def sortSign (S : Finset (Fin m)) : R :=
  ∏ x ∈ S, ∏ y ∈ S, pairSign π x y

/-- The sign of sorting squares to one. -/
theorem sortSign_mul_self (S : Finset (Fin m)) :
    sortSign (R := R) π S * sortSign π S = 1 := by
  simp only [sortSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => ?_
  unfold pairSign
  split_ifs <;> simp

/-- The sign of sorting is `1` or `-1`. -/
theorem sortSign_eq_or (S : Finset (Fin m)) :
    sortSign (R := R) π S = 1 ∨ sortSign (R := R) π S = -1 := by
  refine Finset.prod_induction _ (fun z : R => z = 1 ∨ z = -1) ?_ (Or.inl rfl) fun x _ =>
    Finset.prod_induction _ (fun z : R => z = 1 ∨ z = -1) ?_ (Or.inl rfl) fun y _ => ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · unfold pairSign
    split_ifs <;> simp

/-- A pair of different indices changes the place of each by the same sign. -/
theorem pairSign_mul_pairSign {x r : Fin m} (h : x ≠ r) :
    pairSign (R := R) π x r * pairSign π r x =
      (if x < r then -1 else 1) * if π x < π r then -1 else 1 := by
  have hπ : π x ≠ π r := fun e => h (π.injective e)
  rcases lt_or_gt_of_ne h with h₁ | h₁ <;> rcases lt_or_gt_of_ne hπ with h₂ | h₂ <;>
    simp [pairSign, h₁, h₁.not_gt, h₂, h₂.not_gt]

/-- A product of signs over a set is the power of `-1` to the number of those that are `-1`. -/
theorem prod_ite_neg_one (S : Finset (Fin m)) (p : Fin m → Prop) [DecidablePred p] :
    ∏ x ∈ S, (if p x then (-1 : R) else 1) = (-1) ^ (S.filter p).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The sign of sorting after an index is added. -/
theorem sortSign_insert {S : Finset (Fin m)} {r : Fin m} (h : r ∉ S) :
    sortSign (R := R) π (insert r S) =
      sortSign π S * (placeSign S r * placeSign (S.map π.toEmbedding) (π r)) := by
  have hr : pairSign (R := R) π r r = 1 := if_neg fun h => lt_irrefl _ h.1
  have key : placeSign (R := R) S r * placeSign (S.map π.toEmbedding) (π r) =
      ∏ x ∈ S, pairSign π x r * pairSign π r x := by
    rw [Finset.prod_congr rfl fun x hx => pairSign_mul_pairSign π (ne_of_mem_of_not_mem hx h),
      Finset.prod_mul_distrib, prod_ite_neg_one, prod_ite_neg_one, placeSign, placeSign,
      Finset.filter_map, Finset.card_map]
    rfl
  rw [key]
  simp only [sortSign, Finset.prod_insert h, Finset.prod_mul_distrib, hr, one_mul]
  ring

/-- The sign of sorting after an index is toggled. -/
theorem sortSign_symmDiff (S : Finset (Fin m)) (r : Fin m) :
    sortSign (R := R) π (symmDiff S {r}) =
      sortSign π S * (placeSign S r * placeSign (S.map π.toEmbedding) (π r)) := by
  by_cases h : r ∈ S
  · have e : symmDiff S {r} = S.erase r := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      grind
    have hp : placeSign (R := R) (S.erase r) r = placeSign S r := by
      simp [placeSign, Finset.filter_erase]
    have hq : placeSign (R := R) ((S.erase r).map π.toEmbedding) (π r) =
        placeSign (S.map π.toEmbedding) (π r) := by
      rw [Finset.map_erase]
      simp [placeSign, Finset.filter_erase]
    have hi := sortSign_insert (R := R) π (Finset.notMem_erase r S)
    rw [Finset.insert_erase h, hp, hq] at hi
    rw [e, hi, mul_assoc, mul_mul_mul_comm, placeSign_mul_self, placeSign_mul_self, mul_one,
      mul_one]
  · have e : symmDiff S {r} = insert r S := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      grind
    rw [e, sortSign_insert π h]

/-- The sets of indices, renamed. -/
def setEquiv : Finset (Fin m) ≃ Finset (Fin n) :=
  π.finsetCongr

/-- The renaming of the indices, with the signs of sorting. -/
def reindex : (Finset (Fin m) →₀ R) ≃ₗ[R] (Finset (Fin n) →₀ R) :=
  LinearEquiv.ofLinearMap
    (Finsupp.linearCombination R fun S => Finsupp.single (setEquiv π S) (sortSign π S))
    (Finsupp.linearCombination R fun T =>
      Finsupp.single ((setEquiv π).symm T) (sortSign π ((setEquiv π).symm T)))
    (Finsupp.lhom_ext fun T c => by
      simp [mul_assoc, sortSign_mul_self])
    (Finsupp.lhom_ext fun S c => by
      simp [mul_assoc, sortSign_mul_self])

/-- The value of the renaming on a basis element. -/
theorem reindex_single (S : Finset (Fin m)) (c : R) :
    reindex π (Finsupp.single S c) =
      Finsupp.single (setEquiv π S) (c * sortSign π S) := by
  simp [reindex]

/-- The coefficients of a renamed element. -/
theorem reindex_apply (x : Finset (Fin m) →₀ R) (S : Finset (Fin m)) :
    reindex π x (setEquiv π S) = x S * sortSign π S := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, add_mul]
  | single T c =>
    rw [reindex_single]
    by_cases h : T = S
    · subst h; simp
    · simp [Ne.symm h]

/-- **The renaming commutes with the differentials.** -/
theorem reindex_differential {a b : Fin m → R} {a' b' : Fin n → R}
    (ha : ∀ r, a' (π r) = a r) (hb : ∀ r, b' (π r) = b r) (x : Finset (Fin m) →₀ R) :
    reindex π (differential a b x) = differential a' b' (reindex π x) := by
  suffices h : (reindex π).toLinearMap ∘ₗ differential a b =
      differential a' b' ∘ₗ (reindex π).toLinearMap from LinearMap.congr_fun h x
  refine Finsupp.lhom_ext' fun S => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply, reindex_single,
    differential, Finsupp.linearCombination_single, one_smul, one_mul, map_sum, Finset.smul_sum,
    Finsupp.smul_single, smul_eq_mul]
  refine Fintype.sum_equiv π _ _ fun r => ?_
  have e : setEquiv π (symmDiff S {r}) = symmDiff (setEquiv π S) {π r} := by
    ext y
    obtain ⟨x, rfl⟩ := π.surjective y
    simp [setEquiv, Equiv.finsetCongr_apply, Finset.mem_symmDiff]
  have hs : π r ∈ setEquiv π S ↔ r ∈ S := by
    simp [setEquiv, Equiv.finsetCongr_apply]
  simp only [e, hs, ha, hb, sortSign_symmDiff]
  congr 1
  have h1 := placeSign_mul_self (R := R) S r
  simp only [placeSign] at h1 ⊢
  simp only [setEquiv, Equiv.finsetCongr_apply]
  linear_combination (sortSign π S * (-1) ^ ((S.map π.toEmbedding).filter (· < π r)).card *
    if r ∈ S then b r else a r) * h1

end FurtherTheory.Koszul

end
