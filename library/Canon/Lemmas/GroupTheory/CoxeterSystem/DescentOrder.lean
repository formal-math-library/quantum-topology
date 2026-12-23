/-
A numbering of a Coxeter group that increases away from the descents.
-/
import Mathlib.Combinatorics.Colex
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.Logic.Encodable.Basic

/-!
# A numbering along descents

When the right descents of every element of a countable Coxeter group are finite, the elements can
be numbered so that the number drops at each descent.  The numbering may be asked to be constant
on the classes of an equivalence relation that keeps lengths and carries descents to descents.

## Main results

* `CoxeterSystem.exists_descent_numbering`.
-/

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **A numbering that drops at descents**, one value for each class of a relation that keeps
lengths and descents. -/
theorem exists_descent_numbering [Countable W] (R : Setoid W)
    (hfin : ∀ d, {i | cs.IsRightDescent d i}.Finite)
    (hlen : ∀ d e, R.r d e → cs.length d = cs.length e)
    (hdesc : ∀ d e, R.r d e → ∀ i, cs.IsRightDescent d i →
      ∃ j, cs.IsRightDescent e j ∧ R.r (d * cs.simple i) (e * cs.simple j)) :
    ∃ f : W → ℕ, (∀ d i, cs.IsRightDescent d i → f (d * cs.simple i) < f d) ∧
      ∀ d e, f d = f e ↔ R.r d e := by
  classical
  have : Countable (Quotient R) := Quotient.mk''_surjective.countable
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (Quotient R)
  let idx : W → ℕ := fun d => enc ⟦d⟧
  have hidx : ∀ d e, idx d = idx e ↔ R.r d e := fun d e => henc.eq_iff.trans Quotient.eq
  -- the classes that lie below an element, found in a given number of steps
  let g : ℕ → W → Finset ℕ := fun m => Nat.rec (fun d => {idx d})
    (fun _ ih d => insert (idx d) ((hfin d).toFinset.biUnion fun i => ih (d * cs.simple i))) m
  have hmem : ∀ m d x, x ∈ g (m + 1) d ↔
      x = idx d ∨ ∃ i, cs.IsRightDescent d i ∧ x ∈ g m (d * cs.simple i) := by
    simp [g]
  let S : W → Finset ℕ := fun d => g (cs.length d) d
  have hstep : ∀ d i, cs.IsRightDescent d i →
      S (d * cs.simple i) = g (cs.length d - 1) (d * cs.simple i) := fun d i hi => by
    have h := cs.isRightDescent_iff.1 hi
    simp only [S]
    rw [← h, Nat.add_sub_cancel]
  -- what is below is shorter or the element itself
  have hle : ∀ m d, ∀ x ∈ g m d, ∃ e, idx e = x ∧ cs.length e ≤ cs.length d ∧
      (cs.length e = cs.length d → R.r e d) := by
    intro m
    induction m with
    | zero =>
      intro d x hx
      exact ⟨d, (Finset.mem_singleton.1 hx).symm, le_rfl, fun _ => R.refl' d⟩
    | succ m ih =>
      intro d x hx
      rcases (hmem m d x).1 hx with rfl | ⟨i, hi, hx⟩
      · exact ⟨d, rfl, le_rfl, fun _ => R.refl' d⟩
      · obtain ⟨e, he, hl, -⟩ := ih _ x hx
        have := cs.isRightDescent_iff.1 hi
        exact ⟨e, he, by omega, fun h => by omega⟩
  have hself : ∀ d, idx d ∈ S d := fun d => by
    simp only [S]
    cases h : cs.length d with
    | zero => exact Finset.mem_singleton_self _
    | succ m => exact (hmem m d _).2 (Or.inl rfl)
  have hinv : ∀ m d e, R.r d e → g m d ⊆ g m e := by
    intro m
    induction m with
    | zero =>
      intro d e h x hx
      exact Finset.mem_singleton.2 ((Finset.mem_singleton.1 hx).trans ((hidx d e).2 h))
    | succ m ih =>
      intro d e h x hx
      refine (hmem m e x).2 ((hmem m d x).1 hx |>.imp (fun hx => hx.trans ((hidx d e).2 h)) ?_)
      rintro ⟨i, hi, hxi⟩
      obtain ⟨j, hj, hR⟩ := hdesc d e h i hi
      exact ⟨j, hj, ih _ _ hR hxi⟩
  refine ⟨fun d => ∑ x ∈ S d, 2 ^ x, fun d i hi => ?_, fun d e => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hsub : S (d * cs.simple i) ⊆ S d := fun x hx => by
      rw [hstep d i hi] at hx
      have h := cs.isRightDescent_iff.1 hi
      show x ∈ g (cs.length d) d
      rw [← h]
      exact (hmem _ d x).2 (Or.inr ⟨i, hi, by rwa [← h, Nat.add_sub_cancel] at hx⟩)
    have hnot : idx d ∉ S (d * cs.simple i) := fun hx => by
      obtain ⟨e, he, hl, -⟩ := hle _ _ _ hx
      have h1 := cs.isRightDescent_iff.1 hi
      have h2 := hlen e d ((hidx e d).1 he)
      omega
    exact Finset.sum_lt_sum_of_subset hsub (hself d) hnot (Nat.two_pow_pos _) fun _ _ _ => Nat.zero_le _
  · have hS : S d = S e := Finset.geomSum_injective le_rfl h
    obtain ⟨e', he', hle₁, heq⟩ := hle _ e _ (hS ▸ hself d)
    obtain ⟨d', hd', hle₂, -⟩ := hle _ d _ (hS ▸ hself e)
    have h1 := hlen _ _ ((hidx _ _).1 he')
    have h2 := hlen _ _ ((hidx _ _).1 hd')
    exact R.trans' (R.symm' ((hidx _ _).1 he')) (heq (by omega))
  · have hS : S d = S e := by
      show g (cs.length d) d = g (cs.length e) e
      rw [hlen d e h]
      exact (hinv _ d e h).antisymm (hinv _ e d (R.symm' h))
    simp only [hS]

end CoxeterSystem
