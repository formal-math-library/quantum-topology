/-
The crossings and dots of a scanned foam.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Decorated

/-!
# The crossings and dots of a scanned foam

## Main results

* `FoamCat.SpaceFoam.IsScan.mem_corners_iff`: the crossings and dots are nodes.
-/

open Set FurtherNotions.PlanarIsotopy

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {N : ℕ} {x w : List ℕ} {D : List Layer}
  {z : ℕ → ℂ} {a b : ℕ → ℕ} {I : Set ℝ} {q : ℂ}

/-- A slice meets neither crossings nor dots. -/
theorem IsSlice.notMem_corners (h : F.IsSlice I q.im w) (hq : q.re ∈ I) : q ∉ F.corners := by
  rintro (⟨i, rfl⟩ | ⟨i, j, hij, hi, hj⟩)
  · exact h.dot_notMem i rfl hq
  · obtain ⟨xs, -, hxs, h₁⟩ := h.exists_zip
    obtain ⟨m, hm, hi'⟩ := List.mem_iff_getElem.1 ((h₁ q.re i).1 ⟨hq, hi⟩)
    obtain ⟨n, hn, hj'⟩ := List.mem_iff_getElem.1 ((h₁ q.re j).1 ⟨hq, hj⟩)
    rw [List.getElem_zip, Prod.mk.injEq] at hi' hj'
    have h₂ := List.pairwise_iff_getElem.1 hxs
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · exact (h₂ m n _ _ hmn).ne (hi'.1.trans hj'.1.symm)
    · exact hij (hi'.2.symm.trans hj'.2)
    · exact (h₂ n m _ _ hmn).ne (hj'.1.trans hi'.1.symm)

/-- A node is a crossing or a dot if it is a disc. -/
theorem IsNodeAt.mem_corners_iff {g : Node} (h : F.IsNodeAt κ q g) : q ∈ F.corners ↔ g.IsDisc := by
  cases g with
  | cup k =>
    refine iff_of_false ?_ id
    rintro (⟨i, hi⟩ | ⟨i, j, hij, hi, hj⟩)
    · exact h.2.2.2.2 i hi
    · have := h.2.2.2.1
      exact hij ((by_contra fun h => this i h hi).trans (by_contra fun h => this j h hj).symm)
  | cap k =>
    refine iff_of_false ?_ id
    rintro (⟨i, hi⟩ | ⟨i, j, hij, hi, hj⟩)
    · exact h.2.2.2.2 i hi
    · have := h.2.2.2.1
      exact hij ((by_contra fun h => this i h hi).trans (by_contra fun h => this j h hj).symm)
  | cross k l =>
    refine iff_of_true (.inr ⟨k, l, ?_, h.1, h.2.1⟩) trivial
    rintro rfl
    exact lt_irrefl _ h.2.2.2.2.1
  | dot k l m => exact iff_of_true (.inl ⟨_, h.2.choose_spec.1⟩) trivial

/-- **The crossings and dots of a scanned foam are the nodes that are discs.** -/
theorem IsScan.mem_corners_iff (hF : F.IsLeftDirected κ N) (h : F.IsScan κ x D z a b) :
    q ∈ F.corners ↔ ∃ k, ∃ hk : k < D.length, z k = q ∧ D[k].2.1.IsDisc := by
  constructor
  · intro hq
    obtain ⟨k, hk, he⟩ : ∃ k < D.length, (z k).im = q.im := by
      by_contra! h'
      rcases le_total 1 |q.im| with h₁ | h₁
      · obtain ⟨w, hw⟩ := hF.ends _ h₁
        exact hw.notMem_corners (mem_univ _) hq
      · exact (h.isSlice _ (abs_le.1 h₁) h').notMem_corners (mem_univ _) hq
    rcases lt_trichotomy q.re (z k).re with h₁ | h₁ | h₁
    · exact ((he ▸ h.isSlice_left k hk).notMem_corners h₁ hq).elim
    · obtain rfl : z k = q := Complex.ext h₁.symm he
      exact ⟨k, hk, rfl, (h.isNodeAt k hk).mem_corners_iff.1 hq⟩
    · exact ((he ▸ h.isSlice_right k hk).notMem_corners h₁ hq).elim
  · rintro ⟨k, hk, rfl, h'⟩
    exact (h.isNodeAt k hk).mem_corners_iff.2 h'

end FoamCat.SpaceFoam
