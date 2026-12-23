/-
The flow of one pigment in a plane web.
-/
import Canon.LinkPoly.FoamEvaluation.MembraneData
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackLaws

/-!
# The flow of one pigment

For pigments on the segments of a web each pigment flows between two points with the signed number
of segments there that carry it.

* `GlFoam.PlaneWeb.pigmentFlow`: the flow.
* `GlFoam.PlaneWeb.pigmentFlow_eq`, `GlFoam.PlaneWeb.pigmentFlow_ne_iff`: its values.
* `GlFoam.PlaneWeb.sum_pigmentFlow`: the flows add up to that of the web.
-/

namespace GlFoam

namespace PlaneWeb

variable {N : ℕ} (Γ : PlaneWeb) (γ : Fin Γ.numEdges → Finset (Fin N))

open Classical in
/-- The flow of the pigment `i` from `p` straight to `q`: the segments with `i` that run that way
less those that run back. -/
noncomputable def pigmentFlow (i : Fin N) (p q : ℝ × ℝ) : ℤ :=
  (∑ e ∈ Finset.univ.filter (fun e => Γ.tail e = p ∧ Γ.head e = q), if i ∈ γ e then 1 else 0) -
    ∑ e ∈ Finset.univ.filter (fun e => Γ.tail e = q ∧ Γ.head e = p), if i ∈ γ e then 1 else 0

/-- The flow backwards is the negative one. -/
theorem pigmentFlow_swap (i : Fin N) (p q : ℝ × ℝ) :
    Γ.pigmentFlow γ i q p = -Γ.pigmentFlow γ i p q := by
  simp only [pigmentFlow, neg_sub]

/-- The flow along a segment. -/
theorem pigmentFlow_eq (i : Fin N) (e : Fin Γ.numEdges) :
    Γ.pigmentFlow γ i (Γ.tail e) (Γ.head e) = if i ∈ γ e then 1 else 0 := by
  classical
  have h₁ : Finset.univ.filter (fun x => Γ.tail x = Γ.tail e ∧ Γ.head x = Γ.head e) = {e} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨by simp, fun x hx => ?_⟩
    obtain ⟨ht, hh⟩ := (Finset.mem_filter.1 hx).2
    exact Γ.eq_of_ends (by rw [ht, hh])
  have h₂ : Finset.univ.filter (fun x => Γ.tail x = Γ.head e ∧ Γ.head x = Γ.tail e) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun x _ ⟨ht, hh⟩ => ?_
    obtain rfl : x = e := Γ.eq_of_ends (by rw [ht, hh, Sym2.eq_swap])
    exact Γ.tail_ne_head x ht
  rw [pigmentFlow, h₁, h₂, Finset.sum_singleton, Finset.sum_empty, sub_zero]

/-- There is no flow between points that no segment joins. -/
theorem pigmentFlow_eq_zero (i : Fin N) {p q : ℝ × ℝ}
    (h : ∀ e, s(Γ.tail e, Γ.head e) ≠ s(p, q)) : Γ.pigmentFlow γ i p q = 0 := by
  classical
  rw [pigmentFlow, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero] <;>
    intro e he <;> obtain ⟨ht, hh⟩ := (Finset.mem_filter.1 he).2 <;> refine absurd ?_ (h e)
  · rw [ht, hh, Sym2.eq_swap]
  · rw [ht, hh]

/-- Two pigments flow differently exactly along a segment that carries one of them only. -/
theorem pigmentFlow_ne_iff (i j : Fin N) (p q : ℝ × ℝ) :
    Γ.pigmentFlow γ i p q ≠ Γ.pigmentFlow γ j p q ↔
      ∃ e, s(Γ.tail e, Γ.head e) = s(p, q) ∧ ¬ (i ∈ γ e ↔ j ∈ γ e) := by
  constructor
  · intro hne
    by_cases hex : ∃ e, s(Γ.tail e, Γ.head e) = s(p, q)
    · obtain ⟨e, he⟩ := hex
      refine ⟨e, he, fun hiff => hne ?_⟩
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [pigmentFlow_eq, hiff]
      · rw [pigmentFlow_swap, Γ.pigmentFlow_swap γ j (Γ.tail e)]
        simp [pigmentFlow_eq, hiff]
    · simp only [not_exists] at hex
      exact absurd (by rw [Γ.pigmentFlow_eq_zero γ i hex, Γ.pigmentFlow_eq_zero γ j hex]) hne
  · rintro ⟨e, he, hiff⟩ heq
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hi : i ∈ γ e <;> by_cases hj : j ∈ γ e <;> simp_all [pigmentFlow_eq]
    · rw [pigmentFlow_swap, Γ.pigmentFlow_swap γ j (Γ.tail e)] at heq
      by_cases hi : i ∈ γ e <;> by_cases hj : j ∈ γ e <;> simp_all [pigmentFlow_eq]

/-- The flows of all pigments add up to the flow of the web. -/
theorem sum_pigmentFlow (hγ : ∀ e, (γ e).card = Γ.thickness e) (p q : ℝ × ℝ) :
    ∑ i, Γ.pigmentFlow γ i p q = Γ.netFlow p q := by
  classical
  simp only [pigmentFlow, netFlow, Finset.sum_sub_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;> refine Finset.sum_congr rfl fun e _ => ?_ <;>
    simp [← hγ e]

end PlaneWeb

end GlFoam
