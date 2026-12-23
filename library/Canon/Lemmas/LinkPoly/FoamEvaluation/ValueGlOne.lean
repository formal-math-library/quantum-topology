/-
The value of a web of thickness one for one pigment.
-/
import Canon.LinkPoly.MOYEvaluation

/-!
# The value of a web of thickness one for one pigment

With one pigment every edge of a web of thickness one carries the same colour, so the web has
exactly one colouring and the value one.
-/

namespace GlFoam

namespace PlaneWeb

variable (Γ : PlaneWeb)

/-- With one pigment a web of thickness one has the value one. -/
theorem moyEvaluation_one_of_thickness_eq_one (h : ∀ e, Γ.thickness e = 1) :
    Γ.moyEvaluation 1 = 1 := by
  classical
  have hcol : Γ.IsColouring (N := 1) fun _ => {0} := by
    have card : ∀ p, (Finset.univ.filter fun e => Γ.head e = p).card =
        (Finset.univ.filter fun e => Γ.tail e = p).card := fun p => by
      have := Γ.flow p
      simp only [h, Finset.sum_const, smul_eq_mul, mul_one] at this
      exact this
    have le_one : ∀ p, (Finset.univ.filter fun e => Γ.head e = p).card ≤ 1 := fun p => by
      by_contra hc
      have hd : Disjoint (Finset.univ.filter fun e => Γ.tail e = p)
          (Finset.univ.filter fun e => Γ.head e = p) := Finset.disjoint_filter.2 fun e _ ht hh =>
        Γ.tail_ne_head e (ht.trans hh.symm)
      have hu := Finset.card_union_of_disjoint hd
      rw [← Finset.filter_or, ← card p] at hu
      obtain ⟨e, he⟩ := Finset.card_pos.1
        (show 0 < (Finset.univ.filter fun e => Γ.head e = p).card by omega)
      have hdeg := Γ.degree p (Or.inr ⟨e, (Finset.mem_filter.1 he).2⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
      omega
    refine ⟨fun e => by simp [h], fun e e' hne he => ?_, fun e e' hne he => ?_, fun p i => ?_⟩
    · exact absurd (Finset.card_le_one.1 (le_one (Γ.head e)) e (by simp) e' (by simp [he])) hne
    · refine absurd (Finset.card_le_one.1 ((card (Γ.tail e)).symm ▸ le_one (Γ.tail e)) e
        (by simp) e' (by simp [he])) hne
    · have hpos := card p
      rw [Subsingleton.elim i 0]
      simp only [Finset.mem_singleton, and_true]
      constructor <;> rintro ⟨e, rfl⟩
      · obtain ⟨e', he'⟩ := Finset.card_pos.1 (hpos ▸ Finset.card_pos.2 ⟨e, by simp⟩)
        exact ⟨e', (Finset.mem_filter.1 he').2⟩
      · obtain ⟨e', he'⟩ := Finset.card_pos.1 (hpos.symm ▸ Finset.card_pos.2 ⟨e, by simp⟩)
        exact ⟨e', (Finset.mem_filter.1 he').2⟩
  have hset : Γ.colourings 1 = {fun _ => {0}} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hcol⟩,
      fun c hc => funext fun e => ?_⟩
    refine (Finset.eq_of_subset_of_card_le (fun i _ => ?_) ?_)
    · simp [Subsingleton.elim i 0]
    · rw [(Finset.mem_filter.1 hc).2.1 e, h e, Finset.card_singleton]
  simp [moyEvaluation, hset, colouringDegree]

end PlaneWeb

end GlFoam
