/-
Closures with tubes of all braids.
-/
import Canon.Lemmas.Kirby.BraidExterior.Closure
import Canon.Lemmas.Kirby.BraidExterior.ExteriorPiece

/-!
# Closures of all braids, with tubes

The braid on no strand is read as the braid on one strand, so that every closure has a component;
this respects Markov equivalence.

* `Braid.padStrand`: the padded braid, with `Braid.MarkovEquiv.padStrand`.
* `Braid.closureTube`: a closure with a tube of each padded braid.
-/

noncomputable section

namespace Braid

/-- The braid on no strand read as the braid on one strand. -/
def padStrand : (Σ n, BraidGroup n) → Σ n, BraidGroup n
  | ⟨0, _⟩ => ⟨1, 1⟩
  | ⟨n + 1, β⟩ => ⟨n + 1, β⟩

theorem padStrand_pos : ∀ x : Σ n, BraidGroup n, 0 < (padStrand x).1
  | ⟨0, _⟩ => one_pos
  | ⟨n + 1, _⟩ => n.succ_pos

/-- Padding respects Markov equivalence. -/
theorem MarkovEquiv.padStrand {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y) :
    MarkovEquiv (Braid.padStrand x) (Braid.padStrand y) := by
  have hstab : ∀ {u v : Σ n, BraidGroup n}, IsStabilisation u v →
      Braid.padStrand u = u ∧ Braid.padStrand v = v := by
    rintro ⟨n, β⟩ v ⟨i, hi, hv⟩
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨i.val, hi.symm⟩
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl⟩
  induction h with
  | rel u v huv =>
    rcases huv with ⟨α, rfl⟩ | h | h
    · obtain ⟨_ | n, β⟩ := u
      · exact .refl _
      · exact .rel _ _ (Or.inl ⟨α, rfl⟩)
    · rw [(hstab h).1, (hstab h).2]
      exact .rel _ _ (Or.inr (Or.inl h))
    · rw [(hstab h).1, (hstab h).2]
      exact .rel _ _ (Or.inr (Or.inr h))
  | refl u => exact .refl _
  | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans u v w _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- A closure, with a tube, of each padded braid. -/
def closureTube (x : Σ n, BraidGroup n) : ClosureTube (padStrand x).2 :=
  (nonempty_closureTube _).some

end Braid

end
