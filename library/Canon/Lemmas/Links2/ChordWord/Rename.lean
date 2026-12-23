/-
The value of a chord diagram does not depend on the names of the chords.
-/
import Canon.Lemmas.Links2.ChordWord.LieValue
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Renaming the chords

The words of a chord diagram on lines determine the diagram up to the names of the chords.  The
value of the diagram for a Lie algebra with a tensor is the same for all names.

## Main result

* `Published2.ChordWord.lieValue_eq_of_equivalent`
-/

open scoped TensorProduct

namespace Published2.ChordWord

open UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] {n m : ℕ}
  {κ : Type*} (x y : κ → g)

/-- The first end of a chord is the one before which there is no other. -/
theorem eq_firstEnd_iff (w : ChordWord (Fin n) (Fin 0) (Fin m)) (p : Fin w.ends.length) :
    p = w.firstEnd w.ends[p].2 ↔ ∀ r : Fin w.ends.length, w.ends[r].2 = w.ends[p].2 → p ≤ r := by
  have hlt := w.firstEnd_lt_secondEnd w.ends[p].2
  refine ⟨fun h r hr => ?_, fun h => ?_⟩
  · rcases (w.snd_ends_eq_iff _ r).1 hr with e | e
    · exact (h.trans e.symm).le
    · exact ((h.trans_lt hlt).trans_eq e.symm).le
  · refine ((w.snd_ends_eq_iff _ p).1 rfl).resolve_right fun e => ?_
    exact (h _ ((w.snd_ends_eq_iff _ _).2 (.inl rfl))).not_gt (hlt.trans_eq e.symm)

/-- Equivalent words have the same ends of chords, up to the names of the chords. -/
theorem exists_ends_eq_map {w v : ChordWord (Fin n) (Fin 0) (Fin m)} (h : w.Equivalent v) :
    ∃ τ : Equiv.Perm (Fin m), v.ends = w.ends.map (Prod.map id τ) := by
  obtain ⟨τ, hτ, -⟩ := h
  refine ⟨τ, ?_⟩
  rw [ends, ends, List.map_flatMap]
  refine List.flatMap_congr fun l _ => ?_
  rw [← hτ l, List.map_map, List.map_map]
  rfl

/-- **The value of a chord diagram does not depend on the names of the chords.** -/
theorem lieValue_eq_of_equivalent {w v : ChordWord (Fin n) (Fin 0) (Fin m)} (h : w.Equivalent v)
    (t : g ⊗[k] g) : w.lieValue t = v.lieValue t := by
  obtain ⟨N, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq t
  obtain ⟨τ, hτ⟩ := exists_ends_eq_map h
  have hlen : v.ends.length = w.ends.length := by rw [hτ, List.length_map]
  have hget (p : Fin w.ends.length) :
      v.ends[Fin.cast hlen.symm p] = (w.ends[p].1, τ w.ends[p].2) := by
    simp only [hτ, Fin.getElem_fin, List.getElem_map, Fin.val_cast]
    rfl
  have hfst (p : Fin w.ends.length) :
      Fin.cast hlen.symm p = v.firstEnd (τ w.ends[p].2) ↔ p = w.firstEnd w.ends[p].2 := by
    have h1 := eq_firstEnd_iff v (Fin.cast hlen.symm p)
    rw [hget] at h1
    rw [h1, eq_firstEnd_iff, ← (finCongr hlen.symm).forall_congr_right]
    refine forall_congr' fun r => imp_congr ?_ Iff.rfl
    rw [finCongr_apply, hget, τ.injective.eq_iff]
  rw [lieValue_sum, lieValue_sum, ← (Equiv.arrowCongr τ.symm (Equiv.refl (Fin N))).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [List.ofFn_congr hlen]
  refine congrArg (fun F => (List.ofFn F).prod) (funext fun p => ?_)
  simp only [stateAt, hget, hfst]
  rfl

end Published2.ChordWord
