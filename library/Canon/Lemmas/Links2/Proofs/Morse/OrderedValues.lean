import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.Ordered
import Canon.Published2.Morse.Ordered

/-!
# Values of critical points in the order of the indices

The proofs on handles of four-manifolds separate the critical points of index at most one, of index
two and of index at least three by two levels.  These are separating levels of the Morse function.

## Main results

* `Published2.Links.Morse.hasOrderedValues_iff`: the levels of the proofs are the separating levels
  at the indices one and two.
-/

open Manifold
open scoped Manifold ContDiff

namespace Published2.Links.Morse

/-- **The values are ordered in the sense of the proofs exactly if they are distinct and the two
levels separate the critical points at the indices one and two.** -/
theorem hasOrderedValues_iff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hnd : ∀ p, IsCriticalPoint I f p → IsNondegenerateCriticalPointB I f p) {a b : ℝ}
    (hab : a < b) :
    HandleCalculus.Rechart.HasOrderedValues (fun p : {p // IsCriticalPoint I f p} => f p)
        (fun p => morseIndexB I f p) a b ↔
      Set.InjOn f {p | IsCriticalPoint I f p} ∧ Published2.Morse.IsSeparatingLevel I f 1 a ∧
        Published2.Morse.IsSeparatingLevel I f 2 b := by
  constructor
  · intro h
    refine ⟨fun p hp q hq hpq => congrArg Subtype.val (@h.injective ⟨p, hp⟩ ⟨q, hq⟩ hpq),
      ⟨hf, hnd, fun p hp hk => h.low ⟨p, hp⟩ hk, fun p hp hk => ?_⟩,
      ⟨hf, hnd, fun p hp hk => ?_, fun p hp hk => h.high ⟨p, hp⟩ hk⟩⟩
    · rcases (Nat.succ_le_of_lt hk).eq_or_lt with h2 | h2
      · exact (h.middle ⟨p, hp⟩ h2.symm).1
      · exact hab.trans (h.high ⟨p, hp⟩ h2)
    · rcases hk.eq_or_lt with h2 | h2
      · exact (h.middle ⟨p, hp⟩ h2).2
      · exact (h.low ⟨p, hp⟩ (Nat.le_of_lt_succ h2)).trans hab
  · rintro ⟨hinj, ha, hb⟩
    exact ⟨hab, fun p q hpq => Subtype.ext (hinj p.2 q.2 hpq), fun p hp => ha.lt_of_le p p.2 hp,
      fun p hp => ⟨ha.lt_of_lt p p.2 (by rw [hp]; exact one_lt_two), hb.lt_of_le p p.2 hp.le⟩,
      fun p hp => hb.lt_of_lt p p.2 hp⟩

end Published2.Links.Morse
