/-
Diagrams without crossings in the proofs and the official crossingless multicurves.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.Multicurve
import Canon.Other.Proofs.Skein.Marked.Lamination
import Canon.Published2.MarkedSurface.Crossingless

/-!
# Diagrams without crossings

A curve diagram of the proofs has no crossing when two inner parameters of its curves give the same
point only if they are one parameter, up to periods.  The official notion asks that no point outside
the marked points lies on two strands of the multicurve.  The two agree for every diagram.
-/

open Set

namespace Published2.Links.MarkedSurface

attribute [local instance] finrank_plane

variable {S : Canon.MarkedSurface} {D : Canon.MarkedSurface.CurveDiagram S}

/-- Every inner parameter of a curve agrees, up to periods of a loop, with a parameter of a strand
at the same point. -/
theorem exists_mem_multicurveStrands {i : Fin D.numCurves} {s : ℝ}
    (hs : s ∈ Canon.MarkedSurface.innerDomain (D.isArc i)) :
    ∃ k : ℤ, (multicurveIndex D i, s + k) ∈
      Skein.multicurveStrands (multicurve D) (D.curve i s) := by
  have hp := D.isTransverse.notMem_marked hs
  simp only [mem_multicurveStrands hp]
  cases hi : D.isArc i
  · refine ⟨-⌊s⌋, trivial, fun _ => ?_, ?_⟩
    · rw [Int.cast_neg, ← sub_eq_add_neg]
      exact ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
    · have := (D.isTransverse.periodic hi).int_mul (-⌊s⌋) s
      rwa [mul_one] at this
  · exact ⟨0, by simpa [hi] using hs, by simp, by simp⟩

/-- **Crossingless diagrams.**  A curve diagram has no crossing in the sense of the proofs exactly
when its multicurve is crossingless in the official sense. -/
theorem isCrossingless_iff :
    D.IsCrossingless ↔ Published2.MarkedSurface.IsCrossingless (multicurve D) := by
  constructor
  · rintro h p hp ⟨x, s⟩ hs ⟨y, t⟩ ht
    obtain ⟨i, rfl⟩ := (multicurveIndex D).surjective x
    obtain ⟨j, rfl⟩ := (multicurveIndex D).surjective y
    rw [mem_multicurveStrands hp] at hs ht
    obtain ⟨rfl, k, rfl⟩ := h i j s hs.1 t ht.1 (hs.2.2.trans ht.2.2.symm)
    obtain ⟨h1, h2⟩ : s ∈ Ico (0 : ℝ) 1 ∧ s + k ∈ Ico (0 : ℝ) 1 := by
      cases hi : D.isArc i
      · exact ⟨hs.2.1 hi, ht.2.1 hi⟩
      · have h1 := hs.1
        have h2 := ht.1
        rw [hi] at h1 h2
        exact ⟨Ioo_subset_Ico_self h1, Ioo_subset_Ico_self h2⟩
    have hk : k = 0 := by
      have h3 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h1.1, h2.2]
      have h4 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [h1.2, h2.1]
      rw [Int.cast_lt] at h3 h4
      omega
    rw [hk, Int.cast_zero, add_zero]
  · intro h i j s hs t ht e
    obtain ⟨k, hk⟩ := exists_mem_multicurveStrands hs
    obtain ⟨l, hl⟩ := exists_mem_multicurveStrands ht
    have := h _ (D.isTransverse.notMem_marked hs) hk (e ▸ hl)
    obtain ⟨h1, h2⟩ := Prod.mk.inj this
    refine ⟨(multicurveIndex D).injective h1, k - l, ?_⟩
    push_cast
    linarith

end Published2.Links.MarkedSurface
