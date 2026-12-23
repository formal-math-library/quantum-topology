/-
Triples of families of circles with the families in another order.
-/
import Canon.HeegaardFloer.TwoHandleTriple

/-!
# Permuted families

The boundary of a triply periodic domain of three families of circles is the same for every order of
the families, and so is general position.

## Main results

* `FloerAnalysis.IsPointedTriple.swap`: the first two families interchanged.
* `FloerTheory.AbsoluteGrading.hasPeriodicBoundary_comm₁₂`,
  `FloerTheory.AbsoluteGrading.hasPeriodicBoundary_comm₂₃`: two families interchanged.
-/

open Set FloerAnalysis Manifold3

/-- The first two families of a triple in general position may change places. -/
theorem FloerAnalysis.IsPointedTriple.swap {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {a b c : Fin d → Circle → S} {z : S}
    (h : IsPointedTriple a b c z) : IsPointedTriple b a c z := by
  obtain ⟨hS, ha, hb, hc, hab, hac, hbc, htri⟩ := h
  refine ⟨hS, hb, ha, hc, fun i j s t e he => hab j i t s e.symm ?_, hbc, hac, ?_⟩
  · rw [crossingSign, show ((starRingEnd ℂ) (HeegaardFloer.velocity (a j) t) *
        HeegaardFloer.velocity (b i) s).im = -((starRingEnd ℂ) (HeegaardFloer.velocity (b i) s) *
          HeegaardFloer.velocity (a j) t).im by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring, Left.sign_neg]
    simpa [crossingSign] using he
  · rwa [inter_comm (circleSet b)]

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {P : S → ℤ} {ja jb jc : Fin d → ℤ}

/-- The first two families of a boundary interchanged. -/
theorem hasPeriodicBoundary_comm₁₂ (h : HasPeriodicBoundary a b c z P ja jb jc) :
    HasPeriodicBoundary b a c z P jb ja jc := by
  have e : offTriple b a c = offTriple a b c := by simp only [offTriple, union_comm (circleSet b)]
  exact ⟨by rw [e]; exact h.1, h.2.1, h.2.2.2.1, h.2.2.1,
    by simpa only [union_comm (circleSet b)] using h.2.2.2.2⟩

/-- The last two families of a boundary interchanged. -/
theorem hasPeriodicBoundary_comm₂₃ (h : HasPeriodicBoundary a b c z P ja jb jc) :
    HasPeriodicBoundary a c b z P ja jc jb := by
  have e : offTriple a c b = offTriple a b c := by simp only [offTriple, union_right_comm]
  exact ⟨by rw [e]; exact h.1, h.2.1, by simpa only [union_comm (circleSet c)] using h.2.2.1,
    h.2.2.2.2, h.2.2.2.1⟩

end FloerTheory.AbsoluteGrading
