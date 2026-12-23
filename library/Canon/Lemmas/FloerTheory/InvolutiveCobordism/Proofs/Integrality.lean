/-
The integral shift of the minus grading over an integral homology sphere.
-/
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.SpinClass
import Canon.HeegaardFloer.MinusGrading
import Canon.Lemmas.HeegaardFloer.MinusGrading

/-!
# Integral shifts

Every diagram of an integral homology sphere has a generator, of its one `Spin^c` structure, so
when the degrees of generators are integers the shift of a minus grading is one.

## Main results

* `FloerTheory.InvolutiveCobordism.spinGenerators_nonempty`: a generator at every vertex.
* `FloerTheory.InvolutiveCobordism.exists_int_shift`: the shift is an integer.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.InvolutiveCobordism

/-- Every diagram of an integral homology sphere has a generator of its structure. -/
theorem spinGenerators_nonempty {X : BasedThreeManifold}
    (h : Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier)
    (D : AnalyticDiagram X.orientation) (s : X.SpinClass) : (D.spinGenerators s).Nonempty := by
  obtain ⟨x⟩ : Nonempty D.Generator := by
    rcases Nat.eq_zero_or_pos D.genus with hg | hg
    · have : IsEmpty (Fin (D.genus + 1 - 1)) :=
        ⟨fun k => absurd k.2 (by omega)⟩
      exact ⟨⟨SymmetricProductSpace.mk isEmptyElim, ⟨isEmptyElim, isEmptyElim, rfl⟩,
        ⟨isEmptyElim, isEmptyElim, rfl⟩⟩⟩
    · obtain ⟨a, b, u, lab, -, -, -, -, -, hodd⟩ :=
        CrossingRing.exists_label_of_isRationalHomologySphere (isRationalHomologySphere h) D hg
      obtain ⟨x, -⟩ := Set.nonempty_of_ncard_ne_zero (hodd 0).pos.ne'
      exact ⟨x⟩
  obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x
  obtain ⟨u⟩ := nonempty_unique_spinClass X h
  rw [u.uniq s, ← u.uniq t]
  exact ⟨x, ht⟩

/-- Integral degrees of generators make the shift of a minus grading an integer. -/
theorem exists_int_shift {X : BasedThreeManifold}
    (h : Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier) {deg : DegreeFamily}
    (hint : ∀ D : AnalyticDiagram X.orientation, 0 < D.genus → ∀ x, ∃ k : ℤ, deg D x = k)
    {f : Flavour} {s : X.SpinClass} {n : FloerVertex X f s}
    {gr : n.diagram.spinGenerators s × f.levels → ℤ} {c : ℚ}
    (hn : n.IsMinusGrading deg gr c) : ∃ k : ℤ, c = k := by
  obtain ⟨M, hM, -⟩ := hn.exists_isLiftedGrading
  obtain ⟨x, hx⟩ := spinGenerators_nonempty h n.diagram s
  obtain ⟨k, hk⟩ : ∃ k : ℤ, deg n.diagram x = k := by
    rcases Nat.eq_zero_or_pos n.diagram.genus with hg | hg
    · exact ⟨0, by rw [hn.2.2.2.1 hg x hx]; simp⟩
    · exact hint n.diagram hg x
  refine ⟨k - M x, ?_⟩
  have := hM.2 x hx
  rw [hk] at this
  push_cast
  linarith

end FloerTheory.InvolutiveCobordism
