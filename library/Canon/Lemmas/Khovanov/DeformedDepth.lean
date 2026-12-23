/-
A crossing change moves the boundary depth of the deformed complex by at most one.
-/
import Canon.Lemmas.Filtration.Collapse
import Canon.Lemmas.Khovanov.DeformedCrossingChange
import Canon.Lemmas.Khovanov.DeformedDegree

/-!
# Boundary depth and crossing changes

The deformed complexes of two diagrams that differ by a change of a crossing with a unit
coefficient are one complex with two filtrations by the quantum degree, which lie at a distance of
one or two steps in one direction.  So the boundary depths differ by at most one.

## Main results

* `KhovanovB.hasBoundaryDepth_crossingChange`: the boundary depth after changing a crossing back
  is at most one more.
-/

namespace KhovanovB

open Diagram CubeCommutes

/-- **A crossing change costs one page.**  Let the deformed complex of the diagram with the
crossing `i` changed have boundary depth at most `b` for the filtration `G'` by the quantum degree,
with steps of two degrees.  If the coefficient at `i` is a unit, the deformed complex of the
diagram has boundary depth at most `b + 1` for its filtration `G`. -/
theorem hasBoundaryDepth_crossingChange {R : Type*} [CommRing R] {D : PD} {i : D.Crossing}
    (o : D.Orientation) {a : D.Crossing → R} (ha : IsUnit (a i)) (N : ℤ) {b : ℤ}
    (h : FilteredComplex.HasBoundaryDepth
      (Matrix.vecMulLinear (Matrix.of fun x y =>
        deformedMatrix (D.crossingChange i).circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) a (EnhancedState.equivSigma _ x)
          (EnhancedState.equivSigma _ y)))
      (fun p => ⨆ (j : ℤ) (_ : j - N ≤ -2 * p),
        quantumGrading R (D.crossingChange i) (o.crossingChange i) j) b) :
    FilteredComplex.HasBoundaryDepth
      (Matrix.vecMulLinear (Matrix.of fun x y =>
        deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) a
          (EnhancedState.equivSigma _ x) (EnhancedState.equivSigma _ y)))
      (fun p => ⨆ (j : ℤ) (_ : j - N ≤ -2 * p), quantumGrading R D o j) (b + 1) := by
  set T := changeChains D i ha with hT
  -- the filtration of the changed diagram, on the chains of the diagram
  set G : ℤ → Submodule R (EnhancedState D → R) := fun p =>
    (⨆ (j : ℤ) (_ : j - N ≤ -2 * p),
      quantumGrading R (D.crossingChange i) (o.crossingChange i) j).comap T.toLinearMap with hG
  have hd : FilteredComplex.HasBoundaryDepth
      (Matrix.vecMulLinear (Matrix.of fun x y =>
        deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) a
          (EnhancedState.equivSigma _ x) (EnhancedState.equivSigma _ y))) G b :=
    h.of_linearEquiv T (changeChains_vecMul D i ha) fun _ _ => Iff.rfl
  have hne : ∀ (f : EnhancedState D → R) x, T f x ≠ 0 ↔ f (crossingChangeGen D i x) ≠ 0 :=
    fun f x => by
      rw [hT, changeChains_apply]
      exact not_congr (IsUnit.mul_right_eq_zero (isUnit_changeFactor ha _))
  have hmem : ∀ p f, f ∈ G p ↔ ∀ x, f (crossingChangeGen D i x) ≠ 0 →
      x.quantumDegree (o.crossingChange i) - N ≤ -2 * p := fun p f => by
    refine (mem_iSup_quantumGrading_iff (D := D.crossingChange i) (o.crossingChange i)
      (P := fun j => j - N ≤ -2 * p) (f := T f)).trans ?_
    simp only [hne]
  have hs : D.sign o i = 1 ∨ D.sign o i = -1 := by
    unfold PD.sign
    split_ifs <;> simp
  have hq := quantumDegree_crossingChangeGen D i o
  rcases hs with hs | hs
  · -- a positive crossing: the quantum degree falls by two or four
    have h1 : ∀ q : ℤ, (⨆ (j : ℤ) (_ : j - N ≤ -2 * q), quantumGrading R D o j) ≤ G (q + 1) :=
      fun q f hf => (hmem _ f).2 fun x hx => by
        have h2 := (mem_iSup_quantumGrading_iff o (P := fun j => j - N ≤ -2 * q)).1 hf _ hx
        rw [hq, hs]
        split_ifs <;> omega
    have h2 : ∀ q : ℤ, G q ≤ ⨆ (j : ℤ) (_ : j - N ≤ -2 * (q - 2)), quantumGrading R D o j :=
      fun q f hf => (mem_iSup_quantumGrading_iff o).2 fun y hy => by
        obtain ⟨x, rfl⟩ := (crossingChangeGen D i).surjective y
        have h2 := (hmem _ f).1 hf x hy
        rw [hq, hs] at h2
        split_ifs at h2 <;> omega
    have := hd.of_shift h1 h2
    rwa [show b + 2 - 1 = b + 1 by ring] at this
  · -- a negative crossing: it rises by two or four
    have h1 : ∀ q : ℤ, (⨆ (j : ℤ) (_ : j - N ≤ -2 * q), quantumGrading R D o j) ≤ G (q + -2) :=
      fun q f hf => (hmem _ f).2 fun x hx => by
        have h2 := (mem_iSup_quantumGrading_iff o (P := fun j => j - N ≤ -2 * q)).1 hf _ hx
        rw [hq, hs]
        split_ifs <;> omega
    have h2 : ∀ q : ℤ, G q ≤ ⨆ (j : ℤ) (_ : j - N ≤ -2 * (q - -1)), quantumGrading R D o j :=
      fun q f hf => (mem_iSup_quantumGrading_iff o).2 fun y hy => by
        obtain ⟨x, rfl⟩ := (crossingChangeGen D i).surjective y
        have h2 := (hmem _ f).1 hf x hy
        rw [hq, hs] at h2
        split_ifs at h2 <;> omega
    have := hd.of_shift h1 h2
    rwa [show b + -1 - -2 = b + 1 by ring] at this

end KhovanovB
