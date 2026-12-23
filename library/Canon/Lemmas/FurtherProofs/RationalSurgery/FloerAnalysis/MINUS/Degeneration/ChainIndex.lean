/-
The index of a class whose domain is that of a chain raised by a constant.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.GLUA.ChainClasses
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.IndexShift
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star

/-!
# The index of a chain with a deficit

When the multiplicities of a class are, at every point off the curves, those of a chain of classes
raised by one integer `K`, its index is the sum of the indices of the chain plus `2 K` for each
basepoint.  So bubbles, which take a positive multiple of the surface, take an index of at least
two, and exactly two only from a class whose members have index zero in all.

## Main results

* `FloerAnalysis.PointedDiagram.index_eq_sum_add_of_chain`: the index of such a class.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.PointedDiagram

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable (D : PointedDiagram) {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {μ : ℤ}

/-- **The index of a chain with a deficit.** -/
theorem index_eq_sum_add_of_chain
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) {l : ℕ}
    {p : Fin (l + 1) → D.Generator} (hp0 : p 0 = x) (hp1 : p (Fin.last l) = y)
    {ψ : ∀ i : Fin l, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (p i.castSucc).1 (p i.succ).1} {ν : Fin l → ℤ}
    (hν : ∀ i, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (ψ i) (ν i)) {K : ℤ}
    (hdom : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∃ r : Fin l → ℤ,
      (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (ψ i) (r i)) ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ (∑ i, r i + K)) :
    μ = ∑ i, ν i + 2 * K * D.k := by
  subst hp0 hp1
  obtain ⟨f', hf'⟩ := exists_isDomain φ
  rcases l with _ | m
  · -- a class with constant domain, compared with its double
    have hf : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f' q = K := fun q hq => by
      obtain ⟨r, -, hq'⟩ := hdom q hq
      simpa using ((hf' q hq _).1 hq').symm
    have h := D.isMaslovIndex_eq_add hμ
      ((isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (p 0).2
        (p 0).2 (p 0).2 hμ hμ _).2 rfl)
      hf' (isDomain_juxtapose (p 0).2 (p 0).2 (p 0).2 hf' hf') (n := K)
      fun q hq => by rw [Pi.add_apply, hf q hq]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    linarith
  · obtain ⟨f, hf⟩ := exists_isDomain
      (GLUA.juxtaposeChain (fun j => ((p j).1 : SymmetricProductSpace D.Surface D.d)) ψ)
    refine D.isMaslovIndex_eq_add (GLUA.isMaslovIndex_juxtaposeChain D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses (fun j => (p j).2) hν) hμ hf hf' fun q hq => ?_
    obtain ⟨r, hr, hq'⟩ := hdom q hq
    rw [← (hf' q hq _).1 hq', ← (hf q hq _).1
      (GLUA.isClassMultiplicity_juxtaposeChain hq (fun j => (p j).2) hr)]

end FurtherProofs.RationalSurgery.FloerAnalysis.PointedDiagram
