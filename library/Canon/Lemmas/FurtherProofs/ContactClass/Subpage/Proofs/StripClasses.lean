/-
Strips of families of structures do not leave the middles of a page.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.StretchedMap
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.FreePage

/-!
# Continuation maps and the middles of a page

A strip of a family of nearly symmetric structures that avoids the basepoint has a domain without
negative multiplicities.  So the continuation maps carry the generators through the middles of the
strips of a page to such generators.

## Main results

* `FurtherProofs.ContactClass.HasPage.mem_middles_of_continuationCount`: the theorem.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.AnalyticBridge (pointed data)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {κ : Type*}
  {Q : Set X.carrier} {G : κ → ℂ → X.carrier}

/-- **Strips do not leave the middles.** -/
theorem HasPage.mem_middles_of_continuationCount (hd : 0 < D.genus + 1 - 1) (h : HasPage D Q G)
    {J J' : D.StructurePath} {T : ℝ}
    {L : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (hL : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric univ J
      J' T L) {x y : D.Generator}
    (hne : continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint L x.1 y.1 0 ≠ 0)
    (hx : x ∈ middles D G) : y ∈ middles D G := by
  obtain ⟨u, φ, -, hm, hu⟩ := nonempty_of_ncard_ne_zero fun h0 => hne (by
    unfold continuationCount
    rw [h0, Nat.cast_zero])
  obtain ⟨N, R, hN, hpath, hNL⟩ := exists_isPathJoining_of_isStripFamily (data D hd) hL
  obtain ⟨f, hf, hf0⟩ := Continuation.exists_nonneg_isDomain (data D hd) (x := x) (y := y) (φ := φ)
    hpath (continuationModuli_congr (K := L) (K' := fun s t => N t s)
      (fun s hs t => (hNL s hs t).symm) φ ▸ hu)
  exact h.mem_middles (f := f) (fun p hp q hq => hf.eq_of_mem_connectedComponentIn
      (fun i => ((pointed D hd).isClosed_circles i).1)
      (fun i => ((pointed D hd).isClosed_circles i).2) hp hq)
    (hf.hasCorners (pointed D hd).isCurveFamily_lower (pointed D hd).isCurveFamily_upper
      (pointed D hd).crosses) hf0
    ((hf _ ((pointed D hd).w_notMem 0) 0).1 ((hm 0).2 rfl)).symm hx

end FurtherProofs.ContactClass

end
