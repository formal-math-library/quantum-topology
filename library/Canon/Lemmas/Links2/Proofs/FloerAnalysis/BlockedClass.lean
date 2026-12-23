/-
The classes of discs that meet neither the basepoints nor the further points of a marked diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.BlockedClass
import Canon.Published2.IndexOneDisks

/-!
# Blocked classes

`FarFloer.Signs.IsBlockedClass D z x y φ` says that one is the only possible Maslov index of the
class `φ` of Whitney disks, and that its multiplicities are zero at the basepoints of the pointed
diagram `D` and at the points of the set `z`.  This is the official condition
`Published2.IndexOneDisks.IsIndexOneOver` for all these points, with all multiplicities equal to
zero.
-/

open Set FloerAnalysis FloerAnalysis.BP HeegaardFloer

namespace Published2.Links.FloerAnalysis

/-- A class is blocked exactly when it has Maslov index one and multiplicity zero at every point of
a list `v` of the basepoints and the further points. -/
theorem isBlockedClass_iff {D : PointedDiagram} {z : Finset D.Surface} {l : ℕ}
    {v : Fin l → D.Surface} (hv : range v = range D.w ∪ z) {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) :
    FarFloer.Signs.IsBlockedClass D z x y φ ↔
      IndexOneDisks.IsIndexOneOver (range ∘ D.lower) (range ∘ D.upper) v 0 φ := by
  obtain ⟨-, μ, -, hμ⟩ := exists_hasClass φ
  refine and_congr ⟨fun h ν => ⟨h ν, fun e => ?_⟩, fun h ν => (h ν).1⟩ ?_
  · rw [e, ← h μ hμ]
    exact hμ
  · trans ∀ p ∈ range D.w ∪ z, ∀ n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n ↔ n = 0
    · simp only [mem_union, or_imp, forall_and, forall_mem_range, Finset.mem_coe]
    · rw [← hv, forall_mem_range]
      rfl

end Published2.Links.FloerAnalysis
