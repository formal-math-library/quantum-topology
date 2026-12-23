/-
Classes of Whitney discs that avoid the basepoints and further points.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange

/-!
# Free classes of Whitney discs

In the proofs a class of Whitney discs of a pointed Heegaard diagram is free for a finite set `z` of
further points when its only multiplicity at the basepoints and at the points of `z` is zero. This
is the official condition `FloerAnalysis.IsWFree`, for the basepoints followed by the points of `z`.

## Main statement

* `Published2.Links.FloerAnalysis.isFreeClass_iff_isWFree`
-/

open Set HeegaardFloer FloerAnalysis FarFloer.Signs

namespace Published2.Links.FloerAnalysis

/-- **The free classes of the proofs are the official ones**: for every pointed Heegaard diagram
`D`, every finite set `z` of points of its surface and every list `p` of the points of `z`, a class
of Whitney discs is free for `z` exactly when it is `w`-free for the list `w` of the basepoints of
`D` and the points `p`. -/
theorem isFreeClass_iff_isWFree {D : PointedDiagram} {z : Finset D.Surface} {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} {k : ℕ} {p : Fin k → D.Surface}
    (hp : range p = z) :
    IsFreeClass D z φ ↔
      IsWFree (range ∘ D.lower) (range ∘ D.upper) (Fin.append D.w p) φ := by
  unfold IsFreeClass IsWFree
  rw [Fin.forall_fin_add]
  refine and_congr (forall_congr' fun i => by rw [Fin.append_left]) ?_
  simp only [Fin.append_right, ← Finset.mem_coe, ← hp, forall_mem_range]

end Published2.Links.FloerAnalysis
