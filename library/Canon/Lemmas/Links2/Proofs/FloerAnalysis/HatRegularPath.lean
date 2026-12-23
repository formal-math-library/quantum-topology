/-
Paths that are regular for the hat complex: the proofs and the official notion.
-/
import Canon.Lemmas.FloerAnalysis.CONT.HatRegular
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.RegularDisc
import Canon.Published2.HatRegular

/-!
# Regular paths for the hat complex of a diagram

In the proofs a path of almost complex structures is regular for the hat complex of a pointed
Heegaard diagram when the linearised equation is onto `L^p` at every non-constant disc that avoids
the basepoints.  Officially these discs are regular in the sense of exponentially decaying sections.

## Main statement

* `Published2.Links.FloerAnalysis.isHatRegular_iff`: the two agree for the paths of the analytic
  data of a pointed diagram.
-/

open scoped Manifold ENNReal

open Set HeegaardFloer FloerAnalysis

namespace Published2.Links.FloerAnalysis

/-- A path `J` of the analytic data of a pointed Heegaard diagram is regular for the hat complex, in
the sense of the proofs, exactly when it is officially so for the curves and the basepoints of the
diagram. -/
theorem isHatRegular_iff {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) :
    D.IsHatRegular p J ↔ IsHatRegular (range ∘ D.lower) (range ∘ D.upper) D.w J := by
  constructor
  · intro h x hx y hy φ hφ u hu hne
    have hd := ((TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩) (x := ⟨x, hx⟩)
      (y := ⟨y, hy⟩)).1 hu).1
    refine (RegularDisc.isRegularDisc_iff_isRegular A hp hp' ⟨J, hJ⟩ hd).1
      (h ⟨x, hx⟩ ⟨y, hy⟩ φ hφ u hu ?_)
    obtain ⟨z, z', hz⟩ := hne
    by_contra! hc
    exact hz ((hc z).trans (hc z').symm)
  · intro h x y φ hφ u hu hne
    have hd := ((TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu).1
    obtain ⟨z, hz⟩ := hne
    exact (RegularDisc.isRegularDisc_iff_isRegular A hp hp' ⟨J, hJ⟩ hd).2 (h x.1 x.2 y.1 y.2 φ hφ u
      hu ⟨z, ⟨-Complex.I, by simp⟩, fun h => hz (h.trans (hd.1.1 _ rfl))⟩)

end Published2.Links.FloerAnalysis
