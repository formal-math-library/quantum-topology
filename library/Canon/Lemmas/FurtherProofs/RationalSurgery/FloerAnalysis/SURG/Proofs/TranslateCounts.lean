/-
Products of small regions are counted oddly.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TriangleReference

/-!
# The counts at translate regions

The product of the regions of a small translate is the only triangle of `Sym^d(j)` in the classes
that vanish outside them.  Once the linearised equation of a triangle is Fredholm with the index
of the class, it is counted oddly along families that tend to the complex structure, in any three
families of an admissible diagram.

## Main results

* `FloerAnalysis.Surgery.hasTranslateCounts_of_fredholm`: the odd counts.
-/

open Set Filter Complex HeegaardFloer Manifold3
open scoped Manifold Topology ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis

variable {N : ℕ} {M : MultiDiagram N} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The counts at translate regions**, from the linearised equation of a triangle. -/
theorem hasTranslateCounts_of_fredholm (hp : 2 < p) (hp' : p ≠ ⊤) (Δ : MultiAnalyticData M)
    {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hfred : HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindex : HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _)
        (complexStructurePath _) (complexStructurePath _) 1 p) :
    HasTranslateCounts M Δ i j l := by
  intro hadm x y v D hregions hw h₁ h₂ h₃ J hJ hlim L hL hLlim
  obtain ⟨τ, K, E, Φ, Ψ, χ, hR, hdisj, hother, hx, hy, hv, hdense, hoff, hDK⟩ := hregions
  obtain ⟨u, h, hu, -, -, huniq⟩ := HS.exists_translateTriangle (M.isCurveFamily_curve i)
    (M.isCurveFamily_curve j) (M.isCurveFamily_curve l) τ hR hdisj hother hx hy hv hdense hoff hDK
  choose σa σb σc La Lb Lc e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 using
    fun k => (hR k).directions
  exact Δ.eventually_odd_productTriangle hij hjl hil hp hp' hfred hindex
    (fun k => (hR k).region) hdisj (fun k => (hR k).mem_maximalAtlas)
    (fun k => (hR k).subset_source) h hu hadm hw
    (fun q hq k => ⟨fun hm => hoff q hq (Or.inl (Or.inl (mem_iUnion.2 ⟨k, hm⟩))),
      fun hm => hoff q hq (Or.inl (Or.inr (mem_iUnion.2 ⟨k, hm⟩))),
      fun hm => hoff q hq (Or.inr (mem_iUnion.2 ⟨k, hm⟩))⟩)
    h₁ h₂ h₃ huniq hJ hlim hL hLlim 1 τ τ
    (σa := fun t k => σa k t) (σb := fun t k => σb k t) (σc := fun t k => σc k t)
    (La := fun t k => La k t) (Lb := fun t k => Lb k t) (Lc := fun t k => Lc k t)
    (fun t ht k => e1 k t ht) (fun t ht k => e2 k t ht) (fun t ht k => e3 k t ht) e4 e5 e6
    (fun t ht k => e7 k t ht) (fun t ht k => e8 k t ht) (fun t ht k => e9 k t ht)
    (mx := fun _ => 1) (my := fun _ => 0) (mv := fun _ => 1)
    (fun k => by simpa using e10 k) (fun k => by simpa using e11 k) (fun k => by simpa using e12 k)
    fun _ => rfl

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
