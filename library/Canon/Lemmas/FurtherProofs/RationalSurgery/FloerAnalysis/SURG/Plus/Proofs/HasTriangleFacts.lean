/-
The weighted inputs of the triangle of `+` hold.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.RectangleFacts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.TriangleFacts

/-!
# The weighted inputs of the triangle of `+`

The linearised triangle equations are Fredholm with the index of the class at every path of the
data, with one basepoint they give bounded charts, and every truncation has rectangles with the
ends at it.  So the weighted inputs of the triangle of `+` hold.

## Main results

* `FloerAnalysis.Surgery.Plus.hasPlusTriangleFacts`: the inputs, for every admissible quadruple.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.Plus

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)

include hp hp' in
/-- The linearised triangle equations at good paths are Fredholm with the index of the class. -/
theorem fredholm_of_isGoodPath (M : MultiDiagram 4) (Δ : MultiAnalyticData M)
    (J : Fin 4 → Fin 4 → M.PathOn) (hJ : ∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j))
    (i j l : Fin 4) (hij : i < j) (hjl : j < l) (T : ℝ) (_ : 1 ≤ T) :
    HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) Δ.marked
        Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p ∧
      HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p :=
  ⟨Δ.hasTriangleFredholm hij.ne hjl.ne (hij.trans hjl).ne (hJ i j hij).path (hJ j l hjl).path
      (hJ i l (hij.trans hjl)).path hp hp' T,
    Δ.hasTriangleFredholmIndex hij.ne hjl.ne (hij.trans hjl).ne (hJ i j hij).path
      (hJ j l hjl).path (hJ i l (hij.trans hjl)).path hp hp' T⟩

/-- **The weighted inputs hold.** -/
theorem hasPlusTriangleFacts : HasPlusTriangleFacts :=
  haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  hasPlusTriangleFacts_of_rectangles hp hp' (fredholm_of_isGoodPath hp hp')
    (fun M Δ hk _ J hJ G _ _ _ _ e he i j l hij hjl _ hL =>
      have : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
      Δ.hasBoundedCharts_of_isRegularFamily (Fin.cast hk.symm 0) hij.ne hjl.ne
        (hij.trans hjl).ne hp hp' (hJ i j hij).toIsRegularPath (hJ j l hjl).toIsRegularPath
        (hJ i l (hij.trans hjl)).toIsRegularPath
        (fun T hT => (fredholm_of_isGoodPath hp hp' M Δ J hJ i j l hij hjl T hT).2) hL G he
        le_rfl)
    (fun M Δ hk hadm J hJ L hL m hlev N =>
      exists_rectangleEnds hp hp' M Δ hk hadm J hJ L hL m hlev N)

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.Plus
