/-
Detection of split links by the Khovanov module, from layered presentations of links.
-/
import Canon.Lemmas.FloerLinks.Detection.Assembly
import Canon.Lemmas.FloerLinks.Detection.Layers.LinkPresentation
import Canon.Lemmas.FloerLinks.Detection.Reduction.Unlink
import Canon.Lemmas.FloerLinks.Detection.VanishesOfFree

/-!
# Detection of split links from layered presentations

A free module gives vanishing twisted homology over `ℚ(s)` and layered presentations of links that
are not split forbid it.  So, granted layered presentations of such links, the Khovanov module over
two elements detects split links.

## Main results

* `FloerLinks.Detection.freeImpliesSplit_of_layered`: free modules force links to split.
* `FloerLinks.Detection.isSplitLink_iff_of_layered`: detection of split links.
-/

open scoped Manifold
open Metric Diagram KhovanovB

namespace FloerLinks.Detection

variable (hlayer : ∀ {l : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l),
  2 ≤ l → ¬ IsSplit L → Nonempty (LayeredPresentation L))

include hlayer

/-- **Free modules force links to split**, from layered presentations. -/
theorem freeImpliesSplit_of_layered : Reduction.FreeImpliesSplit :=
  fun L D o e p hD hp i j hij h =>
    exists_isSplitLink_of_free (vanishesOfFree L)
      (twistedNonvanishing_of_layeredPresentation fun hl hs => hlayer L hl hs)
      (twistedNonvanishing_of_layeredPresentation fun hl hs =>
        hlayer L.sphereMirror hl hs)
      D o e p hD hp i j hij h

/-- **The module detects split links**, from layered presentations. -/
theorem isSplitLink_iff_of_layered {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n) (p : Fin n → D.Edge),
      D.IsNumberedDiagramOfSphere o L e ∧ IsBasepointFamily D e p) ∧
    (∀ (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
      (e : D.Component ≃ Fin n) (e' : D'.Component ≃ Fin n)
      (p : Fin n → D.Edge) (p' : Fin n → D'.Edge),
      D.IsNumberedDiagramOfSphere o L e → D'.IsNumberedDiagramOfSphere o' L e' →
      IsBasepointFamily D e p → IsBasepointFamily D' e' p' →
      letI := basepointModule (ZMod 2) D p
      letI := basepointModule (ZMod 2) D' p'
      Nonempty (TotalHomology (ZMod 2) D ≃ₗ[BasepointAlgebra (ZMod 2) (Fin n)]
        TotalHomology (ZMod 2) D')) ∧
    ∀ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n) (p : Fin n → D.Edge),
      D.IsNumberedDiagramOfSphere o L e → IsBasepointFamily D e p →
      ((∃ L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
          L.IsotopicB L₀.toSphere ∧ L₀.IsSplitLink) ↔
        ∃ i j : Fin n, i ≠ j ∧
          letI := basepointModule (ZMod 2) D ![p i, p j]
          Module.Free (BasepointAlgebra (ZMod 2) (Fin 2)) (TotalHomology (ZMod 2) D)) :=
  isSplitLink_iff_of_split_of_free L fun D o e p hD hp i j hij h =>
    freeImpliesSplit_of_layered hlayer L D o e p hD hp i j hij h

end FloerLinks.Detection
