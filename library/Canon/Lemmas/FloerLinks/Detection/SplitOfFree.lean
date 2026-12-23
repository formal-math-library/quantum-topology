/-
Free Khovanov modules force splitting, from the vanishing and non-vanishing of twisted homology.
-/
import Canon.Diagram.NumberedDiagram
import Canon.Grid.Link
import Canon.Khovanov.BasepointAction
import Canon.Lemmas.FloerLinks.Detection.Assembly
import Canon.Lemmas.FloerLinks.Detection.Twist.Basic
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror

/-!
# From free modules to split links

Two statements meet in twisted tilde grid homology over a field of characteristic zero: a link
that is not split has no vanishing twist (`FloerLinks.Detection.TwistedNonvanishing`), and a
free module over the algebra of two marked points gives one to the link or to its mirror image
(`FloerLinks.Detection.VanishesOfFree`).  Together they make the link split.

## Main declarations

* `FloerLinks.Detection.TwistedNonvanishing`, `FloerLinks.Detection.VanishesOfFree`.
* `FloerLinks.Detection.isSplit_sphereMirror`: mirror images of split links are split.
* `FloerLinks.Detection.exists_isSplitLink_of_free`: the link is split.
-/

open scoped Manifold
open Metric Diagram KhovanovB

namespace FloerLinks.Detection

variable {l : ℕ}

/-- The link of the sphere is isotopic to a split link of space. -/
def IsSplit (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) : Prop :=
  ∃ L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l,
    L.IsotopicB L₀.toSphere ∧ L₀.IsSplitLink

/-- For a link with at least two components that is not split no grid diagram has vanishing
twisted tilde homology, over the field `k` and for any pairings. -/
def TwistedNonvanishing (k : Type) [Field k]
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) : Prop :=
  2 ≤ l → ¬ IsSplit L → ∀ (n : ℕ) (G : Grid.Diagram n), G.Presents L →
    ∀ (e : G.Component ≃ Fin l) (τ : Fin l → k), ¬ TwistedTildeVanishes G e τ

/-- A module free over the algebra of two marked points on different components gives a grid
diagram of the link or of its mirror image with vanishing twisted tilde homology over `k`. -/
def VanishesOfFree (k : Type) [Field k]
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) : Prop :=
  ∀ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin l) (p : Fin l → D.Edge),
    D.IsNumberedDiagramOfSphere o L e → IsBasepointFamily D e p → ∀ i j : Fin l, i ≠ j →
    (letI := basepointModule (ZMod 2) D ![p i, p j]
     Module.Free (BasepointAlgebra (ZMod 2) (Fin 2)) (TotalHomology (ZMod 2) D)) →
    ∃ (n : ℕ) (G : Grid.Diagram n), (G.Presents L ∨ G.Presents L.sphereMirror) ∧
      ∃ (f : G.Component ≃ Fin l) (τ : Fin l → k), TwistedTildeVanishes G f τ

/-- The mirror image of a split link is split. -/
theorem isSplit_sphereMirror {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : IsSplit L) : IsSplit L.sphereMirror := by
  obtain ⟨L₀, hiso, L₁, p, r, S, hL₁, hS, hS', hin, hout⟩ := h
  refine ⟨L₀.mirror, LinkPoly.MortonCromwell.toSphere_mirror L₀ ▸
    LinkPoly.MortonCromwell.isotopic_sphereMirror hiso, L₁.mirror, Knot.mirrorMap p, r, S,
    hL₁.mirror, hS, hS', fun i hi t => ?_, fun i hi t => ?_⟩
  all_goals
    have hd : dist (L₁.mirror i t) (Knot.mirrorMap p) = dist (L₁ i t) p := by
      rw [show L₁.mirror i t = Knot.mirrorMap (L₁ i t) from rfl]
      simp only [EuclideanSpace.dist_eq, Knot.mirrorMap_apply, Fin.sum_univ_three]
      norm_num [Real.dist_eq]
      rw [show (2 : Fin 3) = Fin.last 2 from rfl]
      simp [Fin.last]
      ring_nf
  · exact hd ▸ hin i hi t
  · exact hd ▸ hout i hi t

/-- **A free module forces the link to split**, from the two statements on twisted homology. -/
theorem exists_isSplitLink_of_free {k : Type} [Field k]
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (hA : VanishesOfFree k L) (hT : TwistedNonvanishing k L)
    (hT' : TwistedNonvanishing k L.sphereMirror)
    (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin l) (p : Fin l → D.Edge)
    (hD : D.IsNumberedDiagramOfSphere o L e) (hp : IsBasepointFamily D e p) (i j : Fin l)
    (hij : i ≠ j)
    (hfree : letI := basepointModule (ZMod 2) D ![p i, p j]
      Module.Free (BasepointAlgebra (ZMod 2) (Fin 2)) (TotalHomology (ZMod 2) D)) :
    IsSplit L := by
  have hl : 2 ≤ l := by
    by_contra h
    exact hij (Fin.ext (by omega))
  by_contra hs
  obtain ⟨n, G, hG, f, τ, hv⟩ := hA D o e p hD hp i j hij hfree
  rcases hG with hG | hG
  · exact hT hl hs n G hG f τ hv
  · refine hT' hl (fun h => hs ?_) n G hG f τ hv
    simpa only [LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq] using isSplit_sphereMirror h

end FloerLinks.Detection
