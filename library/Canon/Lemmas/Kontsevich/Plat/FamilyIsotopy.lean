/-
Morse links presented by the two ends of a family of link pictures that is presented by a smooth
family of Morse links are isotopic.
-/
import Canon.Lemmas.Kontsevich.Plat.Reparam
import Canon.Lemmas.Kontsevich.Link.Family
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy

/-!
# Isotopies from families of link pictures

A family of links that is jointly smooth in the time and the parameter of the circles, over an
open set of times that contains `[0, 1]`, is an isotopy from its member at `0` to its member at
`1`.  If the family presents a family of link pictures, then every Morse link presented by the
picture at the time `0` is isotopic to every Morse link presented by the picture at the time
`1`, because a link picture determines its Morse link up to isotopy
(`Kontsevich.LinkInvariance.LinkPicture.Presents.isotopicB`).

## Main statements

* `Knot.Link.isotopicB_of_contDiffOn`: a family of links that is jointly smooth over a set of
  times containing `[0, 1]` gives an isotopy between its members at `0` and at `1`.
* `Kontsevich.LinkInvariance.LinkPictureFamily.PresentsOn.isotopicB`: Morse links presented by
  the two ends of a family of link pictures that is presented by a smooth family of links, Morse
  at both ends, are isotopic.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- A family `G u` of links in a normed space that is jointly smooth in the time `u` and the
parameter of the circles for the times of a set that contains `[0, 1]` gives an isotopy from the
link at `u = 0` to the link at `u = 1`: the family is run through by a smooth monotone function
with values in `[0, 1]`. -/
theorem isotopicB_of_contDiffOn (G : ℝ → Link 𝓘(ℝ, F) F n) {Λ : Set ℝ}
    (h01 : Set.Icc (0 : ℝ) 1 ⊆ Λ)
    (hG : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G p.1 i p.2) (Λ ×ˢ Set.univ)) :
    (G 0).IsotopicB (G 1) := by
  refine ⟨fun u => G (Real.smoothTransition u), fun i => ?_, ?_, ?_⟩
  · refine contMDiff_prod_iff_contDiff.2 ?_
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact (hG i).comp_contDiff h fun p =>
      ⟨h01 ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, Set.mem_univ _⟩
  · show G (Real.smoothTransition 0) = G 0
    rw [Real.smoothTransition.zero]
  · show G (Real.smoothTransition 1) = G 1
    rw [Real.smoothTransition.one]

end Link

end Knot

namespace Kontsevich

namespace LinkInvariance

variable {k : ℕ}

/-- **Isotopy along a family of link pictures.**  Let the family `F` of link pictures be
presented, over a set `Λ` of times that contains `[0, 1]`, by a family `G` of links that is
jointly smooth over `Λ` and consists of Morse links at the times `0` and `1`.  Then every Morse
link presented by the picture at the time `0` is isotopic to every Morse link presented by the
picture at the time `1`. -/
theorem LinkPictureFamily.PresentsOn.isotopicB {F : LinkPictureFamily k} {G : ℝ → Link3 k}
    {Λ : Set ℝ} (hP : F.PresentsOn G Λ) (h01 : Set.Icc (0 : ℝ) 1 ⊆ Λ)
    (hG : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G p.1 i p.2) (Λ ×ˢ Set.univ))
    (hG0 : (G 0).IsMorse) (hG1 : (G 1).IsMorse) {L L' : Link3 k}
    (hL : (F.pic 0).Presents L) (hL' : (F.pic 1).Presents L') (hM : L.IsMorse)
    (hM' : L'.IsMorse) : L.IsotopicB L' :=
  ((hL.isotopicB (hP 0 (h01 ⟨le_refl 0, zero_le_one⟩)) hM hG0).trans
    (Knot.Link.isotopicB_of_contDiffOn G h01 hG)).trans
    ((hP 1 (h01 ⟨zero_le_one, le_refl 1⟩)).isotopicB hL' hG1 hM')

end LinkInvariance

end Kontsevich

end
