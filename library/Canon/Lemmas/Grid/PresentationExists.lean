/-
Grid presentations of smooth links.
-/
import Canon.Grid.Link
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.OfConfLoop
import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.GridLoop
import Canon.Lemmas.Braid.GridPositionLoop
import Canon.Lemmas.Braid.PositiveNegativeWord
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Grid presentations of smooth links

* `Grid.Diagram.exists_presents_of_smooth`: every smooth link of the sphere has a grid
  presentation.
-/

open scoped Manifold ContDiff

namespace Grid

namespace Diagram

open Braid Braid.ClosedBraid in
/-- Every smooth oriented link in the 3-sphere with at least one component has a grid
presentation: the smooth case of `Grid.Diagram.exists_diagram_presents`, to which the statement
for tame links reduces.

The proof goes through closed braids. The link is isotopic to the image in the sphere of a link
of `ℝ³` (`Knot.Link.exists_isotopic_toSphere`), which by Alexander's theorem
(`Knot.Link.exists_isotopic_braided`, `Braid.IsBraided.exists_isClosure`) is isotopic to the
closed braid of a word. The braid of this
word is also the braid of a word that consists of generators followed by inverses of generators
(`Braid.exists_positive_negative_word`, by the Garside element), and the closed braids of two
words of one braid are isotopic (`Braid.IsClosedBraid.exists_isotopic_of_mk_eq`). For a word of
this shape an explicit loop of configurations is in grid position and reads the word
(`Braid.exists_isGridLoop_readsOn`): every strand runs around the axis on a rectangle, vertical
sides above the plane and horizontal sides below it, and changes its rectangle by horizontal
jogs, inwards for the generators and outwards for their inverses. A loop that reads the word is
homotopic to the loop of the closed braid of the word (`Braid.ReadsOn.confHomotopic`), so the link
that winds around the axis along it is isotopic to the closed braid
(`Braid.ClosedBraid.isotopic_of_confHomotopic`), and it is isotopic to a link in grid position
for a grid diagram (`Braid.IsGridLoop.exists_isGridLink_isotopic`); isotopies in `ℝ³` are
isotopies in the sphere (`Knot.Link.isotopic_toSphere_iff`). -/
theorem exists_presents_of_smooth {l : ℕ} (hl : 1 ≤ l)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) :
    ∃ (n : ℕ) (G : Diagram n), 1 ≤ n ∧ G.Presents K := by
  -- the link comes from a link of `ℝ³`, which is a closure of a braid
  obtain ⟨k, hKk⟩ := K.exists_isotopic_toSphere
  obtain ⟨k₁, hk, hbr⟩ := k.exists_isotopic_braided
  obtain ⟨n, β, hβ⟩ := IsBraided.exists_isClosure (K := k₁) hbr
  obtain ⟨w₀, L₀, hw₀, hL₀, hiso₀⟩ := hβ.of_isotopic hk.symm
  -- the braid has a word made of generators followed by inverses of generators
  obtain ⟨ps, ms, hw⟩ := exists_positive_negative_word β
  obtain ⟨L₁, ⟨f, hf, hL₁⟩, hiso₁⟩ :=
    IsClosedBraid.exists_isotopic_of_mk_eq (hw₀.trans hw.symm) hL₀
  -- a loop of configurations in grid position reads this word
  obtain ⟨r, z, M, lo, hi, row, col, hc, hread, hg⟩ := exists_isGridLoop_readsOn n ps ms
  -- so it is homotopic to the loop of the closed braid of the word
  obtain ⟨Φ, hΦ, hΦs, hhom⟩ :=
    ReadsOn.confHomotopic hc (isConfLoop_strandPos _) hread (readsOn_strandPos _)
  have hhom' := hhom.trans (ConfHomotopic.comp_reparam (isConfLoop_strandPos _) hΦ hΦs).symm
  -- the link that winds around the axis along the loop in grid position
  have hR := strandLink_apply _ (fun k θ => (r k θ, z k θ)) f hf
    (fun k => (hc.contDiff_r k).prodMk (hc.contDiff_z k))
    (fun k θ => Prod.ext (hc.shift_r k θ) (hc.shift_z k θ))
    (fun θ a b hab => hc.inj θ a b (congrArg Prod.fst hab) (congrArg Prod.snd hab))
    (fun k θ => hc.pos k θ)
  have hRL₁ := isotopic_of_confHomotopic hhom' f hf _ L₁ hR hL₁
  -- it is isotopic to the link of a grid diagram
  obtain ⟨m, G, start, L', hm, hGL, hiso⟩ := hg.exists_isGridLink_isotopic hc f hf _ hR
  exact ⟨m, G, hm hl, start, L', hGL,
    (Knot.Link.isotopic_toSphere_iff.2
      (hiso.trans (hRL₁.trans (hiso₁.symm.trans hiso₀)))).trans hKk.symm⟩

end Diagram

end Grid
