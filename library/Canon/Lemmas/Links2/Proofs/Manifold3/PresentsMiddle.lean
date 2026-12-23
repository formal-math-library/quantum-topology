import Canon.Bridge.Proofs.Surface.CutSystem.Vertices
import Canon.Lemmas.Links2.Proofs.Manifold3.SplittingDiagram
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.VertexMap
import Canon.Surface.Basic.Witnesses.Genus

/-!
# Middle surfaces presented by words of twists

A standard setting of the proofs is a surface with two systems of curves.  A word of twists presents
the middle surface of a flow on a three-manifold when a diffeomorphism of the two surfaces makes the
lower curves, moved by the word, bound below and the upper curves bound above.  Officially this is a
Heegaard diagram of the splitting along the middle surface.

## Main result

* `Published2.Links.Heegaard.presentsMiddle_iff`
-/

open Filter
open scoped ContDiff Manifold

namespace Published2.Links.Heegaard

/-- For every standard setting, every word and every middle surface of a flow, the word presents the
middle surface exactly when, for some diffeomorphism of the two surfaces, the surface of the setting
with the moved lower curves and the upper curves is officially a Heegaard diagram of the splitting
along the middle surface. -/
theorem presentsMiddle_iff {g : ℕ} (T : Canon.StandardSetting g)
    (w : List (Canon.SignedBand T.Surface)) {M : Canon.ClosedOrientedManifold 3}
    {H : Canon.HeegaardFlow M} (m : H.MiddleSurface) :
    T.PresentsMiddle w m ↔ ∃ f : T.Surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier,
      Published2.Heegaard.IsSplittingDiagram (.ofOther T.orientation) (.ofOther M.orientation)
        (m.collar ∘ f.prodCongr (.refl 𝓘(ℝ) ℝ ∞)) m.lowSide
        (fun i => Canon.TwistWord.toDiffeomorph w '' (T.lowVertex.curve i).range)
        fun i => (T.highVertex.curve i).range := by
  refine exists_congr fun f => ?_
  rw [isSplittingDiagram_iff]
  constructor
  · rintro ⟨hf, hl, hh⟩
    have := m.connectedSpace
    obtain ⟨B⟩ := m.nonempty_saddleBands
    have hg : (H.zeros 1).card = g :=
      ((B.cutVertex (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm).isOfType_of_cutVertex
        m.surface.orientation).genus_eq
          ((T.lowVertex.map f).isOfType_of_cutVertex m.surface.orientation)
    exact ⟨⟨m.isSideCollar_comp f, m.isOrientationPreserving_comp hf, hl,
      m.closure_lowSide.2.symm ▸ hh⟩, hg ▸ isHeegaardSplitting_lowSide m,
      T.lowVertex.isCutSystem.2, T.highVertex.isCutSystem.2⟩
  · rintro ⟨⟨-, ho, hl, hh⟩, -⟩
    refine ⟨fun p => ?_, hl, m.closure_lowSide.2 ▸ hh⟩
    have h := Canon.PreservesOrientationAt.of_comp_left (g := m.collar)
      (o' := m.surface.orientation.prod Canon.ManifoldOrientation.real) (m.preservesOrientation _)
      (ho (p, 0)) (m.isLocalDiffeomorph.mdifferentiable (by simp) _)
      ((f.prodCongr (.refl 𝓘(ℝ) ℝ ∞)).mdifferentiable (by simp) _)
    exact (Canon.preservesOrientationAt_prod_line_iff _ _
      ((f.prodCongr (.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph _) (.of_forall fun _ => rfl)
      (eventually_mem_nhdsWithin.mono fun _ ht => le_of_lt ht)).1 h

end Published2.Links.Heegaard
