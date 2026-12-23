import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Links2.Proofs.Bordism.Category
import Canon.Lemmas.Links2.Proofs.TwoDim.Circle
import Canon.Lemmas.Links2.Proofs.TwoDim.Elementary
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ElementaryModels
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ModelClassification

/-!
# The discs and the pairs of pants

The proofs take the pair of pants to be the band `e⁻¹ ≤ ‖z² - 1‖ ≤ e` of the plane, the official one
is a disc with two round holes. The two are equivalent as bordisms, in both directions, and so are
the two copies of the disc.

## Main results

* `Published2.Links.TwoDim.official_pantsMul_equiv`, `official_pantsComul_equiv`: the pair of pants
  from two circles to one and from one circle to two.
* `Published2.Links.TwoDim.official_discTo_equiv`, `official_discFrom_equiv`: the disc from the
  circle and into the circle.
-/

open Set Filter Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open BordismB.ClosedOrientedManifold (ofOther)

noncomputable section

namespace Published2.Links.TwoDim

open Bordism

/-- The identity from the official circle to the circle of the proofs. -/
def circleRefl :
    BordismB.circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (ofOther Canon.TQFT.circle).carrier :=
  Diffeomorph.refl (𝓡 1) Circle ∞

/-- It preserves the orientations. -/
theorem preserves_circleRefl :
    BordismB.circle.orientation.Preserves (ofOther Canon.TQFT.circle).orientation circleRefl := by
  have h : (ofOther Canon.TQFT.circle).orientation = BordismB.circle.orientation :=
    ofOther_circleOrientation
  rw [h]
  exact Manifold.Orientation.preserves_diffeomorph_refl _

/-- The identity from the official pair of circles to the pair of circles of the proofs. -/
def circlesRefl :
    (BordismB.circle.sum BordismB.circle).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (ofOther (Canon.TQFT.circle.disjointUnion Canon.TQFT.circle)).carrier :=
  Diffeomorph.refl (𝓡 1) (Circle ⊕ Circle) ∞

/-- It preserves the orientations. -/
theorem preserves_circlesRefl :
    (BordismB.circle.sum BordismB.circle).orientation.Preserves
      (ofOther (Canon.TQFT.circle.disjointUnion Canon.TQFT.circle)).orientation circlesRefl := by
  have h : (ofOther (Canon.TQFT.circle.disjointUnion Canon.TQFT.circle)).orientation =
      (BordismB.circle.sum BordismB.circle).orientation := by
    refine Eq.trans (Manifold.Orientation.otherEquiv.injective
      (BordismB.ClosedOrientedManifold.toOther_sum_orientation (ofOther Canon.TQFT.circle)
        (ofOther Canon.TQFT.circle)).symm) ?_
    exact congrArg (fun o : Manifold.Orientation (𝓡 1) Circle => o.sum o) ofOther_circleOrientation
  rw [h]
  exact Manifold.Orientation.preserves_diffeomorph_refl _

/-- The identity from the official empty manifold to that of the proofs. -/
def emptyRefl : (BordismB.ClosedOrientedManifold.empty 1).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
    (ofOther (Canon.ClosedOrientedManifold.empty 1)).carrier :=
  Diffeomorph.refl (𝓡 1) _ ∞

/-- It preserves the orientations. -/
theorem preserves_emptyRefl : (BordismB.ClosedOrientedManifold.empty 1).orientation.Preserves
    (ofOther (Canon.ClosedOrientedManifold.empty 1)).orientation emptyRefl :=
  Manifold.Orientation.preserves_diffeomorph_refl _

section Relabel

variable {X Y : Canon.ClosedOrientedManifold 1} {M N : BordismB.ClosedOrientedManifold 1}
  (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (ofOther X).carrier)
  (hf : M.orientation.Preserves (ofOther X).orientation f)
  (g : N.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (ofOther Y).carrier)
  (hg : N.orientation.Preserves (ofOther Y).orientation g)

/-- An official bordism with its two ends renamed as closed manifolds of the proofs. -/
def renameEnds (W : BordismB M N) : BordismB (ofOther X) (ofOther Y) :=
  (W.relabelIn f.symm hf.diffeomorph_symm).relabelOut g hg

variable {f g} {W : BordismB M N} {F : W.carrier → ℝ}

/-- A connected official bordism with an adapted Morse function with at most one critical point is a
connected elementary bordism of the proofs. -/
theorem isElementaryConnected_renameEnds (h : BordismB.IsMorseOn W F 0 1)
    (hc : (BordismB.criticalSet W F).Subsingleton) (hW : ConnectedSpace W.carrier) :
    Canon.TQFT.IsElementaryConnected (X := ⟨X⟩) (Y := ⟨Y⟩)
      (Canon.Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) (ofOfficial (renameEnds f hf g hg W))) := by
  have : ConnectedSpace (renameEnds f hf g hg W).carrier := hW
  have hV : BordismB.IsMorseOn (renameEnds f hf g hg W) F 0 1 :=
    have h' := h.relabelIn f.symm hf.diffeomorph_symm
    ⟨h'.contMDiff, h'.lt, h'.inCollar, h'.outCollar.imp fun ε hε => ⟨hε.1, fun q hq =>
      hε.2 (q.1, g.symm q.2) hq⟩, h'.mem_Ioo, h'.nondegenerate⟩
  refine ⟨ofOfficial (renameEnds f hf g hg W), ?_, isElementary_ofOfficial hV hc, rfl⟩
  let φ := Unoriented.BordismB.OverCollarModel.diffeomorph (m := 1) (renameEnds f hf g hg W).carrier
  exact φ.surjective.connectedSpace φ.continuous

/-- If the class of a bordism of the proofs is that of an official bordism with renamed ends, then
the two bordisms are equivalent. -/
theorem official_equiv_renameEnds {V : Canon.Bordism X Y}
    (h : Canon.Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) (ofOfficial (renameEnds f hf g hg W)) =
      Canon.Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) V) :
    (official V).Equiv (renameEnds f hf g hg W) := by
  rw [← official_ofOfficial (renameEnds f hf g hg W)]
  exact official_equiv_iff.2 (Canon.Bord.homMk_eq_iff.1 h.symm)

end Relabel

/-- **The pair of pants** from two circles to one: that of the proofs is equivalent to the official
one. -/
theorem official_pantsMul_equiv : (official Canon.TQFT.pantsMul).Equiv
    (renameEnds circlesRefl preserves_circlesRefl circleRefl preserves_circleRefl
      BordismB.pants) := by
  obtain ⟨F, p, σ, hF, hc, -⟩ := BordismB.exists_isMorseOn_pants (a := 0) (c := 1 / 2) (t := 1)
    (by norm_num) (by norm_num)
  exact official_equiv_renameEnds _ _ ((isElementaryConnected_renameEnds _ _ hF
    (hc ▸ subsingleton_singleton) BordismB.connectedSpace_pants).eq_pantsMulHom
      Canon.TQFT.isModelHom_of_oneCriticalPoint)

/-- **The pair of pants** from one circle to two: that of the proofs is equivalent to the official
one. -/
theorem official_pantsComul_equiv : (official Canon.TQFT.pantsComul).Equiv
    (renameEnds circleRefl preserves_circleRefl circlesRefl preserves_circlesRefl
      BordismB.copants) := by
  obtain ⟨F, p, hF, hc, -⟩ := BordismB.exists_isMorseOn_copants (a := 0) (c := 1 / 2) (t := 1)
    (by norm_num) (by norm_num)
  exact official_equiv_renameEnds _ _ ((isElementaryConnected_renameEnds _ _ hF
    (hc ▸ subsingleton_singleton) BordismB.connectedSpace_copants).eq_pantsComulHom
      Canon.TQFT.isModelHom_of_oneCriticalPoint)

/-- **The disc** from the circle to the empty manifold: that of the proofs is equivalent to the
official one. -/
theorem official_discTo_equiv : (official Canon.TQFT.discTo).Equiv
    (renameEnds circleRefl preserves_circleRefl emptyRefl preserves_emptyRefl BordismB.cap) := by
  obtain ⟨F, p, hF, hc, -⟩ := BordismB.exists_isMorseOn_cap (a := 0) (c := 1 / 2) (t := 1)
    (by norm_num) (by norm_num)
  exact official_equiv_renameEnds _ _ ((isElementaryConnected_renameEnds _ _ hF
    (hc ▸ subsingleton_singleton) BordismB.connectedSpace_cap).eq_discToHom
      Canon.TQFT.isModelHom_of_oneCriticalPoint)

/-- **The disc** from the empty manifold to the circle: that of the proofs is equivalent to the
official one. -/
theorem official_discFrom_equiv : (official Canon.TQFT.discFrom).Equiv
    (renameEnds emptyRefl preserves_emptyRefl circleRefl preserves_circleRefl BordismB.disc) := by
  obtain ⟨F, p, hF, hc, -⟩ := BordismB.exists_isMorseOn_disc (a := 0) (c := 1 / 2) (t := 1)
    (by norm_num) (by norm_num)
  exact official_equiv_renameEnds _ _ ((isElementaryConnected_renameEnds _ _ hF
    (hc ▸ subsingleton_singleton) BordismB.connectedSpace_disc).eq_discFromHom
      Canon.TQFT.isModelHom_of_oneCriticalPoint)

end Published2.Links.TwoDim
