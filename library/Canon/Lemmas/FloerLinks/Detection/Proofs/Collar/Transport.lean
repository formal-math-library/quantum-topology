/-
A piece with the height of one and the sign of another to which it is carried.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.LocalSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap

/-!
# Pieces carried to one another

Let a diffeomorphism carry the side and the edge of a piece to those of a second one so that the
three signs on the edges agree.  The height of the first piece with the sign of the second read
through the diffeomorphism is then a piece with nothing to fill, with the signs of the first, and
every lattice model of the second piece gives one of it.  So the remainder of a collar is treated
as the piece itself.

## Main results

* `FloerLinks.Lattice.exists_piece_of_carried`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- A piece carried to a second one with the three signs on the edge has a twin of the same height
and signs that is modelled wherever the second one is. -/
theorem exists_piece_of_carried {P P' : Piece SphereThree}
    (E : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (hside : E '' P.side = P'.side)
    (hedge : E '' P.edge = P'.edge)
    (hsign : ∀ x ∈ P.edge, (0 < P'.sign (E x) ↔ 0 < P.sign x) ∧
      (P'.sign (E x) = 0 ↔ P.sign x = 0)) :
    ∃ P₁ : Piece SphereThree, P₁.height = P.height ∧ P₁.filled = ∅ ∧
      (∀ x ∈ P.edge, (0 < P₁.sign x ↔ 0 < P.sign x) ∧ (P₁.sign x = 0 ↔ P.sign x = 0)) ∧
      ∀ N κ L c e, IsModel N κ L c P' e → IsModel N κ L c P₁ (E.trans e) := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => P'.sign (E y) :=
    P'.contMDiff_sign.comp E.contMDiff
  have hmem : ∀ {A B : Set SphereThree}, E '' A = B → ∀ y, E y ∈ B ↔ y ∈ A := fun h y =>
    h ▸ E.toEquiv.injective.mem_set_image
  refine ⟨{
    height := P.height
    sign := fun y => P'.sign (E y)
    filled := ∅
    isCompactSide := P.isCompactSide
    contMDiff_sign := hs
    transverse := fun y hy hys => ?_
    isConnected := P.isConnected
    filled_subset := empty_subset _
    filled_components := fun y hy => hy.elim }, rfl, rfl, hsign, fun N κ L c e h => ?_⟩
  · have hy' : P'.height (E y) = 0 := (hmem hedge y).2 hy
    have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => P'.height (E z) :=
      P'.isCompactSide.contMDiff.comp E.contMDiff
    refine Canon.Chartwise.surjective_mfderiv_prod_of_side (hH.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
      hy' hy
      (Canon.mfderiv_comp_diffeo_ne_zero P'.isCompactSide.contMDiff E
        (P'.isCompactSide.regular _ hy'))
      (P.isCompactSide.regular y hy) (Eventually.of_forall fun z hz => (hmem hside z).1 hz)
      (Canon.surjective_mfderiv_comp_diffeo
        (P'.isCompactSide.contMDiff.prodMk_space P'.contMDiff_sign) E
        (P'.transverse _ hy' hys))
  · have hpt : ∀ {x y}, Canon.toSphereThree y = (E.trans e) x →
        Canon.toSphereThree y = e (E x) := fun h => h
    refine ⟨h.pos, h.le_one, ?_, ?_, fun x hx y hy => h.sign_neg _ ((hmem hedge x).2 hx) y (hpt hy),
      fun x hx y hy => h.sign_pos _ ((hmem hedge x).2 hx) y (hpt hy), fun x hx y hy hn hp => ?_⟩
    · show (E.trans e) '' P.side = _
      rw [Diffeomorph.coe_trans, image_comp, hside, h.side]
    · show (E.trans e) '' P.edge = _
      rw [Diffeomorph.coe_trans, image_comp, hedge, h.edge]
    · obtain ⟨w, h₁, h₂, h₃, h₄⟩ := h.transverse _ ((hmem hedge x).2 hx) y (hpt hy) hn hp
      refine ⟨w, h₁, h₂, ?_, h₄⟩
      have he : ∀ z, P'.sign (E ((E.trans e).symm z)) = P'.sign (e.symm z) := fun z =>
        congrArg P'.sign (E.apply_symm_apply _)
      simpa only [he] using h₃

end FloerLinks.Lattice

end
