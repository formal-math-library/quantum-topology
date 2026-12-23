/-
Lemmas only: integral surgeries that give the same oriented manifold are joined by blow-downs.
-/
import Canon.Bridge.Proofs.Kirby.Equivalence
import Canon.Bridge.Proofs.Kirby.FennRourke
import Canon.Lemmas.Kirby.SurgeryExamples

/-!
# Surgery presentations of one oriented manifold

Framed links of the 3-sphere that give the same closed oriented manifold are isotopic to framed
links in space that present homeomorphic manifolds, so by Kirby's theorem these are joined by
isotopies and Fenn–Rourke moves in space, and each of them is such a chain in the sphere.

## Main results

* `FurtherProofs.IntegralGamma.fennRourkeEquivalent_of_diffeomorphic`
-/

noncomputable section

open Kirby Relation
open Knot.IntFramedLink (ofPeriodOne)
open scoped Manifold ContDiff
open Metric (sphere)

namespace FurtherProofs.IntegralGamma

variable {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {M M' : BordismB.ClosedOrientedManifold 3}

/-- **Integral surgeries that give diffeomorphic oriented manifolds** are joined by isotopies and
Fenn–Rourke moves. -/
theorem fennRourkeEquivalent_of_diffeomorphic (h : IsSurgery L M.carrier M.orientation)
    (h' : IsSurgery L' M'.carrier M'.orientation)
    (hd : M.orientation.Diffeomorphic M'.orientation) : FennRourkeEquivalent L L' := by
  obtain ⟨F, a, hF⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L
  obtain ⟨G, b, hG⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L'
  obtain ⟨N, hN⟩ := F.exists_isSurgeryPresentation
  obtain ⟨N', hN'⟩ := G.exists_isSurgeryPresentation
  have hFG : F.IsFennRourkeEquivalent G :=
    (hN.areOrientedHomeomorphic_iff_isFennRourkeEquivalent hN').1
      (((h.of_diffeomorphic hd).areOrientedHomeomorphic_of_isSurgeryPresentation hN hF).symm.trans
        (h'.areOrientedHomeomorphic_of_isSurgeryPresentation hN' hG))
  rw [fennRourkeEquivalent_iff_eqvGen]
  refine .trans _ _ _ (.rel _ ⟨_, (ofPeriodOne F (.refl _)).toSphere⟩
    (.inl (isotopicB_numbering hF _))) (.trans _ _ _ ?_
      (.rel ⟨_, (ofPeriodOne G (.refl _)).toSphere⟩ _ (.inl (isotopicB_numbering hG _).symm)))
  clear hF hG hN hN' a b
  induction hFG with
  | rel A B hAB =>
    exact eqvGen_toSphere (hAB.elim (fun hi => .rel _ _
      (.inl (Knot.IntFramedLink.isotopicB_of_isIsotopicUnoriented hi _ _)))
        (eqvGen_of_spatial_isFennRourkeMove _ _))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end FurtherProofs.IntegralGamma
