/-
Tubes of the sphere that frame a link, as tubes of links of space.
-/
import Canon.FoamCategories.Kirby.FramedTube
import Canon.Lemmas.DehnSurgery.ConjugateCorePair
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Presentation
import Canon.Lemmas.Lasagna.CableBraid.Model.EveryTube

/-!
# Tubes of the sphere from tubes of space

A tube that frames a link of the sphere is carried by an isotopy of the sphere to the image of a
tube of space that presents the link: reflect some discs of any presenting tube, so that both
tubes are positive after the same reflections.

## Main results

* `FoamCat.KirbyColour.exists_spaceTube_carried`: the presenting tube and the isotopy.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace FoamCat.KirbyColour

/-- **A framing tube of the sphere is carried to a presenting tube of space.** -/
theorem exists_spaceTube_carried {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {T : Knot.Tube L.toLink} (hT : L.IsFramedBy T) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (T' : Knot.Tube K)
      (Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      K.toSphere.IsotopicB L.toLink ∧ (∀ i, (T'.corePair i).linkingNumber 0 1 = L.framing i) ∧
      Manifold.IsSmoothlyIsotopicRefl Ξ ∧
      ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T'.toSphere i (t, w) := by
  obtain ⟨K, T₁, hK, hfr⟩ := exists_tube_framing L
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨c₁, hc₁⟩ := T₁.toSphere.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  let T' := T₁.conjOn fun i => xor (c i) (c₁ i)
  have hfr' : ∀ i, (T'.corePair i).linkingNumber 0 1 = L.framing i := fun i =>
    (congrArg (fun M => Knot.Link.linkingNumber M 0 1) (T₁.corePair_conjOn _ i)).trans (hfr i)
  have hc' : (T'.toSphere.conjOn c).PreservesOrientation (Manifold.sphereOrientation 3) := by
    intro i
    have e : (T'.toSphere.conjOn c) i = (T₁.toSphere.conjOn c₁) i := funext fun p => by
      show Knot.stereoInv (T₁ i (Knot.Tube.discConjIf (xor (c i) (c₁ i))
        (Knot.Tube.discConjIf (c i) p))) = Knot.stereoInv (T₁ i (Knot.Tube.discConjIf (c₁ i) p))
      cases c i <;> cases c₁ i <;> simp [Knot.Tube.discConjIf]
    rw [e]
    exact hc₁ i
  have hlk : ∀ i, (T'.toSphere.corePair i).sphereLinkingNumber 0 1 =
      (T.corePair i).sphereLinkingNumber 0 1 := fun i => by
    rw [hT i, ← hfr' i, ← Knot.Link.sphereLinkingNumber_toSphere]
    exact congrArg (fun M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 =>
      M.sphereLinkingNumber 0 1) (Knot.Link.ext fun j s => rfl)
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.symm.exists_diffeomorph_family_sphere
  obtain ⟨Ξ, hi, hΞ⟩ := Lasagna.CableBraid.exists_carried_of_family T T'.toSphere c hc hc' hlk
    hψ hψ0 fun i t => (hψ1 i t).symm
  exact ⟨K, T', Ξ, hK, hfr', hi, hΞ⟩

end FoamCat.KirbyColour

end
