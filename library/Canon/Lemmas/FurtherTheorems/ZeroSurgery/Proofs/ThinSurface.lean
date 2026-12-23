/-
Seifert surfaces of thin knots.
-/
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Lemmas.Links.Proofs.Alexander.KnotPolynomial
import Canon.Lemmas.Links2.Proofs.SpanningMap.SeifertSurface
import Canon.Surgery.ZeroSurgery.Proofs.PropertyR

/-!
# A Seifert surface carried to a thin knot

A diffeomorphism of the sphere carries a knot to a knot in thin position; another one, which keeps
the thin knot, moves the pole off the image of a given Seifert surface.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isThin_seifertSurface`
-/

noncomputable section

open Set Metric Function Canon Canon.ThinPosition
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

/-- **A thin knot with a given surface.** A Seifert surface of a knot in the sphere is the image,
under a diffeomorphism of the sphere, of a Seifert surface in space of a thin knot. -/
theorem exists_isThin_seifertSurface
    {K : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hS : _root_.Knot.IsSeifertSurface K S)
    {g : ℕ} (hg : _root_.Surface.IsOfType S g 1 0) :
    ∃ (k : Canon.Knot) (F : SeifertSurface k.1) (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (L : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      IsThin k ∧ AreAmbientIsotopic K.carrier k.1.sphereImage ∧
        k.1.HasSeifertGenus (_root_.Knot.genus K) ∧ F.HasGenus g ∧
          L.carrier = k.1.sphereImage ∧ K.carrier = Φ '' L.carrier ∧
            S = Φ '' (toSphereThree '' F.carrier) := by
  obtain ⟨k₀, hk₀, hiso₀⟩ := K.exists_knot_areAmbientIsotopic_carrier
  obtain ⟨k, hk, hthin⟩ := exists_isThin (K := k₀.toPeriodOneKnot)
  obtain ⟨l, rfl⟩ := Published.Links.AlexanderPolynomial.exists_toPeriodOneKnot_eq k
  have hl : l.toPeriodOneKnot.1.sphereImage = l.toSphere.carrier := l.sphereImage_toPeriodOne
  have hiso := hiso₀.trans hk
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, l.toSphere.carrier = Φ '' K.carrier := by
    rcases _root_.Knot.Link.isotopicB_or_reverse_of_ambientIsotopic_carrier
      (_root_.Knot.ambientIsotopic_of_areAmbientIsotopic (hl ▸ hiso)) with h | h
    · obtain ⟨Φ, hΦ⟩ := h.exists_mapDiffeo_sphere
      exact ⟨Φ, by rw [← hΦ, _root_.Knot.Link.carrier_mapDiffeo]⟩
    · obtain ⟨Φ, hΦ⟩ := h.exists_mapDiffeo_sphere
      exact ⟨Φ, by rw [← hΦ, _root_.Knot.Link.carrier_mapDiffeo, _root_.Knot.Link.carrier_reverse]⟩
  -- the pole is moved off the surface
  have hΦS := hS.image Φ le_rfl hΦ
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1 hΦS.ne_univ
  obtain ⟨D, -, hfix, hDq⟩ := Published2.Links.SpanningMap.exists_diffeomorph_apply_eq_pole l
    (q := q) fun h => hq (hΦS.carrier_subset h)
  have hD : D '' l.toSphere.carrier = l.toSphere.carrier := by rw [image_congr hfix, image_id']
  have hDS := hΦS.image D le_rfl hD.symm
  have hpole : _root_.Knot.spherePole ∉ D '' (Φ '' S) := by
    rwa [← hDq, (show Injective D from D.injective).mem_set_image]
  obtain ⟨F, hF, hFg⟩ := _root_.Knot.Link.exists_other_of_isSeifertSurface
    (hDS.of_toSphere hpole) (_root_.Knot.isOfType_preimage_stereoInv hpole
      ((hg.of_homeomorph (Φ.toHomeomorph.image S)).of_homeomorph (D.toHomeomorph.image _)))
  have hsymm (A B) (h : D '' (Φ '' A) = B) : (Φ.trans D).symm '' B = A := by
    rw [← h, image_image, image_image]
    exact (image_congr fun x _ => (Φ.trans D).symm_apply_apply x).trans (image_id' A)
  refine ⟨l.toPeriodOneKnot, F, (Φ.trans D).symm, l.toSphere, hthin, hiso, ?_, hFg, hl.symm, ?_, ?_⟩
  · exact Canon.Knot.hasSeifertGenus_of_areAmbientIsotopic hk
      ((_root_.Knot.Link.hasSeifertGenus_iff_genus_of_isotopicB hk₀).2 rfl)
  · exact (hsymm _ _ (by rw [← hΦ, hD])).symm
  · refine (hsymm _ _ ?_).symm
    rw [hF, _root_.Knot.toSphereThree_eq_stereoInv, image_preimage_eq_of_subset]
    rw [_root_.Knot.range_stereoInv_eq_compl_pole]
    exact fun y hy hyp => hpole (hyp ▸ hy)

end FurtherTheorems.ZeroSurgery

end
