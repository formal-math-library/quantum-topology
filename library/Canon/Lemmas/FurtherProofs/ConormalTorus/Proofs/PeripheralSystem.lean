/-
Knots of three-space with the same peripheral system up to signs.
-/
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.KnotContact.Conormal
import Canon.Lemmas.FurtherProofs.ConormalTorus.CompactIsotopy
import Canon.Lemmas.FurtherProofs.ConormalTorus.MirrorTube
import Canon.Port.PeripheralSystem.Proofs

/-!
# Peripheral systems up to signs

An isomorphism of the groups of two knots of three-space that carries meridian and longitude to
conjugates, by one element, of meridian and longitude or their inverses gives an isotopy of the
second knot with the first or with its mirror image.  Two signs that agree are absorbed by the
direction of the knots, and a reflection of space changes one sign.

## Main results

* `FurtherProofs.ConormalTorus.isotopicB_or_mirror_of_mulEquiv`
* `FurtherProofs.ConormalTorus.ambientIsotopic_or_mirror_of_mulEquiv`: the same for the images.
-/

open Knot Metric Set KnotContact
open scoped Manifold

namespace FurtherProofs.ConormalTorus

/-- Knots of three-space, with orientation-preserving tubes, whose peripheral systems are isomorphic
up to one conjugation are isotopic up to the direction. -/
theorem isotopicB_or_reverse_of_mulEquiv {K K' : SpaceKnot} {A B : Set Space}
    (hA : K.carrier = A) (hB : K'.carrier = B) {ν ν' : Circle × closedBall (0 : ℂ) 1 → Space}
    (hν : IsTube A ν) (hν' : IsTube B ν') (hor : PreservesOrientation (stereoInv ∘ ν))
    (hor' : PreservesOrientation (stereoInv ∘ ν')) {p p' : Circle × Circle}
    (φ : FundamentalGroup ↥Aᶜ (hν.boundaryTorus p) ≃* FundamentalGroup ↥Bᶜ (hν'.boundaryTorus p'))
    (c : FundamentalGroup ↥Bᶜ (hν'.boundaryTorus p'))
    (hμ : φ (hν.meridian p) = c * hν'.meridian p' * c⁻¹)
    (hℓ : φ (hν.longitude p) = c * hν'.longitude p' * c⁻¹) :
    K.IsotopicB K' ∨ K.reverse.IsotopicB K' := by
  have hcore : ∀ {S : Set Space} {τ : Circle × closedBall (0 : ℂ) 1 → Space}, IsTube S τ →
      range (stereoInv ∘ fun z : Circle => τ (z, 0)) = stereoInv '' S := fun {S τ} hτ => by
    rw [range_comp, ← hτ.2.1]
    congr 1
    ext x
    exact ⟨fun ⟨z, hz⟩ => ⟨(z, 0), rfl, hz⟩, fun ⟨⟨z, w⟩, hw, hx⟩ => ⟨z, by
      have hw0 : w = 0 := Subtype.ext hw
      rw [← hx, hw0]⟩⟩
  have h := (Canon.Port.orientedAmbientIsotopic_iff_peripheralSystem_proved A B ν ν' hν hν' hor hor'
    p p').1.2 ⟨φ, c, hμ, hℓ⟩
  obtain ⟨g, θ, hg, -, h⟩ := (orientedAmbientIsotopic_stereoInv_iff
    (hν'.1.continuous.comp (by fun_prop : Continuous fun z : Circle =>
      (z, (0 : closedBall (0 : ℂ) 1))))
    ((hcore hν').symm ▸ hν'.isPathConnected_compl_stereoInv.2.isConnected.isPreconnected)).2 h
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopic_iff.1 hg
  refine Link.isotopicB_or_reverse_of_ambientIsotopic_carrier_toSphere
    ⟨fun t => (hF t).homeomorph _, F.continuous, Homeomorph.ext h0, ?_⟩
  rw [Link.carrier_toSphere, Link.carrier_toSphere, hA, hB, ← hcore hν, ← hcore hν', ← range_comp]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨θ z, (h z).symm.trans (h1 _).symm⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨θ.symm z, (h1 _).trans ((h _).trans
      (congrArg (fun w => stereoInv (ν' (w, 0))) (θ.apply_symm_apply z)))⟩

/-- The image of the mirror image is the reflected image. -/
theorem carrier_mirror (K : SpaceKnot) : K.mirror.carrier = mirrorMap '' K.carrier :=
  Link.carrier_map K _ _ _ _

/-- Knots of three-space, with orientation-preserving tubes, whose peripheral systems are isomorphic
up to one conjugation and up to signs are isotopic up to the direction and up to mirror image. -/
theorem isotopicB_or_mirror_of_mulEquiv {K K' : SpaceKnot}
    {ν ν' : Circle × closedBall (0 : ℂ) 1 → Space} (hν : IsTube K.carrier ν)
    (hν' : IsTube K'.carrier ν') (hor : PreservesOrientation (stereoInv ∘ ν))
    (hor' : PreservesOrientation (stereoInv ∘ ν')) {p p' : Circle × Circle}
    (φ : FundamentalGroup ↥K.carrierᶜ (hν.boundaryTorus p) ≃*
      FundamentalGroup ↥K'.carrierᶜ (hν'.boundaryTorus p'))
    (c : FundamentalGroup ↥K'.carrierᶜ (hν'.boundaryTorus p'))
    (hμ : φ (hν.meridian p) = c * hν'.meridian p' * c⁻¹ ∨
      φ (hν.meridian p) = c * (hν'.meridian p')⁻¹ * c⁻¹)
    (hℓ : φ (hν.longitude p) = c * hν'.longitude p' * c⁻¹ ∨
      φ (hν.longitude p) = c * (hν'.longitude p')⁻¹ * c⁻¹) :
    (K.IsotopicB K' ∨ K.reverse.IsotopicB K') ∨
      K.mirror.IsotopicB K' ∨ K.mirror.reverse.IsotopicB K' := by
  have hinv : ∀ {G : Type} [Group G] {a b d : G}, a = d * b⁻¹ * d⁻¹ → a⁻¹ = d * b * d⁻¹ := by
    intro G _ a b d h
    rw [h]
    group
  rcases hμ with hμ | hμ <;> rcases hℓ with hℓ | hℓ
  · exact Or.inl (isotopicB_or_reverse_of_mulEquiv rfl rfl hν hν' hor hor' φ c hμ hℓ)
  · obtain ⟨ρ, hρ, q, hρo, E, hm, hl⟩ := exists_tube_mirror_longitude hν hor p
    refine Or.inr (isotopicB_or_reverse_of_mulEquiv (carrier_mirror K) rfl hρ hν' hρo hor'
      (E.symm.trans φ) c ?_ ?_)
    · rw [MulEquiv.trans_apply, ← hm, E.symm_apply_apply, hμ]
    · rw [MulEquiv.trans_apply, ← inv_inv (hρ.longitude q), ← hl, map_inv, E.symm_apply_apply,
        map_inv, hinv hℓ]
  · obtain ⟨ρ, hρ, q, hρo, E, hm, hl⟩ := exists_tube_mirror_meridian hν hor p
    refine Or.inr (isotopicB_or_reverse_of_mulEquiv (carrier_mirror K) rfl hρ hν' hρo hor'
      (E.symm.trans φ) c ?_ ?_)
    · rw [MulEquiv.trans_apply, ← inv_inv (hρ.meridian q), ← hm, map_inv, E.symm_apply_apply,
        map_inv, hinv hμ]
    · rw [MulEquiv.trans_apply, ← hl, E.symm_apply_apply, hℓ]
  · obtain ⟨ρ, hρ, q, hρo, E, hm, hl⟩ := exists_tube_mirror_longitude hν hor p
    obtain ⟨ρ', hρ', q', hρo', E', hm', hl'⟩ := exists_tube_mirror_meridian hρ hρo q
    have hK : K.carrier = mirrorMap '' (mirrorMap '' K.carrier) := by
      rw [image_image]
      refine (image_congr fun x _ => ?_).trans (image_id _) |>.symm
      ext i
      fin_cases i <;> simp [mirrorMap_apply]
    refine Or.inl (isotopicB_or_reverse_of_mulEquiv hK rfl hρ' hν' hρo' hor'
      ((E'.symm.trans E.symm).trans φ) c ?_ ?_)
    · rw [MulEquiv.trans_apply, MulEquiv.trans_apply, ← inv_inv (hρ'.meridian q'), ← hm', map_inv,
        E'.symm_apply_apply, map_inv, ← hm, E.symm_apply_apply, map_inv, hinv hμ]
    · rw [MulEquiv.trans_apply, MulEquiv.trans_apply, ← hl', E'.symm_apply_apply,
        ← inv_inv (hρ.longitude q), ← hl, map_inv, E.symm_apply_apply, map_inv, hinv hℓ]

/-- Knots that are isotopic up to the direction have ambient isotopic images. -/
theorem ambientIsotopic_of_isotopicB_or_reverse {K K' : SpaceKnot}
    (h : K.IsotopicB K' ∨ K.reverse.IsotopicB K') :
    Skein.AmbientIsotopic 𝓘(ℝ, Space) K.carrier K'.carrier := by
  rcases h with h | h
  · exact ambientIsotopic_carrier_of_isotopicB h
  · have h1 := ambientIsotopic_carrier_of_isotopicB h
    rwa [show K.reverse.carrier = K.carrier from Link.carrier_reorient _ _] at h1

/-- If an isomorphism of the groups of two knots of three-space carries meridian and longitude to
conjugates, by one element, of meridian and longitude or their inverses, then an ambient isotopy
carries the first knot or its mirror image onto the second knot. -/
theorem ambientIsotopic_or_mirror_of_mulEquiv {K K' : SpaceKnot}
    {ν ν' : Circle × closedBall (0 : ℂ) 1 → Space} (hν : IsTube K.carrier ν)
    (hν' : IsTube K'.carrier ν') (hor : PreservesOrientation (stereoInv ∘ ν))
    (hor' : PreservesOrientation (stereoInv ∘ ν')) {p p' : Circle × Circle}
    (φ : FundamentalGroup ↥K.carrierᶜ (hν.boundaryTorus p) ≃*
      FundamentalGroup ↥K'.carrierᶜ (hν'.boundaryTorus p'))
    (c : FundamentalGroup ↥K'.carrierᶜ (hν'.boundaryTorus p'))
    (hμ : φ (hν.meridian p) = c * hν'.meridian p' * c⁻¹ ∨
      φ (hν.meridian p) = c * (hν'.meridian p')⁻¹ * c⁻¹)
    (hℓ : φ (hν.longitude p) = c * hν'.longitude p' * c⁻¹ ∨
      φ (hν.longitude p) = c * (hν'.longitude p')⁻¹ * c⁻¹) :
    Skein.AmbientIsotopic 𝓘(ℝ, Space) K.carrier K'.carrier ∨
      Skein.AmbientIsotopic 𝓘(ℝ, Space) K.mirror.carrier K'.carrier :=
  (isotopicB_or_mirror_of_mulEquiv hν hν' hor hor' φ c hμ hℓ).imp
    ambientIsotopic_of_isotopicB_or_reverse ambientIsotopic_of_isotopicB_or_reverse

end FurtherProofs.ConormalTorus
