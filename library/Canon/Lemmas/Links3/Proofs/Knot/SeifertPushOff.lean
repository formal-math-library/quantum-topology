/-
Push-offs of Seifert surfaces in space and in the 3-sphere.
-/
import Canon.Bridge.Proofs.Knot.SeifertCircleSurface
import Canon.Lemmas.StandardForms.Blanchfield.PushOff
import Canon.Other.Proofs.Lemmas.Knot.Seifert.LinkingMap

/-!
# Push-offs of Seifert surfaces

The proofs on Seifert forms push a Seifert surface `F` of `ℝ³` off itself along its positive normal
by a small amount, `Canon.SeifertSurface.side`. The official positive push-offs,
`StandardForms.Blanchfield.IsPositivePushOff`, are maps of a Seifert surface of a knot of the
3-sphere into its complement. Inverse stereographic projection carries the first to the second, up
to homotopy in the complement of the surface.

## Main results

* `Published3.Links.SeifertPushOff.eventually_side_homotopic`
-/

noncomputable section

open Knot StandardForms.Blanchfield
open scoped Manifold ContDiff Topology

namespace Published3.Links.SeifertPushOff

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (F : Canon.SeifertSurface k.toPeriodOne)

/-- The normal of a Seifert surface of the proofs extends to a smooth field on space that is the
positive normal of the surface in the official sense. -/
theorem exists_isOrientedSurface_normal :
    ∃ ν, IsSeifertMatrix.IsOrientedSurface k F.carrier ν ∧ ∀ p ∈ F.carrier, ν p = F.normal p := by
  have hs := isOrientedSpan_seifertSurface F
  obtain ⟨N, hN, hNF⟩ := exists_contDiff_normal_of_charts hs.isCompact.isClosed hs.isSurfaceAt
    hs.isSurfaceWithEdgeAt hs.continuousOn hs.norm_eq_one hs.inner_eq_zero
  refine ⟨N, ⟨hs.exists_isOfType_link, hs.isSurfaceAt, hs.isSurfaceWithEdgeAt, hN,
    fun p hp => by rw [hNF p hp]; exact hs.norm_eq_one p hp, fun γ w hγ hw => ?_⟩, hNF⟩
  rw [hNF _ (hγ 0 le_rfl)]
  exact ⟨hs.inner_eq_zero γ w hγ hw, fun i t hi => det_nonneg_seifertSurface F γ w hγ hw i t hi⟩

/-- Inverse stereographic projection, from a Seifert surface of space to its image. -/
def toImage : C(F.carrier, ↥(stereoInv '' F.carrier)) :=
  ⟨fun x => ⟨stereoInv x, x, x.2, rfl⟩,
    (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩

/-- Inverse stereographic projection, from the complement of a Seifert surface of space to that of
its image. -/
def toImageCompl : C(↥F.carrierᶜ, ↥(stereoInv '' F.carrier)ᶜ) :=
  ⟨fun x => ⟨stereoInv x, fun ⟨_, hy, h⟩ => x.2 (stereoInv_injective h ▸ hy)⟩,
    (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩

/-- **Push-offs of Seifert surfaces.** Let `F` be a Seifert surface, in the sense of the proofs, of
a knot of `ℝ³`. Its image in the 3-sphere has official positive push-offs, and for every one of
them, `f`, and every small enough `ε > 0` the push-off of `F` by `ε` along its normal becomes `f` in
the sphere, up to homotopy in the complement of the surface. -/
theorem eventually_side_homotopic :
    (∃ f, IsPositivePushOff k.toSphere (stereoInv '' F.carrier) f) ∧
      ∀ f, IsPositivePushOff k.toSphere (stereoInv '' F.carrier) f →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ h : ∀ p ∈ F.carrier, F.pushOff ε p ∉ F.carrier,
          ((toImageCompl F).comp (F.side ε h)).Homotopic (f.comp (toImage F)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨exists_isPositivePushOff (isOrientedSpan_seifertSurface F).isSeifertSurface.toSphere,
    fun f hf => ?_⟩
  obtain ⟨ν, hν, hνF⟩ := exists_isOrientedSurface_normal F
  let R := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4))
  have hid : ∀ x, Manifold.sphereDiffeomorph (n := 3) R x = x :=
    fun x => Subtype.ext (Manifold.coe_sphereDiffeomorph R x)
  have key := eventually_pushOff_homotopic R (k := k) (S := F.carrier) (ν := ν) ?_ ?_
    (fun s => hid _) (fun x => ?_) hν hf (toImage F) fun x => (hid _).symm
  · filter_upwards [key, F.eventually_pushOff_notMem_both] with ε ⟨g, hg, hgf⟩ hε
    refine ⟨fun p hp => (hε p hp).1, ?_⟩
    convert hgf using 1
    ext1 x
    refine Subtype.ext ((hg x).trans ((hid _).trans ?_)).symm
    rw [hνF x x.2]
    rfl
  · simp [R]
  · rintro _ ⟨x, -, rfl⟩ h
    exact stereoInv_apply_three_ne_one x (by simp [h, R])
  · rw [hid]
    exact (stereoInv_injective.mem_set_image).symm

end Published3.Links.SeifertPushOff
