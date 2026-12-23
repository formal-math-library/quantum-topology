/-
Discs in the ball: isotopic rims bound isotopic tame discs.
-/
import Canon.Lemmas.FurtherTheory.TameDisc.Sides
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Manifold3.CharacteristicSubmanifold

/-!
# Isotopies of tame discs

Two tame discs with the same rim are carried onto each other by a homeomorphism of the ball that
fixes the sphere, and by Alexander's trick this is the end of an isotopy.  An isotopy of the sphere
extends to the ball along the radii.  So tame discs with isotopic rims are isotopic.

## Main results

* `FurtherTheory.TameDisc.IsTame.exists_homeomorph_image_eq`: tame discs with the same rim.
* `FurtherTheory.TameDisc.IsTame.isIsotopicInto`: tame discs with isotopic rims.
-/

open Homeomorph Metric Set

noncomputable section

namespace FurtherTheory.TameDisc

variable {D D' : Set Ball}

/-- The radial extension of a homeomorphism of the sphere restricts to it. -/
theorem coneHomeomorph_ofSphere (g : Sphere ≃ₜ Sphere) (y : Sphere) :
    SphereCone.coneHomeomorph g (ofSphere y) = ofSphere (g y) :=
  Subtype.ext (SphereCone.cone_of_norm_eq_one g (norm_ofSphere y))

/-- The radial extension of a homeomorphism of the sphere that keeps the equator keeps the flat
disc. -/
theorem coneHomeomorph_image_flat {g : Sphere ≃ₜ Sphere} (hg : ∀ y, (g y).1 2 = 0 ↔ y.1 2 = 0) :
    SphereCone.coneHomeomorph g '' {x | x.1 2 = 0} = {x | x.1 2 = 0} := by
  ext x
  obtain ⟨x, rfl⟩ := (SphereCone.coneHomeomorph g).surjective x
  rw [(SphereCone.coneHomeomorph g).injective.mem_set_image, mem_ofPred_eq, mem_ofPred_eq,
    SphereCone.coneHomeomorph_apply]
  by_cases h : x.1 = 0
  · rw [h, SphereCone.cone_zero]
  · have h1 : SphereCone.cone g x.1 2 = ‖x.1‖ * (g (SphereCone.dir x.1 h)).1 2 := by
      rw [SphereCone.cone_of_ne_zero _ h]
      rfl
    have h2 : (SphereCone.dir x.1 h).1 2 = ‖x.1‖⁻¹ * x.1 2 := rfl
    rw [h1, mul_eq_zero_iff_left (norm_ne_zero_iff.2 h), hg, h2,
      mul_eq_zero_iff_left (inv_ne_zero (norm_ne_zero_iff.2 h))]

/-- **Tame discs with the same rim** are carried onto each other by a homeomorphism of the ball that
fixes the sphere. -/
theorem IsTame.exists_homeomorph_image_eq (hD : IsTame D) (hD' : IsTame D') (h : rim D = rim D') :
    ∃ u : Ball ≃ₜ Ball, (∀ y, u (ofSphere y) = ofSphere y) ∧ u '' D = D' := by
  obtain ⟨k, rfl⟩ := hD
  obtain ⟨k', rfl⟩ := hD'
  obtain ⟨f, hf⟩ := exists_homeomorph_sphere k
  obtain ⟨g, hg⟩ := exists_homeomorph_sphere (k.trans k'.symm)
  have hg' (y : Sphere) : k' (ofSphere (g y)) = k (ofSphere y) := by simp [hg]
  have hflat := coneHomeomorph_image_flat (g := g) fun y => by
    have := Set.ext_iff.1 h (f y)
    rw [rim, rim, mem_preimage, mem_preimage, hf, k.injective.mem_set_image, ← hg',
      k'.injective.mem_set_image] at this
    exact this.symm
  refine ⟨k.symm.trans ((SphereCone.coneHomeomorph g).trans k'), fun y => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := f.surjective y
    simp [hf, coneHomeomorph_ofSphere, hg']
  · nth_rw 2 [← hflat]
    rw [← image_comp, ← image_comp]
    exact image_congr fun x _ => by simp

/-- **Tame discs with isotopic rims are isotopic.** -/
theorem IsTame.isIsotopicInto (hD : IsTame D) (hD' : IsTame D') {P : Set Sphere}
    (g : unitInterval → Sphere ≃ₜ Sphere)
    (hg : Continuous fun p : unitInterval × Sphere => g p.1 p.2) (h0 : g 0 = Homeomorph.refl Sphere)
    (hP : ∀ t, g t '' P = P) (h1 : g 1 '' rim D = rim D') :
    Manifold3.IsIsotopicInto (ofSphere '' P) D D' := by
  -- the isotopy of the sphere, extended along the radii
  let F (t : unitInterval) : Ball ≃ₜ Ball := SphereCone.coneHomeomorph (g t)
  have hF : Continuous fun p : unitInterval × Ball => F p.1 p.2 :=
    ((SphereCone.continuous_cone_family hg).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hF0 (x : Ball) : F 0 x = x := by
    refine Subtype.ext ?_
    rw [SphereCone.coneHomeomorph_apply, h0]
    exact SphereCone.cone_id x.1
  -- it carries the first disc onto one with the rim of the second
  obtain ⟨u, hu, huD⟩ := IsTame.exists_homeomorph_image_eq (D := F 1 '' D) (by
      obtain ⟨k, rfl⟩ := hD
      exact ⟨k.trans (F 1), image_comp (F 1) k _⟩) hD'
    ((rim_image (fun y => (coneHomeomorph_ofSphere (g 1) y).symm) D).trans h1)
  obtain ⟨G, hG0, hG1, hGh, hGS⟩ := u.exists_isotopy_of_forall_norm_eq_one fun x hx =>
    hu ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩
  refine ⟨fun t => (F t).trans (hGh t).homeomorph, G.continuous.comp (continuous_fst.prodMk hF),
    Homeomorph.ext fun x => (hG0 _).trans (hF0 x), fun t => ?_, ?_⟩
  · nth_rw 2 [← hP t]
    rw [← image_comp, ← image_comp]
    refine image_congr fun y _ => ?_
    exact (congrArg (fun x => G (t, x)) (coneHomeomorph_ofSphere (g t) y)).trans
      (hGS t _ (norm_ofSphere _))
  · rw [← huD, ← image_comp]
    exact (image_congr fun x _ => hG1 (F 1 x)).subset

end FurtherTheory.TameDisc

end
