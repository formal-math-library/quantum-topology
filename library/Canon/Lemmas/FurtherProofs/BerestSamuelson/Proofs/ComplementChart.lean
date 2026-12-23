/-
Thickened annuli in the complement of a knot.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.AnnularChart
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.SpaceClass

/-!
# Thickened annuli in the complement of a knot

A thickened annulus in space off a knot is one in the complement of the knot, with the same
coordinates. A link of space that runs through it in part is a link of the complement with the same
part in the annulus. So relations between links in a thickened annulus hold for the classes of links
of space.

## Main results

* `Canon.PlatModel.exists_complementChart`: the coordinates and the links in the complement.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

/-- Coordinates `P` on a thickened annulus in space off a knot give coordinates `P'` on one in the
complement of the knot. Links of space with the part `C` off the annulus are links of the complement
with a common part `C'` off the annulus, and with the same coordinates in the annulus. -/
theorem exists_complementChart {R : Type*} [CommRing R] {K : Canon.Knot} (A : Rˣ)
    {P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hP : IsAnnularChart (standardOrientation 3) P) (hK : ∀ q, P q ∉ K.1.image)
    {C : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))} {W : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : Disjoint (Bundle.TotalSpace.proj '' C) (P '' W)) :
    ∃ (P' : EuclideanSpace ℝ (Fin 3) → K.sphereComplement)
      (C' : Set (TangentBundle (𝓡 3) K.sphereComplement)),
      IsAnnularChart K.complementOrientation P' ∧
        Disjoint (Bundle.TotalSpace.proj '' C') (P' '' W) ∧
        ∀ T, IsLinkIn K.1.imageᶜ (C ∪ tangentMap (𝓡 3) (𝓡 3) P '' T) →
          ∃ L : FramedLink (𝓡 3) K.sphereComplement,
            L.support = C' ∪ tangentMap (𝓡 3) (𝓡 3) P' '' T ∧
            spaceClass K R A (C ∪ tangentMap (𝓡 3) (𝓡 3) P '' T) = SkeinModule.mk _ R A L := by
  have hmem : ∀ q, toSphereThree (P q) ∈ K.sphereComplement := by
    rintro q ⟨p, hp, e⟩
    exact hK q (toSphereThree_injective e ▸ hp)
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞
      fun q => (⟨toSphereThree (P q), hmem q⟩ : K.sphereComplement) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (contMDiff_toSphereThree.comp hP.smooth)
  refine ⟨_, tangentMap (𝓡 3) (𝓡 3) Subtype.val ⁻¹' (tangentMap (𝓡 3) (𝓡 3) toSphereThree '' C),
    ⟨hs, fun q => ?_, fun q => Subtype.ext (congrArg toSphereThree (hP.periodic q)),
      fun p q h => hP.injective p q (toSphereThree_injective (congrArg Subtype.val h))⟩, ?_,
    fun T hT => ?_⟩
  · exact PreservesOrientationAt.of_comp_left (g := Subtype.val)
      (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
      ((preservesOrientationAt_toSphereThree (P q)).comp (hP.positive q)
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        (hP.smooth.mdifferentiableAt (by simp)))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, ⟨w, hw, e⟩, rfl⟩ ⟨q, hq, e'⟩
    have h : toSphereThree w.proj = toSphereThree (P q) :=
      (congrArg Bundle.TotalSpace.proj e).trans (congrArg Subtype.val e').symm
    exact disjoint_left.1 hC (mem_image_of_mem _ hw) ⟨q, hq, (toSphereThree_injective h).symm⟩
  · obtain ⟨L, hL⟩ := hT.exists_complementLink
    refine ⟨L, ?_, spaceClass_eq hL⟩
    have h : tangentMap (𝓡 3) (𝓡 3) toSphereThree '' (tangentMap (𝓡 3) (𝓡 3) P '' T) =
        tangentMap (𝓡 3) (𝓡 3) Subtype.val '' (tangentMap (𝓡 3) (𝓡 3)
          (fun q => (⟨toSphereThree (P q), hmem q⟩ : K.sphereComplement)) '' T) := by
      rw [image_image, image_image]
      exact image_congr fun v _ => (tangentMap_comp_at v
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        (hP.smooth.mdifferentiableAt (by simp))).symm.trans (tangentMap_comp_at v
          ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
          (hs.mdifferentiableAt (by simp)))
    rw [← K.injective_tangentMap_val.preimage_image L.support, hL, image_union, h, preimage_union,
      K.injective_tangentMap_val.preimage_image]

end Canon.PlatModel

end
