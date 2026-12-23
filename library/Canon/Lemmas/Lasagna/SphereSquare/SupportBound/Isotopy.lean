/-
Framed links of space seen in the 3-sphere.
-/
import Canon.Knot.Sphere
import Canon.Lasagna.FramedLink
import Canon.Lemmas.Knot.FramedIsotopyExtension
import Canon.Lemmas.Knot.PlaneFraming

/-!
# Framed isotopy and links of the 3-sphere

A framed link of `ℝ³` gives an oriented framed link of the 3-sphere by inverse stereographic
projection.  By isotopy extension for framed links, isotopic framed links give links of the
sphere that differ by an orientation-preserving diffeomorphism.

## Main results

* `Lasagna.IsSphereImage K M`: `K` is the image of `M` in the sphere.
* `Lasagna.IsSphereImage.exists_preserves_isMappedTo`: images of isotopic framed links differ by
  an orientation-preserving diffeomorphism of the sphere.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna

variable {n : ℕ}

/-- The oriented framed link `K` of the sphere is the image of the framed link `M` of `ℝ³` under
inverse stereographic projection. -/
def IsSphereImage (K : SphereLink) (M : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
    ⟨M.toFun i t, a • deriv (M.toFun i) t⟩} ∧
  K.framing = {v | ∃ i t, v = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
    ⟨M.toFun i t, M.framing i t⟩}

/-- The velocities of the image in the sphere of a link. -/
theorem toSphere_velocity (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t a : ℝ) :
    (⟨L.toSphere i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩ :
        TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨L i t, a • deriv (L i) t⟩ := by
  have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ) =
      mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (L i t) (deriv (L i) t) := by
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.stereoInv ∘ L i) t (1 : ℝ) = _
    rw [mfderiv_comp t (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
      ((L.contDiff i).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ) =
    mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (L i t) (a • deriv (L i) t)
  exact (congrArg (a • ·) hm).trans (map_smul _ a _).symm

/-- Every framed link of `ℝ³` has an image in the sphere. -/
theorem exists_isSphereImage (M : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ K, IsSphereImage K M := by
  refine ⟨{ tangents := _, framing := _, exists_parametrization' :=
    ⟨n, M.toLink.toSphere, fun i t =>
      tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨M.toFun i t, M.framing i t⟩,
      fun i => ?_, fun i t => ?_, fun i t => rfl, fun i t a h => ?_, rfl, rfl⟩ }, ?_, rfl⟩
  · have h : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ fun t =>
        (⟨M.toFun i t, M.framing i t⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := fun t =>
      Bundle.contMDiffAt_totalSpace.2
        ⟨(M.toLink.contDiff i).contMDiff t, by simpa using (M.contDiff_framing i).contMDiff t⟩
    exact (Knot.contMDiff_stereoInv.contMDiff_tangentMap le_rfl).comp h
  · show tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv _ = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv _
    refine congrArg _ (Bundle.TotalSpace.ext (M.toLink.periodic i t) ?_)
    exact heq_of_eq (M.periodic_framing i t)
  · rw [toSphere_velocity] at h
    have h2 := eq_of_heq ((Bundle.TotalSpace.mk.injEq ..).mp h).2
    exact M.not_tangent i t a (Knot.mfderiv_stereoInv_injective _ h2)
  · simp only [toSphere_velocity]

/-- Scaling a vector in its fibre commutes with the differential. -/
theorem tangentMap_smul_mk {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] (f : M → M') (v : TangentBundle (𝓡 3) M) (a : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) f ⟨v.proj, a • v.2⟩ =
      ⟨(tangentMap (𝓡 3) (𝓡 3) f v).proj, a • (tangentMap (𝓡 3) (𝓡 3) f v).2⟩ :=
  Bundle.TotalSpace.ext rfl (heq_of_eq (map_smul _ a _))

/-- **Images of isotopic framed links differ by a diffeomorphism of the sphere** that preserves
the orientation. -/
theorem IsSphereImage.exists_preserves_isMappedTo {K K' : SphereLink}
    {M M' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hK : IsSphereImage K M)
    (hK' : IsSphereImage K' M')
    (h : M.IsotopicB M') :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
        K.IsMappedTo g K' := by
  obtain ⟨g, hg, hmap⟩ := h.exists_diffeomorph_sphere
  refine ⟨g, hg, ?_⟩
  have htan : ∀ i t (a : ℝ), tangentMap (𝓡 3) (𝓡 3) g
      (tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨M.toFun i t, a • deriv (M.toFun i) t⟩) =
      tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨M'.toFun i t, a • deriv (M'.toFun i) t⟩ :=
    fun i t a =>
      ((congrArg (tangentMap (𝓡 3) (𝓡 3) g)
        (tangentMap_smul_mk Knot.stereoInv ⟨M.toFun i t, deriv (M.toFun i) t⟩ a)).trans
          (tangentMap_smul_mk g _ a)).trans
        ((congrArg (fun v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
          (⟨v.proj, a • v.2⟩ : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
            (hmap i t).2.1).trans
          (tangentMap_smul_mk Knot.stereoInv ⟨M'.toFun i t, deriv (M'.toFun i) t⟩ a).symm)
  refine ⟨Set.ext fun v => ⟨?_, ?_⟩, Set.ext fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    rw [hK.1] at hw
    obtain ⟨i, t, a, ha, rfl⟩ := hw
    rw [hK'.1]
    exact ⟨i, t, a, ha, htan i t a⟩
  · intro hv
    rw [hK'.1] at hv
    obtain ⟨i, t, a, ha, rfl⟩ := hv
    exact ⟨_, by rw [hK.1]; exact ⟨i, t, a, ha, rfl⟩, htan i t a⟩
  · rintro ⟨w, hw, rfl⟩
    rw [hK.2] at hw
    obtain ⟨i, t, rfl⟩ := hw
    rw [hK'.2]
    exact ⟨i, t, (hmap i t).2.2⟩
  · intro hv
    rw [hK'.2] at hv
    obtain ⟨i, t, rfl⟩ := hv
    exact ⟨_, by rw [hK.2]; exact ⟨i, t, rfl⟩, (hmap i t).2.2⟩

end Lasagna
