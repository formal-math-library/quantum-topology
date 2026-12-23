/-
The cube of links of a marked diagram of a link in the 3-sphere.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleCubeExists
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.PlanarCubeExists
import Canon.Lemmas.FurtherProofs.SingularDetection.Disks

/-!
# The cube of links of a marked diagram

The diagram of a link in the 3-sphere shows a cube of links with an arc: the smoothings of all its
crossings, with a small circle around the marked point and a radius of it.

## Main result

* `FurtherProofs.SingularCube.exists_saddleCube`: the cube.  Its highest link is the given one
  with the boundary of a given meridian disk.
-/

open Diagram Metric Set SingularInstanton Filter
open scoped ContDiff Manifold

namespace FurtherProofs.SingularCube

variable {n : ℕ} {P : PD} {p : P.mirror.Edge}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n} {t : ℝ}
  {v : TangentSpace (𝓡 3) (K i t)}

/-- **The links of a marked diagram** of a link in the 3-sphere, with a small circle around the
marked point.  The highest one is the link with the boundary of a given meridian disk. -/
theorem exists_saddleCube (D : MeridianDisk K i t v) {o : P.Orientation}
    (h : P.IsPointedDiagramOfSphere o p K i) :
    ∃ X : SaddleCube (P.numCrossings + 1), X.Shows p ∧
      ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
        Φ '' (X.link (consZero _ _ fun _ => 2)).link.carrier = D.arcLink.link.carrier ∧
        Φ '' ((X.link (consZero _ _ fun _ => 2)).arc '' Icc 0 1) = D.arcLink.arc '' Icc 0 1 := by
  obtain ⟨C, L, hKL, hL, s₀, hs₀⟩ := exists_planarCube h
  have hψ := C.isStrandChart
  have hb := C.isBallSystem
  obtain ⟨X, hball, hlink, harc⟩ := hb.exists_saddleCube hψ fun i q hq w hw => by
    refine Fin.cases (fun he => bridge_ne hq hw (hψ.injective he)) (fun i he => ?_) i
    exact disjoint_left.1 (C.disjoint_range i) (mem_range_self _) ⟨q, he⟩
  have hlink' (v) : (X.link (consZero _ _ v)).link.carrier =
      Knot.stereoInv '' ((C.link (cubeIndex v)).carrier ∪ crossDisk C.strand '' sphere 0 1) := by
    have h1 := hb.smoothing_comp (Fin.succ_injective _) (v := cubeIndex (consZero _ _ v))
      fun i hi => by
        induction i using Fin.cases with
        | zero => rfl
        | succ i => exact absurd (mem_range_self i) hi
    rw [hlink, C.carrier_eq, ← h1]
    rfl
  have hL' : IsStrandChart L C.strand := ⟨hψ.toIsColumnChart, fun q => by rw [hL, hψ.mem_iff]⟩
  obtain ⟨v', D', hD'⟩ := hL'.exists_meridianDisk (Eventually.of_forall fun _ => Iff.rfl)
    (fun w _ hw => by
      have h1 := (hL'.mem_iff _).1 hw
      exact Complex.ext (by simpa using h1.2) (by simpa using h1.1)) hs₀
  obtain ⟨Φ, hΦ, hΦK, hΦD⟩ := MeridianDisk.exists_diffeomorph_link hKL.symm D' D
  refine ⟨X, ⟨C, Diffeomorph.refl _ _ _, ⟨fun x => Manifold.Orientation.preservesAt_id _ x,
    fun i q _ => hball i.succ q, fun v => (hlink' v).trans (image_id _).symm,
    fun v => image_congr fun s _ => harc _ s⟩, fun q _ => hball 0 q⟩, Φ, hΦ, ?_, ?_⟩
  · have hΦK' : Φ '' L.toSphere.carrier = K.carrier := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
        have h1 := hΦK j (s - s₀)
        rw [add_sub_cancel] at h1
        exact mem_iUnion.2 ⟨j, _, h1.symm⟩
      · intro hy
        obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
        have h1 := hΦK j (s - t)
        rw [add_sub_cancel] at h1
        exact ⟨_, mem_iUnion.2 ⟨j, mem_range_self _⟩, h1⟩
    have hsphere : Φ '' (D' '' sphere 0 1) = D '' sphere 0 1 := by
      rw [image_image]
      rcases hΦD with hΦD | hΦD
      · exact image_congr fun w hw => hΦD w (mem_sphere_zero_iff_norm.1 hw).le
      · rw [image_congr fun w hw => hΦD w (mem_sphere_zero_iff_norm.1 hw).le,
          ← image_image D (starRingEnd ℂ)]
        congr 1
        ext w
        exact ⟨fun ⟨z, hz, hzw⟩ => hzw ▸ by simpa using hz, fun hw => ⟨_, by simpa using hw,
          Complex.conj_conj w⟩⟩
    rw [hlink', image_union, show cubeIndex (fun _ : P.Crossing => 2) = fun _ => 2 from rfl, ← hL,
      ← L.carrier_toSphere, image_image, ← funext hD', image_union, hΦK', hsphere, carrier_arcLink]
  · rw [image_image]
    refine image_congr fun s hs => ?_
    have h1 : ‖(s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2
    rw [harc, ← hD', MeridianDisk.arcLink_arc]
    rcases hΦD with hΦD | hΦD
    · exact hΦD _ h1
    · rw [hΦD _ h1, Complex.conj_ofReal]

end FurtherProofs.SingularCube
