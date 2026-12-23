/-
The compressing discs of a sweep of space and those of its surface.
-/
import Canon.Bridge.Proofs.CassonGordon.Discs
import Canon.Bridge.Proofs.Waldhausen.Sweep.Endpoint
import Canon.Lemmas.Links2.Proofs.Manifold3.TransverseDisc

/-!
# Compressing discs of a surface of space

The proof of Waldhausen's theorem uses parametrised compressing discs of the zero set of a regular
function on space, which cross the surface along their boundary circle, lie in a given set and whose
circle spans no singular disc in the surface.  Their images are the compressing discs of the surface
in that set along whose circle the function has a nonzero derivative on the disc.

## Main results

* `Published2.Links.Manifold3.exists_sweepDisc_iff_isCompressingDisc`
-/

open Set Metric Filter Function Topology Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Manifold3

/-- **Compressing discs of a sweep.**  A subset of space is the image of a disc as in the proof of
Waldhausen's theorem exactly when it is a compressing disc of the surface, lies in the given set and
is transverse to the surface: at no point of its boundary circle the function is, on the disc, of
smaller order than the distance. -/
theorem exists_sweepDisc_iff_isCompressingDisc {G : Canon.RegularFunction}
    {S E : Set (EuclideanSpace ℝ (Fin 3))} :
    (∃ D : ℂ → EuclideanSpace ℝ (Fin 3),
      WaldhausenSphere.Sweep.IsCompressingDisc G S D ∧ D '' closedBall 0 1 = E) ↔
    Manifold3.IsCompressingDisc {x | G.toFun x = 0} E ∧ E ⊆ S ∧
      ∀ x ∈ E, G.toFun x = 0 → ¬ G.toFun =o[𝓝[E] x] fun y => y - x := by
  have key : ∀ {D : ℂ → EuclideanSpace ℝ (Fin 3)} {U : Set ℂ}, IsOpen U → closedBall 0 1 ⊆ U →
      ContDiffOn ℝ ∞ D U → InjOn D (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ D z)) → ∀ z ∈ closedBall (0 : ℂ) 1,
      G.toFun (D z) = 0 → (G.toFun =o[𝓝[D '' closedBall 0 1] (D z)] (fun y => y - D z) ↔
        fderiv ℝ (G.toFun ∘ D) z = 0) := fun {D U} hU hBU hD hi hd z hz h0 => by
    have hDz := (hD.contDiffAt (hU.mem_nhds (hBU hz))).differentiableAt (by simp)
    exact isLittleO_disc_iff hz (hD.continuousOn.mono hBU) hi hDz.mdifferentiableAt
      (by rw [mfderiv_eq_fderiv]; exact hd z hz)
      ((G.contDiff.differentiable (by simp) _).comp z hDz) h0
  constructor
  · rintro ⟨D, ⟨⟨U, hU, hBU, hD⟩, hi, hd, hrim, htr, hne, hS, hno⟩, rfl⟩
    have hcirc : D '' closedBall 0 1 ∩ {x | G.toFun x = 0} = D '' sphere 0 1 := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨z, hz, rfl⟩, h0⟩
        refine mem_image_of_mem D (mem_sphere_zero_iff_norm.2 ?_)
        exact (mem_closedBall_zero_iff.1 hz).antisymm
          (not_lt.1 fun h => hne z (mem_ball_zero_iff.2 h) h0)
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨mem_image_of_mem D (sphere_subset_closedBall hz), hrim z hz⟩
    refine ⟨⟨⟨D, ⟨U, hU, hBU, hD.contMDiffOn⟩, hi, fun z hz => ?_, rfl, hcirc.symm⟩, fun hb => ?_⟩,
      mapsTo_iff_image_subset.1 hS, ?_⟩
    · rw [mfderiv_eq_fderiv]
      exact hd z hz
    · exact hno (CassonGordon.exists_disc_of_boundsDisk hb
        (hD.continuousOn.mono (sphere_subset_closedBall.trans hBU))
        (fun z hz => mem_image_of_mem D (sphere_subset_closedBall hz)) hrim)
    · rintro _ ⟨z, hz, rfl⟩ h0 hG
      have hz1 : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2
        ((mem_closedBall_zero_iff.1 hz).antisymm
          (not_lt.1 fun h => hne z (mem_ball_zero_iff.2 h) h0))
      exact htr z hz1 ((key hU hBU hD hi hd z hz h0).1 hG)
  · rintro ⟨⟨⟨D, ⟨U, hU, hBU, hD⟩, hi, hd, rfl, hcirc⟩, hno⟩, hS, htr⟩
    rw [contMDiffOn_iff_contDiffOn] at hD
    have hd' : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ D z) := fun z hz => by
      rw [← mfderiv_eq_fderiv]
      exact hd z hz
    have hrim : ∀ z ∈ sphere (0 : ℂ) 1, G.toFun (D z) = 0 := fun z hz =>
      (hcirc.subset (mem_image_of_mem D hz)).2
    refine ⟨D, ⟨⟨U, hU, hBU, hD⟩, hi, hd', hrim, fun z hz h => ?_, fun z hz h => ?_,
      mapsTo_iff_image_subset.2 hS, ?_⟩, rfl⟩
    · have hzc := sphere_subset_closedBall hz
      exact htr _ (mem_image_of_mem D hzc) (hrim z hz)
        ((key hU hBU hD hi hd' z hzc (hrim z hz)).2 h)
    · obtain ⟨w, hw, e⟩ := hcirc.superset ⟨mem_image_of_mem D (ball_subset_closedBall hz), h⟩
      rw [← hi (sphere_subset_closedBall hw) (ball_subset_closedBall hz) e] at hz
      exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)
    · rintro ⟨F, hF, hFG, hFD⟩
      refine hno ?_
      have hb := CassonGordon.boundsDisk_of_disc (h := G.toFun) G.contDiff.contMDiff
        (fun x hx => by rw [mfderiv_eq_fderiv]; exact G.fderiv_ne_zero x hx) hF hFG
        fun z hz w hw e => hi (sphere_subset_closedBall hz) (sphere_subset_closedBall hw) (by
          rwa [hFD hz, hFD hw] at e)
      have he : (Subtype.val ⁻¹' (F '' sphere 0 1) : Set {x // x ∈ {x | G.toFun x = 0}}) =
          Subtype.val ⁻¹' (D '' closedBall 0 1) := by
        rw [hFD.image_eq, hcirc]
        ext x
        exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.2⟩⟩
      exact he ▸ hb

end Published2.Links.Manifold3
