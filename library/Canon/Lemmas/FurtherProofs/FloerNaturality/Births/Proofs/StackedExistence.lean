/-
A second handle below a foot of the first one: existence.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BandFeet
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Bodies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.LiftedCuts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StackedHandles

/-!
# A second handle on the band of the first one

A band runs through the second foot of a handle. A second handle with both feet on the band, one
unit below, exists on some surface, and the two handles may be removed in either order.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_isBelow`: the second handle;
* `FurtherProofs.FloerNaturality.Cut.IsBelow.exists_isStacked`: both handles, in either order.
-/

noncomputable section

open Set Filter Function Topology Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

namespace Cut

/-- **The second handle below a foot** of the first one exists. -/
theorem exists_isBelow {F₀ : BasedSurface} {L : Cut F₀} {B : ℝ × ℝ → L.base}
    (hB : IsAnnularBand (𝓡 2) B) (hs : range B ⊆ L.offFoot) (hq : B (1 / 4, 0) = L.cap.disc₂ 0) :
    ∃ (F : BasedSurface) (K' : Cut F) (h : K'.base = F₀), ∀ b, ∀ᶠ v in 𝓝 0,
      cast (congrArg (fun F : BasedSurface => (F : Type)) h) (K'.disc b v) =
        L.cap.invFun (B (foot b (-1) v)) := by
  have hcen : ∀ p : ℝ × ℝ, p.2 ≠ 0 → B p ∉ L.cap.centres := fun p =>
    band_notMem_centres hB hs hq
  have hft : ∀ b, (foot b (-1) 0).2 ≠ 0 := fun b => by simp [foot]
  refine exists_cut_of_feet L (Φ := L.cap.invFun ∘ B) (oB := L.base.surface.orientation.comap B
    (hB.contMDiff.of_le (by simp)) hB.bijective_mfderiv) (fun b => ?_) (fun b => ?_) (fun h => ?_)
    fun b hb => ?_
  · exact (hB.isLocalDiffeomorph _).comp (hg := L.isLocalDiffeomorphAt_invFun (hcen _ (hft b)))
  · exact PreservesOrientationAt.comp (CutAndCap.preservesOrientationAt_invFun (hcen _ (hft b)))
      (L.base.surface.orientation.isOrientationPreserving_comap _ _ _ _)
      ((CutAndCap.contMDiffAt_invFun (hcen _ (hft b))).mdifferentiableAt (n := ∞) (by simp))
      (hB.contMDiff.mdifferentiableAt (n := ∞) (by simp))
  · have h1 := L.cap.rightInvOn.injOn (hcen _ (hft true)) (hcen _ (hft false)) h
    obtain ⟨-, m, hm⟩ := hB.injective_mod _ _ h1
    have h2 : (2 * m : ℝ) = 1 := by
      simp [foot] at hm
      linarith
    norm_cast at h2
    omega
  · refine (hs ⟨foot b (-1) 0, rfl⟩).1 ?_
    exact (L.cap.rightInvOn (hcen _ (hft b))).symm.trans (congrArg L.cap.toFun hb.symm)

/-- **Two handles on one band**, when the second one is given. -/
theorem IsBelow.exists_isStacked {F : BasedSurface} {K' : Cut F} {L : Cut K'.base}
    {B : ℝ × ℝ → L.base} (hK : K'.IsBelow L B) (hB : IsAnnularBand (𝓡 2) B)
    (hs : range B ⊆ L.offFoot) (hq : B (1 / 4, 0) = L.cap.disc₂ 0) :
    ∃ (K : Cut F) (L' : Cut K.base) (h : Diffeo L'.base L.base), K.IsStacked K' L' L h B := by
  have hev : ∀ b, ∀ᶠ v in 𝓝 0, K'.disc b v ∉ L.curve.range ∧
      L.cap.toFun (K'.disc b v) = B (foot b (-1) v) := fun b => by
    filter_upwards [hK b, eventually_foot_ne b (neg_ne_zero.2 one_ne_zero)] with v hv hv'
    have h1 := band_notMem_centres hB hs hq hv'
    rw [hv]
    exact ⟨L.cap.mapsTo_invFun h1, L.cap.rightInvOn h1⟩
  have hd : Disjoint K'.cap.centres L.curve.range := Set.disjoint_left.2 fun z hz => by
    obtain ⟨b, rfl⟩ := K'.range_disc_zero.symm.subset hz
    exact (hev b).self_of_nhds.1
  obtain ⟨K, r, hL⟩ := exists_isAlong_of_disjoint L hd
  obtain ⟨L', r', hL'⟩ := exists_isAlong hL.disjoint.symm (union_comm _ _ ▸ hL.isConnected)
  obtain ⟨h, hh⟩ := hL'.exists_isSquare hL
  have hd' : Disjoint K.cap.centres L'.curve.range :=
    Set.disjoint_left.2 fun z hz => hL'.centres_notMem hz
  refine ⟨K, L', h, hh, hB, hs, hq, hK, hd', hd, hh.eventually_apply_disc hL hd', fun b => ?_⟩
  filter_upwards [hh.symm.eventually_apply_disc hL' hd b, hev b] with v h1 h2
  rw [← h1, ← h2.2]
  exact h.toDiffeomorph.apply_symm_apply _

end Cut

end FurtherProofs.FloerNaturality

end
