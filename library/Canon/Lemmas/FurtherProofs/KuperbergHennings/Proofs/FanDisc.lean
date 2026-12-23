/-
The upper fan of a spun domain at the discs over the slits.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.FanMap
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SlitHeight

/-!
# The upper fan at the discs over the slits

The curves of the fan of a spun domain arrive at the discs over the slits at the boundary plane of
the half space.  Near these points of the plane the map of the fan is a smooth immersion of the
plane, and the curves arrive transversally.

## Main results

* `FurtherProofs.KuperbergHennings.PageLines.contMDiffAt_fanMap_plane`
* `FurtherProofs.KuperbergHennings.PageLines.eq_zero_of_mfderiv_fanMap_plane`
-/

open Set Filter Manifold Manifold.SpunDomain
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergHennings.PageLines

variable {f : Plane → ℝ} {slit base top : Set Plane} {L : PageLines f slit base top}
  (h : IsDefining f) {x₀ : h.Carrier} {x : Space}

include h in
/-- The parameters of the points of the boundary plane depend smoothly on the point. -/
theorem contDiffAt_fanParam_plane (hx : x 2 = 0) (hd : 0 < L.depthSq (L.fanParam x)) :
    ContDiffAt ℝ ∞ (fun p : Plane => L.fanParam !₂[p 0, p 1, 0]) !₂[x 0, x 1] := by
  have hq := ((onLine_fanParam h hx.ge).depthSq_pos_iff).1 hd
  rw [fanParam, hx] at hq
  have h1 : ContDiff ℝ ∞ fun p : Plane => (p 1 + 1, -p 0) := by fun_prop
  exact h1.contDiffAt.prodMk (ContDiffAt.comp (f := fun p : Plane => (p 1 + 1, -p 0))
    (g := fun r => heightInv 1 L.heights r 0) !₂[x 0, x 1] (contDiffAt_heightInv_zero h hq)
    h1.contDiffAt)

/-- The points of the boundary plane. -/
theorem eq_of_apply_two_eq_zero (hx : x 2 = 0) :
    (!₂[(!₂[x 0, x 1] : Plane) 0, (!₂[x 0, x 1] : Plane) 1, 0] : Space) = x := by
  ext i
  fin_cases i
  exacts [rfl, rfl, hx.symm]

/-- On the boundary plane the coordinates of the map are smooth near a disc; their differential. -/
theorem hasFDerivAt_val_fanMap_plane (hx : x 2 = 0) (hd : 0 < L.depthSq (L.fanParam x)) :
    ContDiffAt ℝ ∞ (fun p : Plane => h.val (L.fanMap h x₀ !₂[p 0, p 1, 0])) !₂[x 0, x 1] ∧
      HasFDerivAt (fun p : Plane => h.val (L.fanMap h x₀ !₂[p 0, p 1, 0]))
        ((fderiv ℝ L.spunPoint (L.fanParam x)).comp
          (fderiv ℝ (fun p : Plane => L.fanParam !₂[p 0, p 1, 0]) !₂[x 0, x 1])) !₂[x 0, x 1] := by
  have h1 := contDiffAt_fanParam_plane h hx hd
  have h2 := (onLine_fanParam h hx.ge).contDiffAt_spunPoint h hd
  have e : (fun p : Plane => h.val (L.fanMap h x₀ !₂[p 0, p 1, 0])) =
      L.spunPoint ∘ fun p : Plane => L.fanParam !₂[p 0, p 1, 0] :=
    funext fun p => val_fanMap h (le_refl (0 : ℝ))
  rw [← eq_of_apply_two_eq_zero hx] at h2
  rw [e]
  refine ⟨h2.comp !₂[x 0, x 1] h1, ?_⟩
  have h3 := (h2.differentiableAt (by simp)).hasFDerivAt.comp !₂[x 0, x 1]
    (h1.differentiableAt (by simp)).hasFDerivAt
  rwa [eq_of_apply_two_eq_zero hx] at h3

/-- **Near a disc the map of the fan is smooth** on the boundary plane. -/
theorem contMDiffAt_fanMap_plane (hx : x 2 = 0) (hd : 0 < L.depthSq (L.fanParam x)) :
    ContMDiffAt (𝓡 2) (𝓡 3) 1 (fun p : Plane => L.fanMap h x₀ !₂[p 0, p 1, 0]) !₂[x 0, x 1] :=
  h.contMDiffAt_of_comp_val
    ((hasFDerivAt_val_fanMap_plane h hx hd).1.of_le (by simp)).contMDiffAt

/-- **The curves of the fan arrive transversally** at the discs. -/
theorem eq_zero_of_mfderiv_fanMap_plane (hx : x 2 = 0) (hd : 0 < L.depthSq (L.fanParam x))
    {w : Plane} {r : ℝ} (hw : valDeriv h _ (mfderiv (𝓡 2) (𝓡 3)
      (fun p : Plane => L.fanMap h x₀ !₂[p 0, p 1, 0]) !₂[x 0, x 1] w) =
        r • L.lineVec (L.fanParam x)) : w = 0 := by
  have H := onLine_fanParam h (L := L) hx.ge
  have h1 := mfderiv_comp (!₂[x 0, x 1] : Plane) (h.contMDiff_val.mdifferentiableAt (by simp))
    ((contMDiffAt_fanMap_plane h (x₀ := x₀) hx hd).mdifferentiableAt one_ne_zero)
  have h2 : mfderiv (𝓡 2) 𝓘(ℝ, Ambient)
      (h.val ∘ fun p : Plane => L.fanMap h x₀ !₂[p 0, p 1, 0]) !₂[x 0, x 1] = _ :=
    (hasFDerivAt_val_fanMap_plane h hx hd).2.hasMFDerivAt.mfderiv
  rw [h2] at h1
  have h3 := (congrArg (fun T : Plane →L[ℝ] Ambient => T w) h1).trans hw
  rw [← H.sqrt_smul_fderiv_spunPoint h hd, ← map_smul, ← map_smul] at h3
  have h4 := congrArg Prod.fst
    (H.fderiv_spunPoint_eq_zero h hd ((map_sub _ _ _).trans (sub_eq_zero.2 h3)))
  have h5 := ((contDiffAt_fanParam_plane h hx hd).differentiableAt (by simp)).hasFDerivAt.fst
  have h6 : ∀ i : Fin 2, HasFDerivAt (fun p : Plane => p i) (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)
      !₂[x 0, x 1] := fun i => (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt
  have h7 := congrArg (fun T : Plane →L[ℝ] ℝ × ℝ => T w)
    (h5.unique (((h6 1).add_const 1).prodMk (h6 0).neg))
  simp at h4 h7
  rw [h4] at h7
  ext i
  fin_cases i
  · exact neg_eq_zero.1 (congrArg Prod.snd h7).symm
  · exact (congrArg Prod.fst h7).symm

end FurtherProofs.KuperbergHennings.PageLines

end
