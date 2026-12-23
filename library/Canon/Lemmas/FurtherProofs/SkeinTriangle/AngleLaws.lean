/-
Rotations and dilations keep the angles of the pictures of a crossing.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Angles
import Canon.Lemmas.FurtherProofs.SkeinTriangle.ConeDilation
import Canon.Lemmas.FurtherProofs.SkeinTriangle.ConeTurn

/-!
# Rotations and dilations of the pictures of a crossing

The angles around the surfaces of the changes of a crossing come from the symmetric matrices of rank
one.  A third of a turn of the ball turns the matrices, and near the boundary of the ball a dilation
of the picture dilates the matrices.  So both keep the angles.

## Main results

* `FurtherProofs.SkeinTriangle.IsAngular.isConformalAt_moving_turn`: rotations.
* `FurtherProofs.SkeinTriangle.IsAngular.isConformalAt_still_comp`: dilations.
-/

open FurtherProofs.InstantonKnot.Circuit (root)
open FurtherProofs.SingularCube (SaddleEquations)
open scoped ContDiff Topology
open Manifold Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {ι : Type}
  {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {Q : SaddleEquations}

/-- The matrices of the next picture are the turned ones. -/
private theorem IsSaddleRadius.saddleMap_thirdTurn (hh : IsSaddleRadius h) (j : ZMod 3)
    (x : ℝ × EuclideanSpace ℝ (Fin 3)) :
    saddleMap h (j + 2) (x.1, Knot.thirdTurn x.2) = coneTurn (saddleMap h j x) := by
  have h1 : h (x.1, Knot.thirdTurn x.2) = h x :=
    (hh.antitone x.1 (Knot.thirdTurn.norm_map x.2).ge).antisymm
      (hh.antitone x.1 (Knot.thirdTurn.norm_map x.2).le)
  have h2 : root (j + 2 + 1 : ZMod 3) = root 2 * root (j + 1 : ZMod 3) :=
    (congrArg root (by decide +revert : (j + 2 + 1 : ZMod 3) = 2 + (j + 1))).trans (root_add _ _)
  refine Prod.ext ?_ (map_smul Knot.thirdTurn _ _).symm
  show (h (x.1, Knot.thirdTurn x.2) : ℂ) * turnAxis (j + 2) x.1 = root 2 * (h x * turnAxis j x.1)
  rw [h1, turnAxis, turnAxis, h2, Circle.coe_mul]
  ring

/-- A third of a turn keeps the angles. -/
private theorem IsAngular.isConformalAt_moving_thirdTurn (hQ : IsAngular h U f Q) (j : ZMod 3)
    (x : ℝ × EuclideanSpace ℝ (Fin 3)) : IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (fun x => Q.moving (j + 2) (x.1, Knot.thirdTurn x.2)) (Q.moving j) x := by
  have hh := hQ.isSaddleRadius
  let g (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ × EuclideanSpace ℝ (Fin 3) :=
    (x.1, Knot.thirdTurn x.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk (Knot.thirdTurn.contDiff.comp contDiff_snd)
  have h1 (x) : saddleMap h (j + 2) (g x) = coneTurn (saddleMap h j x) :=
    hh.saddleMap_thirdTurn j x
  have h2 := saddleMap_ne_zero hh j x
  by_cases hx : saddleMap h j x ∈ cone
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hQ.subset_iUnion hx)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hQ.subset_iUnion ((coneTurn_mem_cone_iff h2).2 hx))
    have h3 := (hQ.isConformalAt_moving (x := g x) ((h1 x).symm ▸ hk)).comp hg.contMDiff
    have h4 := (isConformalAt_comp_coneTurn hQ.isEquationSystem hQ.exists_isRootAt h2 hk hi).comp
      (contDiff_saddleMap hh j).contMDiff
    refine (h3.trans ?_).trans (hQ.isConformalAt_moving hi).symm
    convert h4 using 1
    exact funext fun x => congrArg (f k) (h1 x)
  · have h3 (j : ZMod 3) (x) : Q.moving j x = 0 ↔ saddleMap h j x ∈ cone :=
      ((Q.isEquation_moving j).eq_zero_iff x).trans (hh.turnEquation_eq_zero_iff j x)
    refine .of_ne_zero (.of_forall ((Q.isEquation_moving _).contMDiff.comp hg.contMDiff))
      (.of_forall (Q.isEquation_moving j).contMDiff) ?_ ((h3 j x).not.2 hx)
    rw [ne_eq, h3]
    exact (h1 x).symm ▸ (coneTurn_mem_cone_iff h2).not.2 hx

/-- **The rotations keep the angles.** -/
theorem IsAngular.isConformalAt_moving_turn (hQ : IsAngular h U f Q) (j c : ZMod 3)
    (x : ℝ × EuclideanSpace ℝ (Fin 3)) : IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (fun x => Q.moving (j + c + 1) (x.1, Knot.saddleTurn c x.2)) (Q.moving j) x := by
  have key := hQ.isConformalAt_moving_thirdTurn
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by decide +revert
  · rw [show j + 0 + 1 = j + 2 + 2 by decide +revert]
    exact ((key (j + 2) (x.1, Knot.thirdTurn x.2)).comp (contDiff_fst.prodMk
      (Knot.thirdTurn.contDiff.comp contDiff_snd)).contMDiff).trans (key j x)
  · rw [show j + 1 + 1 = j + 2 by decide +revert]
    exact key j x
  · rw [show j + 2 + 1 = j by decide +revert]
    exact .refl _ _

/-- **Dilations keep the angles** where the picture is conical. -/
theorem IsAngular.isConformalAt_still_comp (hQ : IsAngular h U f Q) (j : ZMod 3)
    {ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {q : EuclideanSpace ℝ (Fin 3)}
    (hρ : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ ρ p) (hq : 1 ≤ ‖q‖) (hq' : 1 ≤ ‖ρ q‖)
    (hr : ∀ᶠ p in 𝓝 q, ∃ r : ℝ, 0 < r ∧ ρ p = r • p) :
    IsConformalAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Q.still j ∘ ρ) (Q.still j) q := by
  have hh := hQ.isSaddleRadius
  let M (p : EuclideanSpace ℝ (Fin 3)) : ℂ × EuclideanSpace ℝ (Fin 3) := saddleMap h j (0, p)
  have hM : ContDiff ℝ ∞ M := (contDiff_saddleMap hh j).comp (contDiff_prodMk_right 0)
  -- the dilation of the matrices
  let s (A : ℂ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
    inner ℝ (ρ ((√3)⁻¹ • A.2)) ((√3)⁻¹ • A.2) / ‖(√3)⁻¹ • A.2‖ ^ 2
  have hs {p : EuclideanSpace ℝ (Fin 3)} : (√3)⁻¹ • (M p).2 = p := inv_smul_smul₀ (by positivity) p
  have h1 {p : EuclideanSpace ℝ (Fin 3)} (hp : 1 ≤ ‖p‖) : ∀ᶠ p' in 𝓝 p, 7 / 8 < ‖p'‖ ^ 2 :=
    continuousAt_const.eventually_lt (by fun_prop) (by nlinarith)
  have h2 : ∀ᶠ p in 𝓝 q, 0 < s (M p) ∧ s (M p) • M p = M (ρ p) := by
    filter_upwards [h1 hq, hρ.self_of_nhds.continuousAt.eventually (h1 hq'), hr] with p hp hp'
      ⟨r, hr, hr'⟩
    have h3 : s (M p) = r := by
      have h4 : ‖p‖ ^ 2 ≠ 0 := by linarith
      simp only [s, hs, hr', real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_div_cancel_right₀ r h4
    refine ⟨h3 ▸ hr, ?_⟩
    rw [h3]
    show r • saddleMap h j (0, p) = saddleMap h j (0, ρ p)
    rw [saddleMap, saddleMap, hh.eq_zero 0 hp.le, hh.eq_zero 0 hp'.le, hr']
    simp [smul_comm r]
  have h3 (p : EuclideanSpace ℝ (Fin 3)) : Q.still j p = 0 ↔ M p ∈ cone :=
    ((Q.isEquation_still j).eq_zero_iff p).trans (hh.turnEquation_eq_zero_iff j (0, p))
  have h4 : M (ρ q) ∈ cone ↔ M q ∈ cone := by
    rw [← h2.self_of_nhds.2, smul_mem_cone_iff h2.self_of_nhds.1]
  by_cases hx : M q ∈ cone
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hQ.subset_iUnion hx)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hQ.subset_iUnion (h4.2 hx))
    have h5 : ∀ᶠ A in 𝓝 (M q), ContDiffAt ℝ ∞ s A := by
      have h6 : ContDiff ℝ ∞ fun A : ℂ × EuclideanSpace ℝ (Fin 3) => (√3)⁻¹ • A.2 :=
        contDiff_snd.const_smul _
      have h7 : ∀ᶠ p in 𝓝 ((√3)⁻¹ • (M q).2), ContDiffAt ℝ ∞ ρ p ∧ 7 / 8 < ‖p‖ ^ 2 := by
        rw [hs]
        exact hρ.and (h1 hq)
      filter_upwards [h6.continuous.continuousAt.eventually h7] with A ⟨hA, hA'⟩
      exact ((hA.comp A h6.contDiffAt).inner ℝ h6.contDiffAt).div (h6.norm_sq ℝ).contDiffAt
        (by linarith)
    have h6 := (isConformalAt_comp_smul hQ.isEquationSystem hQ.exists_isRootAt hx h5
      h2.self_of_nhds.1 (h2.self_of_nhds.2.symm ▸ hk) hi).comp hM.contMDiff
    have h7 := (hQ.isConformalAt_still hk).comp_of_eventually
      (hρ.mono fun p hp => hp.contMDiffAt)
    exact (h7.trans (h6.congr (h2.mono fun p hp => congrArg (f k) hp.2.symm) .rfl)).trans
      (hQ.isConformalAt_still hi).symm
  · refine .of_ne_zero ?_ (.of_forall (Q.isEquation_still j).contMDiff) ?_ ((h3 q).not.2 hx)
    · filter_upwards [hρ] with p hp
        using ((Q.isEquation_still j).contMDiff (ρ p)).comp p hp.contMDiffAt
    · exact (h3 (ρ q)).not.2 (h4.not.2 hx)

end FurtherProofs.SkeinTriangle
