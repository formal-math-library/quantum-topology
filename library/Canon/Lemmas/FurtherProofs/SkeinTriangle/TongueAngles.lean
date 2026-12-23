/-
The angles of the pictures of a crossing at the end of a tongue.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Tongue
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.TongueEnd
import Canon.Lemmas.FurtherProofs.SkeinTriangle.AngleLaws

/-!
# The angles at the end of a tongue

A tongue ends in a turned ball, up to a dilation which is the identity on the unit ball.  The
pictures of a crossing and their changes have the same angles there as in the ball.

## Main results

* `FurtherProofs.SingularCube.IsTongueEnd.eventually_contDiffAt`: the dilation is smooth.
* `FurtherProofs.SkeinTriangle.IsAngular.isConformalAt_still_tongue`: the pictures.
* `FurtherProofs.SkeinTriangle.IsAngular.isConformalAt_moving_tongue`: their changes.
-/

open scoped Manifold ContDiff Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs

variable {Y : Type} {B : EuclideanSpace ℝ (Fin 3) → Y} {ε m : ℝ} {Ψ : Circle × ℂ → Y}
  {r : EuclideanSpace ℝ (Fin 3) → ℝ}

namespace SingularCube

/-- **The dilation is smooth** near the ball. -/
theorem IsTongueEnd.eventually_contDiffAt [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] (hr : IsTongueEnd B ε m Ψ r)
    (hB : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ B)
    (hBi : InjOn B (ball 0 (3 / 2))) (hΨ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ m) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (fun q => r q • q) q := by
  obtain ⟨Φ, hΦ, hBΦ⟩ := hB (r p • p)
  let c (q : EuclideanSpace ℝ (Fin 3)) : Y := Ψ (tonguePoint ε q)
  have hc : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ c :=
    (hΨ.comp (contMDiff_tonguePoint.comp (contDiff_const_smul ε).contMDiff)).congr fun q =>
      congrArg Ψ (tonguePoint_smul ε q).symm
  have h1 : ∀ᶠ q in 𝓝 p, c q = B (r q • q) :=
    hr.eventually_eq.filter_mono (nhds_le_nhdsSet (mem_closedBall_zero_iff.2 hp))
  -- the dilation is the inverse of the ball after the tongue
  let O : Set Y := Φ.target ∩ Φ.symm ⁻¹' ball 0 (3 / 2)
  have hO : IsOpen O := Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target
    isOpen_ball
  have hpO : c p ∈ O := by
    rw [h1.self_of_nhds, hBΦ hΦ]
    refine ⟨Φ.map_source hΦ, ?_⟩
    rw [mem_preimage, show Φ.symm (Φ (r p • p)) = r p • p from Φ.left_inv hΦ]
    exact mem_ball_zero_iff.2 (hr.norm_lt p)
  have h2 : ∀ᶠ q in 𝓝 p, r q • q = Φ.symm (c q) := by
    filter_upwards [h1, hc.continuous.continuousAt.eventually (hO.mem_nhds hpO)] with q hq hqO
    refine hBi (mem_ball_zero_iff.2 (hr.norm_lt q)) hqO.2 (hq.symm.trans ?_)
    exact (Φ.right_inv hqO.1).symm.trans (hBΦ (Φ.map_target hqO.1)).symm
  filter_upwards [h2.eventually_nhds, hc.continuous.continuousAt.eventually (hO.mem_nhds hpO)]
    with q hq hqO
  have h3 : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Φ.symm (c q) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hqO.1)
  exact (h3.comp q (hc q)).contDiffAt.congr_of_eventuallyEq hq

end SingularCube

namespace SkeinTriangle

open SingularCube (IsTongueEnd SaddleEquations tonguePoint)

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {ι : Type}
  {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {Q : SaddleEquations} (hQ : IsAngular h U f Q)
include hQ

/-- Rotations keep the angles of the pictures. -/
private theorem IsAngular.isConformalAt_still_turn (j c : ZMod 3) (q : EuclideanSpace ℝ (Fin 3)) :
    IsConformalAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Q.still (j + c + 1) ∘ Knot.saddleTurn c)
      (Q.still j) q := by
  let φ (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ × EuclideanSpace ℝ (Fin 3) :=
    (x.1, Knot.saddleTurn c x.2)
  have hφ : ContDiff ℝ ∞ φ := contDiff_fst.prodMk ((Knot.saddleTurn c).contDiff.comp contDiff_snd)
  have h1 := (Q.isConformalAt_early (j + c + 1) (x := φ (0, q)) (.inl le_rfl)).comp hφ.contMDiff
  exact (h1.symm.trans ((hQ.isConformalAt_moving_turn j c (0, q)).trans
    (Q.isConformalAt_early j (.inl le_rfl)))).comp (φ := fun q => ((0 : ℝ), q))
      (contDiff_prodMk_right 0).contMDiff

section

variable (hr : IsTongueEnd B ε m Ψ r) {p : EuclideanSpace ℝ (Fin 3)}
  (hp : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (fun q => r q • q) q) (j c : ZMod 3)
include hr hp

private theorem IsAngular.isConformalAt_still_smul : IsConformalAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (fun q => Q.still (j + c + 1) (Knot.saddleTurn c (r q • q))) (Q.still j) p := by
  refine ((hQ.isConformalAt_still_turn j c (r p • p)).comp_of_eventually (φ := fun q => r q • q)
    (hp.mono fun q hq => hq.contMDiffAt)).trans ?_
  rcases lt_or_ge ‖p‖ 1 with h1 | h1
  · refine (IsConformalAt.refl (Q.still j) p).congr ?_ .rfl
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const h1] with q hq
    rw [comp_apply, hr.eq_one hq.le, one_smul]
  · exact hQ.isConformalAt_still_comp j hp h1 (hr.one_le h1)
      (.of_forall fun q => ⟨r q, hr.pos q, rfl⟩)

private theorem IsAngular.isConformalAt_moving_smul (s t : ℝ) :
    IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (fun x => Q.moving (j + c + 1) (x.1 - s, Knot.saddleTurn c (r x.2 • x.2)))
      (fun x => Q.moving j (x.1 - s, x.2)) (t, p) := by
  let φ (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ × EuclideanSpace ℝ (Fin 3) := (x.1 - s, x.2)
  let ψ (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ × EuclideanSpace ℝ (Fin 3) :=
    (x.1 - s, r x.2 • x.2)
  have hφ : ContDiff ℝ ∞ φ := (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hψ : ∀ᶠ x in 𝓝 (t, p), ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ ψ x := by
    filter_upwards [continuous_snd.continuousAt.eventually hp] with x hx
    exact ((contDiffAt_fst.sub contDiffAt_const).prodMk
      (hx.comp x contDiffAt_snd)).contMDiffAt
  refine ((hQ.isConformalAt_moving_turn j c (ψ (t, p))).comp_of_eventually hψ).trans ?_
  rcases lt_or_ge ‖p‖ 1 with h1 | h1
  · refine (IsConformalAt.refl (Q.moving j ∘ φ) (t, p)).congr ?_ .rfl
    filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const h1]
      with x hx
    simp only [comp_apply, φ, ψ, hr.eq_one (le_of_lt hx), one_smul]
  · have h2 := (hQ.isConformalAt_still_comp j hp h1 (hr.one_le h1)
      (.of_forall fun q => ⟨r q, hr.pos q, rfl⟩)).comp (φ := Prod.snd) (x := (t, p))
        contDiff_snd.contMDiff
    exact ((Q.isConformalAt_early j (x := ψ (t, p)) (.inr (hr.one_le h1))).comp_of_eventually
      hψ).trans (h2.trans ((Q.isConformalAt_early j (x := φ (t, p)) (.inr h1)).comp
        hφ.contMDiff).symm)

end

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {c : ZMod 3}
  (hr : IsTongueEnd (B ∘ Knot.saddleTurn c) ε m Ψ r)
  (hB : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ B) (hBi : InjOn B (ball 0 (3 / 2)))
  (hΨ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ) {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ m)
  {j : ZMod 3}

omit hQ in
include hr hB hBi hΨ hp in
private theorem eventually_contDiffAt_smul :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (fun q => r q • q) q :=
  hr.eventually_contDiffAt (fun q => IsLocalDiffeomorphAt.comp _ _
    ((Knot.saddleTurn c).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph q) (hB _))
    (hBi.comp (Knot.saddleTurn c).injective.injOn fun q hq => by
      rwa [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, ← mem_ball_zero_iff]) hΨ hp

include hr hB hBi hΨ hp

/-- **The pictures** at the end of a tongue have the same angles as in the ball. -/
theorem IsAngular.isConformalAt_still_tongue {g : Y → ℂ} (hg : IsConformalAt
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (g ∘ B) (Q.still (j + c + 1)) (Knot.saddleTurn c (r p • p))) :
    IsConformalAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun q => g (Ψ (tonguePoint ε q))) (Q.still j)
      p := by
  have h1 := eventually_contDiffAt_smul hr hB hBi hΨ hp
  refine ((hg.comp_of_eventually (φ := fun q => Knot.saddleTurn c (r q • q)) (h1.mono fun q hq =>
    ((Knot.saddleTurn c).contDiff.contDiffAt.comp q hq).contMDiffAt)).congr ?_ .rfl).trans
      (hQ.isConformalAt_still_smul hr h1 j c)
  filter_upwards [hr.eventually_eq.filter_mono
    (nhds_le_nhdsSet (mem_closedBall_zero_iff.2 hp))] with q hq using congrArg g hq

/-- **The changes** at the end of a tongue have the same angles as in the ball. -/
theorem IsAngular.isConformalAt_moving_tongue {g : ℝ × Y → ℂ} {s t : ℝ} (hg : IsConformalAt
    𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (fun x => g (x.1, B x.2))
    (fun x => Q.moving (j + c + 1) (x.1 - s, x.2)) (t, Knot.saddleTurn c (r p • p))) :
    IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (fun x => g (x.1, Ψ (tonguePoint ε x.2)))
      (fun x => Q.moving j (x.1 - s, x.2)) (t, p) := by
  have h1 := eventually_contDiffAt_smul hr hB hBi hΨ hp
  let φ (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ × EuclideanSpace ℝ (Fin 3) :=
    (x.1, Knot.saddleTurn c (r x.2 • x.2))
  have hφ : ∀ᶠ x in 𝓝 (t, p), ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ φ x := by
    filter_upwards [continuous_snd.continuousAt.eventually h1] with x hx
    exact (contDiffAt_fst.prodMk ((Knot.saddleTurn c).contDiff.contDiffAt.comp x
      (hx.comp x contDiffAt_snd))).contMDiffAt
  refine ((hg.comp_of_eventually (φ := φ) hφ).congr ?_ .rfl).trans
    (hQ.isConformalAt_moving_smul hr h1 j c s t)
  filter_upwards [continuous_snd.continuousAt.eventually (hr.eventually_eq.filter_mono
    (nhds_le_nhdsSet (mem_closedBall_zero_iff.2 hp)))] with x hx
    using congrArg (fun y => g (x.1, y)) hx

end SkeinTriangle

end FurtherProofs
