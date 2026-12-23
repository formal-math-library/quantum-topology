/-
A three-manifold with a neck is the result of a surgery on a framed zero-sphere.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.NeckExists
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.NeckCoordinates
import Canon.Manifold.Surgery

/-!
# Necks and framed zero-spheres

The balls of a neck, in parametrisations that extend to all of three-space, make up a framed
zero-sphere, and the middle sphere of the neck is the belt sphere of a handle attached there.

## Main results

* `FurtherNotions.KnotFloer.exists_framedSphere_of_polar`,
  `FurtherNotions.KnotFloer.exists_framedSphere_of_isNeck`.
-/

open Set Function Metric Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer

open FurtherProofs.RibbonDiagrams

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {i : N → M} {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N}
  {b : Bool → EuclideanSpace ℝ (Fin 3) → M}

/-- Scaling preserves the orientation of three-space. -/
theorem preserves_smul {r : ℝ} (hr : 0 < r) : (Manifold.Orientation.euclidean 3).Preserves
    (Manifold.Orientation.euclidean 3) fun y => r • y := by
  refine Manifold.Orientation.euclidean_preserves_of_det_pos (n := 3)
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')) ?_
  have h : ((ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') :
      EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = r • LinearMap.id := by
    ext v
    simp
  rw [h, LinearMap.det_smul, LinearMap.det_id]
  positivity

/-- Two points of the zero-sphere on the same side of the origin are equal. -/
theorem zeroSphere_eq_of_pos_iff {u v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1}
    (h : 0 < (u : EuclideanSpace ℝ (Fin 1)) 0 ↔ 0 < (v : EuclideanSpace ℝ (Fin 1)) 0) : u = v := by
  refine Subtype.ext (PiLp.ext fun k => ?_)
  rw [Subsingleton.elim k 0]
  rcases Manifold.coe_sphere_zero_apply_eq_one_or u with hu | hu <;>
    rcases Manifold.coe_sphere_zero_apply_eq_one_or v with hv | hv <;>
    rw [hu, hv] at h ⊢ <;> norm_num at h

omit [IsManifold (𝓡 3) ∞ N] in
/-- Two balls, of half the size, are a framed zero-sphere, and the middle sphere of a neck in polar
coordinates of the balls is the belt sphere of the handle. -/
theorem exists_framedSphere_of_polar [T2Space M]
    (hG : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ v, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ G (s, v))
    (hGi : InjOn G (Ioo (-1) 1 ×ˢ univ)) (hbi : ∀ j j', ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, b j y = b j' y' → j = j' ∧ y = y')
    (hGb : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      i (G (s, v)) = b true (s • (v : EuclideanSpace ℝ (Fin 3))) ∧
        i (G (-s, v)) = b false (s • (v : EuclideanSpace ℝ (Fin 3))))
    {o : Manifold.Orientation (𝓡 3) M} (hb : ∀ j, ContMDiff (𝓡 3) (𝓡 3) ∞ (b j))
    (ho : ∀ j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (Manifold.Orientation.euclidean 3).PreservesAt (bif j then -o else o) (b j) y) :
    ∃ S : Manifold.FramedSphere.Embedding o 0 3, S.IsBeltSphere i (G '' ({0} ×ˢ univ)) ∧
      ∀ u w, S.toFun (u, w) = b (decide (0 < (u : EuclideanSpace ℝ (Fin 1)) 0))
        ((1 / 2 : ℝ) • (w : EuclideanSpace ℝ (Fin 3))) := by
  have hhalf : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, (1 / 2 : ℝ) • w ∈ ball 0 1 := by
    intro w hw
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.1 hw]
  let F : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 3) → M := fun p =>
    b (decide (0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0)) ((1 / 2 : ℝ) • p.2)
  have hF : ∀ p, (fun y => b (decide (0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0))
      ((1 / 2 : ℝ) • y)) ∘ Prod.snd =ᶠ[𝓝 p] F := by
    intro p
    have hc : Continuous fun q : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ×
        EuclideanSpace ℝ (Fin 3) => (q.1 : EuclideanSpace ℝ (Fin 1)) 0 := by fun_prop
    have hd : ∀ᶠ q in 𝓝 p, decide (0 < (q.1 : EuclideanSpace ℝ (Fin 1)) 0) =
        decide (0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0) := by
      rcases Manifold.coe_sphere_zero_apply_eq_one_or p.1 with h | h
      · filter_upwards [hc.continuousAt.eventually_const_lt (h ▸ zero_lt_one)] with q hq
        simp [h, hq]
      · filter_upwards [hc.continuousAt.eventually_lt_const (h ▸ neg_one_lt_zero)] with q hq
        simp [h, hq.not_gt]
    filter_upwards [hd] with q hq
    simp only [F, hq, comp_apply]
  have hs : ∀ j, ContMDiff (𝓡 3) (𝓡 3) ∞ fun y => b j ((1 / 2 : ℝ) • y) := fun j =>
    (hb j).comp (contDiff_const_smul _).contMDiff
  have hso : ∀ j, ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (Manifold.Orientation.euclidean 3).PreservesAt (bif j then -o else o)
        (fun y => b j ((1 / 2 : ℝ) • y)) w := fun j w hw =>
    (ho j _ (hhalf w hw)).comp (preserves_smul (by norm_num) w) ((hb j).mdifferentiableAt (by simp))
      (differentiableAt_fun_id.fun_const_smul _).mdifferentiableAt
  let S : Manifold.FramedSphere.Embedding o 0 3 :=
    { toFun := fun p => F (p.1, p.2)
      injective' := by
        rintro ⟨u, w⟩ ⟨u', w'⟩ e
        obtain ⟨h₁, h₂⟩ := hbi _ _ _ (hhalf w w.2) _ (hhalf w' w'.2) e
        exact Prod.ext (zeroSphere_eq_of_pos_iff (decide_eq_decide.1 h₁))
          (Subtype.ext (smul_right_injective _ (by norm_num) h₂))
      exists_extension' := by
        refine ⟨F, fun p => ((hs _).comp contMDiff_snd p).congr_of_eventuallyEq (hF p).symm,
          fun _ => rfl, fun p => ?_⟩
        refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ (hF _)
        have hsd := fun j => (hs j).mdifferentiableAt (x := (p.2 : EuclideanSpace ℝ (Fin 3)))
          (by simp)
        rcases Manifold.coe_sphere_zero_apply_eq_one_or p.1 with h | h
        · have hp : 0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0 := by rw [h]; exact one_pos
          rw [decide_eq_true hp]
          exact Manifold.Orientation.PreservesAt.comp (f := Prod.snd) (hso true _ p.2.2)
            (Manifold.Orientation.preservesAt_snd_of_unique _ _ _
              (Manifold.sphereOrientation_zero_toFun_of_pos p.1 hp)) (hsd _) mdifferentiableAt_snd
        · have hp : (p.1 : EuclideanSpace ℝ (Fin 1)) 0 < 0 := by rw [h]; norm_num
          rw [decide_eq_false hp.not_gt, ← Manifold.Orientation.preservesAt_neg_left_iff,
            ← Manifold.Orientation.neg_prod]
          exact Manifold.Orientation.PreservesAt.comp (f := Prod.snd) (hso false _ p.2.2)
            (Manifold.Orientation.preservesAt_snd_of_unique _ _ _
              (Manifold.neg_sphereOrientation_zero_toFun_of_neg p.1 hp)) (hsd _)
            mdifferentiableAt_snd }
  -- the handle is half of the neck
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ := (EuclideanSpace.equiv (Fin 1) ℝ).trans
    ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 2 : ℝ) (by norm_num))))
  have he : ∀ x, e x = (1 / 2) * x 0 := fun x => rfl
  have hx : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, e x ∈ Ioo (-1 : ℝ) 1 := by
    intro x hx
    have h := abs_le.1 ((PiLp.norm_apply_le x 0).trans (mem_closedBall_zero_iff.1 hx))
    rw [he]
    constructor <;> linarith [h.1, h.2]
  let D := e.toDiffeomorph.prodCongr
    (Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
  have hD : ∀ p, D p = (e p.1, p.2) := fun p => rfl
  have hGd : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ
      (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
        IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 2)) (𝓡 3) ∞ (G ∘ D) p := fun p hp =>
    (D.isLocalDiffeomorph p).comp _ _
      (hG _ (hx p.1 (ball_subset_closedBall hp.1)) p.2)
  refine ⟨S, ⟨G ∘ D, ?_, fun p hp => (hGd p hp).contMDiffAt.contMDiffWithinAt, fun p hp =>
    ((hGd p hp).mfderivToContinuousLinearEquiv (by simp)).bijective, ?_, ?_⟩, fun _ _ => rfl⟩
  · exact hGi.comp D.injective.injOn fun p hp => ⟨hx p.1 hp.1, mem_univ _⟩
  · rw [image_comp]
    congr 1
    ext p
    constructor
    · rintro ⟨h₀, -⟩
      exact ⟨(0, p.2), ⟨rfl, mem_univ _⟩, Prod.ext ((map_zero e).trans h₀.symm) rfl⟩
    · rintro ⟨q, ⟨h₀, -⟩, rfl⟩
      exact ⟨(congrArg e h₀).trans (map_zero e), mem_univ _⟩
  · intro u v w θ hθ hw
    have hθ' : θ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hi := hGb _ hθ' v
    have hS : S.toFun (u, w) = b (decide (0 < (u : EuclideanSpace ℝ (Fin 1)) 0))
        ((θ / 2) • (v : EuclideanSpace ℝ (Fin 3))) := by
      show b _ ((1 / 2 : ℝ) • (w : EuclideanSpace ℝ (Fin 3))) = _
      rw [hw, smul_smul]
      congr 2
      ring
    have hDu : D (θ • (u : EuclideanSpace ℝ (Fin 1)), v) =
        (θ / 2 * (u : EuclideanSpace ℝ (Fin 1)) 0, v) :=
      Prod.ext ((he _).trans (by simp; ring)) rfl
    rw [hS, comp_apply, hDu]
    rcases Manifold.coe_sphere_zero_apply_eq_one_or u with hu | hu
    · rw [hu, mul_one, hi.1, decide_eq_true one_pos]
    · rw [hu, mul_neg_one, hi.2, decide_eq_false (by norm_num)]

/-- The balls of a neck, of half the size, are a framed zero-sphere, and the middle sphere of the
neck is the belt sphere of the handle. -/
theorem exists_framedSphere_of_isNeck [T2Space M] (h : IsNeck i G b)
    {o : Manifold.Orientation (𝓡 3) M} (hb : ∀ j, ContMDiff (𝓡 3) (𝓡 3) ∞ (b j))
    (ho : ∀ j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (Manifold.Orientation.euclidean 3).PreservesAt (bif j then -o else o) (b j) y) :
    ∃ S : Manifold.FramedSphere.Embedding o 0 3, S.IsBeltSphere i (G '' ({0} ×ˢ univ)) ∧
      ∀ u w, S.toFun (u, w) = b (decide (0 < (u : EuclideanSpace ℝ (Fin 1)) 0))
        ((1 / 2 : ℝ) • (w : EuclideanSpace ℝ (Fin 3))) :=
  exists_framedSphere_of_polar (fun _ hs v => h.isLocalDiffeomorphAt hs v) h.injOn_neck
    (fun _ _ _ hy _ hy' e => eq_of_ball_eq h.injOn_ball h.disjoint_ball hy hy' e) h.apply_neck hb ho

end FurtherNotions.KnotFloer
