/-
A map to the circle and a closed curve dual to each other on a surface of positive genus.
-/
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceCircleMap
import Canon.Lemmas.Port.Topology.LoopCurve
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.ProductClass
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Surface.KernelCovering

/-!
# A dual pair on a surface

The maps of a compact surface with one boundary circle to the circle have classes of rank twice the
genus.  So if the genus is positive some primitive class has degree zero on a given circle, and is
given by a map that is `1` there.

## Main results

* `FurtherProofs.PropertyP.exists_dualPair`
-/

noncomputable section

open Function Bruschlinsky
open scoped unitInterval

namespace FurtherProofs.PropertyP

/-- **A dual pair off a circle.** On a surface of positive genus some map to the circle is `1` on a
given embedded circle and has degree one on a closed curve. -/
theorem exists_dualPair {S : Type*} [TopologicalSpace S] {g : ℕ} (hS : Surface.IsOfType S g 1 0)
    (hg : 0 < g) (b : C(Circle, S)) (hb : Injective b) :
    ∃ (u : C(S, Circle)) (c : C(Circle, S)), (∀ z, u (b z) = 1) ∧ Circle.degree (u.comp c) = 1 := by
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  have := hS.compactSpace
  have := hS.t2Space
  obtain ⟨hfin, hr, -⟩ := hS.finrank_H1
  obtain ⟨a, ha, ha0⟩ : ∃ a : H1 S, degree b a = 0 ∧ a ≠ 0 := by
    by_contra! h
    have h1 := LinearMap.finrank_le_finrank_of_injective
      (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 h))
    rw [Module.finrank_self] at h1
    have := hr one_pos
    omega
  obtain ⟨x⟩ : Nonempty S := inferInstance
  obtain ⟨v, k, hv, rfl⟩ := exists_cls_eq_zsmul ha0 x
  have hd : Circle.degree (v.comp b) = 0 := by
    rw [map_zsmul, degree_cls, smul_eq_mul] at ha
    exact (mul_eq_zero.1 ha).resolve_left fun hk =>
      ha0 (hk ▸ zero_zsmul _)
  obtain ⟨u, hu, hud⟩ := FloerAnalysis.Surgery.exists_circleMap_eq_one v (fun _ : Unit => b)
    (fun _ => hb) (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ => hd
  obtain ⟨γ, hγ⟩ := hv (Multiplicative.ofAdd 1)
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  refine ⟨u, p.circleCurve', hu (), (hud _).trans ?_⟩
  obtain ⟨F, hF⟩ := Circle.exists_lift (v.comp p.circleCurve')
  refine Circle.degree_eq_of_lift F.continuous hF (t := 0) ?_
  have h := (Circle.fundamentalGroupEquiv_apply_eq_iff (p.map v.continuous)
    ⟨fun t => F (2 * Real.pi * t), by fun_prop⟩ (fun t => ?_) 1).1 hγ
  · simpa using h
  · show Circle.exp (F (2 * Real.pi * t)) = v (p t)
    rw [hF, ContinuousMap.comp_apply, p.circleCurve_exp']

end FurtherProofs.PropertyP
