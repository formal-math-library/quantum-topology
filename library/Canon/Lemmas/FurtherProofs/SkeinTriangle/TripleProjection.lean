/-
The projection of the branched double cover of the three changes of a crossing.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Roots
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Axis
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Cone
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CutPlane

/-!
# The branched double cover of the three changes

The plane less a torus and one level lies over the times and places of the three changes of a
crossing.  The fibres are the pairs of conjugate points, and local equations of the surface have
square roots upstairs.

## Main results

* `FurtherProofs.SkeinTriangle.IsTripleCover.tripleProj_eq_iff`,
  `FurtherProofs.SkeinTriangle.IsTripleCover.exists_tripleProj_eq`: the fibres.
* `FurtherProofs.SkeinTriangle.IsTripleCover.tripleMap_mem_cone_iff`: the real points lie over the
  surface.
* `FurtherProofs.SkeinTriangle.IsTripleCover.exists_isRootAt`: the square roots.
-/

open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot.Circuit
open FurtherProofs.Orbifold (IsRootAt)
open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {p q : ProjectivePlane}

/-- The differential of a composite vanishes on the kernel of the differential of the first map. -/
private theorem mfderiv_eq_zero_of_comp {F K N G L Q : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [TopologicalSpace N]
    [ChartedSpace K N] [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace L]
    {J' : ModelWithCorners ℝ G L} [TopologicalSpace Q] [ChartedSpace L Q] {f : ProjectivePlane → N}
    {g : N → Q} {k : ProjectivePlane → Q} (h : k =ᶠ[𝓝 p] g ∘ f)
    (hg : MDifferentiableAt J J' g (f p)) (hf : MDifferentiableAt (𝓡 4) J f p)
    {v : TangentSpace (𝓡 4) p} (hv : mfderiv (𝓡 4) J f p v = 0) :
    mfderiv (𝓡 4) J' k p v = 0 := by
  rw [h.mfderiv_eq, mfderiv_comp p hg hf]
  exact (congrArg (mfderiv J J' g (f p)) hv).trans (map_zero (mfderiv J J' g (f p)))

namespace IsTripleCover

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {τ : Fin 3 → ℝ}
  {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞} {Θ : ProjectivePlane → ℝ × ProjectivePlane}
  {β : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} (hΘ : IsTripleCover h τ c Θ β) (hc : IsClock τ c)
include hΘ hc

/-- The fibres are pairs of conjugate points. -/
theorem tripleProj_eq_iff (hp : p ∈ cutPlane) (hq : q ∈ cutPlane) :
    tripleProj c Θ p = tripleProj c Θ q ↔ p = q ∨ p = conjugate q := by
  constructor
  · intro h1
    have h2 : angle p = angle q := c.symm.injOn (hc.target_eq.ge hp.2) (hc.target_eq.ge hq.2)
      (congrArg Prod.fst h1)
    have h3 : coneMap (Θ p) = coneMap (Θ q) := by rw [hΘ.coneMap_eq hp, hΘ.coneMap_eq hq, h1]
    obtain ⟨h4, h5⟩ := (coneMap_eq_iff (hΘ.pos hp) (hΘ.pos hq)).1 h3
    refine h5.imp (fun h5 => hΘ.injOn hp hq (Prod.ext h2 (Prod.ext h4 h5))) fun h5 => ?_
    have h6 : Θ p = ((Θ q).1, conjugate (Θ q).2) := Prod.ext h4 h5
    exact hΘ.injOn hp (conjugate_mem_cutPlane hq) (Prod.ext (h2.trans (angle_conjugate q).symm)
      (h6.trans (hΘ.map_conjugate hq).symm))
  · rintro (rfl | rfl)
    · rfl
    · have h1 : coneMap (Θ (conjugate q)) = coneMap (Θ q) := by
        rw [hΘ.map_conjugate hq]
        exact (coneMap_eq_iff (x := (_, conjugate (Θ q).2)) (hΘ.pos hq) (hΘ.pos hq)).2
          ⟨rfl, .inr rfl⟩
      rw [tripleProj, h1, angle_conjugate, tripleProj]

/-- All times and places are covered. -/
theorem exists_tripleProj_eq (hh : IsSaddleRadius h) (x : ℝ × EuclideanSpace ℝ (Fin 3)) :
    ∃ p ∈ cutPlane, tripleProj c Θ p = x := by
  obtain ⟨y, hy, hyx⟩ := exists_coneMap_eq (tripleMap_ne_zero (τ := τ) hh x)
  have h1 : (√3)⁻¹ • (coneMap y).2 = x.2 := by
    rw [hyx]
    exact inv_smul_smul₀ (by positivity) x.2
  obtain ⟨p, hp, hpx, rfl⟩ := hΘ.exists_eq (t := x.1) hy (by rw [h1, hyx])
  refine ⟨p, hp, Prod.ext ?_ h1⟩
  exact (congrArg c.symm hpx).trans (c.left_inv (hc.source_eq ▸ mem_univ _))

omit hc in
/-- The points over a place are real where the lines are real. -/
theorem conjugate_snd_eq_iff (hp : p ∈ cutPlane) :
    conjugate (Θ p).2 = (Θ p).2 ↔ conjugate p = p := by
  have h1 := hΘ.map_conjugate hp
  refine ⟨fun h2 => hΘ.injOn (conjugate_mem_cutPlane hp) hp (Prod.ext (angle_conjugate p) ?_),
    fun h2 => ?_⟩
  · exact h1.trans (Prod.ext rfl h2)
  · rw [h2] at h1
    exact (congrArg Prod.snd h1).symm

omit hc in
/-- The real points lie over the surface. -/
theorem tripleMap_mem_cone_iff (hp : p ∈ cutPlane) :
    tripleMap h τ (tripleProj c Θ p) ∈ cone ↔ conjugate p = p := by
  rw [← hΘ.coneMap_eq hp, coneMap_mem_cone_iff (hΘ.pos hp), hΘ.conjugate_snd_eq_iff hp]

/-- The projection is smooth. -/
theorem contMDiffAt_tripleProj (hp : p ∈ cutPlane) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ (tripleProj c Θ) p := by
  have h1 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ c.symm (angle p) :=
    c.contMDiffOn_invFun.contMDiffAt (c.open_target.mem_nhds (hc.target_eq.ge hp.2))
  exact (h1.comp p (contMDiffAt_angle hp.1)).prodMk_space
    ((contDiff_snd.const_smul (√3)⁻¹).contMDiff.contMDiffAt.comp p
      (contMDiff_coneMap.contMDiffAt.comp p
        (hΘ.contMDiffOn.contMDiffAt (isOpen_cutPlane.mem_nhds hp))))

/-- The kernel of the differential of the projection. -/
theorem mfderiv_eq_zero_of_tripleProj (hh : IsSaddleRadius h) (h₁ : τ 2 + 1 ≤ τ 1)
    (h₀ : τ 1 + 1 ≤ τ 0) (hp : p ∈ cutPlane) {v : TangentSpace (𝓡 4) p}
    (hv : mfderiv (𝓡 4) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (tripleProj c Θ) p v = 0) :
    mfderiv (𝓡 4) (𝓡 1) angle p v = 0 ∧
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) coneMap (Θ p)
        (mfderiv (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 4)) Θ p v) = 0 := by
  have hP := (hΘ.contMDiffAt_tripleProj hc hp).mdifferentiableAt (by simp)
  have hC := isOpen_cutPlane.mem_nhds hp
  constructor
  · refine mfderiv_eq_zero_of_comp (g := c ∘ Prod.fst) ?_ ?_ hP hv
    · filter_upwards [hC] with q hq using (c.right_inv (hc.target_eq.ge hq.2)).symm
    · exact ((c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds
        (hc.source_eq ▸ mem_univ _))).comp _
          contDiff_fst.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  · have h1 := mfderiv_eq_zero_of_comp (k := coneMap ∘ Θ) (g := tripleMap h τ)
      (by filter_upwards [hC] with q hq using hΘ.coneMap_eq hq)
        ((contDiff_tripleMap h₁ h₀ hh).contMDiff.mdifferentiableAt (by simp)) hP hv
    rwa [mfderiv_comp p (contMDiff_coneMap.mdifferentiableAt (by simp))
      ((hΘ.contMDiffOn.contMDiffAt hC).mdifferentiableAt (by simp))] at h1

/-- **The projection is the branched double cover.** -/
theorem exists_isRootAt (hh : IsSaddleRadius h) (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0)
    (hp : p ∈ cutPlane) {f : ℂ × EuclideanSpace ℝ (Fin 3) → ℂ} {w : ℝ × ProjectivePlane → ℂ}
    (hw : IsRootAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) coneMap f w (Θ p)) :
    IsRootAt (𝓡 4) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (tripleProj c Θ) (f ∘ tripleMap h τ) (w ∘ Θ)
      p := by
  have hC := isOpen_cutPlane.mem_nhds hp
  have hΘp := hΘ.contMDiffOn.contMDiffAt hC
  have h1 : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ Θ q := by
    filter_upwards [hC] with q hq using hΘ.contMDiffOn.contMDiffAt (isOpen_cutPlane.mem_nhds hq)
  refine ⟨?_, ?_, ?_, fun v hv hv' => ?_⟩
  · filter_upwards [hC] with q hq using hΘ.contMDiffAt_tripleProj hc hq
  · filter_upwards [h1, hΘp.continuousAt.eventually hw.eventually_contMDiffAt] with q h2 h3
      using h3.comp q h2
  · filter_upwards [hC, hΘp.continuousAt.eventually hw.eventually_sq] with q h2 h3
    exact h3.trans (congrArg f (hΘ.coneMap_eq h2))
  · obtain ⟨h2, h3⟩ := hΘ.mfderiv_eq_zero_of_tripleProj hc hh h₁ h₀ hp hv
    refine hΘ.eq_zero v hp h2 (hw.eq_zero _ h3 ?_)
    rwa [mfderiv_comp p (hw.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp))
      (hΘp.mdifferentiableAt (by simp))] at hv'

end IsTripleCover

end FurtherProofs.SkeinTriangle
