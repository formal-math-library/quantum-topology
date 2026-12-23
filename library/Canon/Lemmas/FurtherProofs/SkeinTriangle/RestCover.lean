/-
The branched double cover of the picture of a crossing.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Picture
import Canon.Lemmas.FurtherProofs.SkeinTriangle.SaddleEquations
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TripleOrientation

/-!
# The branched double cover of a crossing

The space with the two arcs of a crossing is covered by an open solid torus.  This is a part of the
cover of the three changes of a crossing, before the first change.

## Main results

* `FurtherProofs.SkeinTriangle.IsTripleCover.rest_eq_iff`,
  `FurtherProofs.SkeinTriangle.IsTripleCover.surjective_rest`: the fibres.
* `FurtherProofs.SkeinTriangle.IsTripleCover.isRootAt_rest`: the square roots.
* `FurtherProofs.SkeinTriangle.IsTripleCover.preservesAt_rest`: the orientations.
-/

open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Circuit
open FurtherProofs.Orbifold (IsRootAt exists_isRootAt_of_ne_zero)
open FurtherProofs.SingularCube (longArcs)
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {τ : Fin 3 → ℝ}
  {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞} {Θ : ProjectivePlane → ℝ × ProjectivePlane}
  {β : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- Before the first change the matrices are those of the first picture. -/
theorem tripleMap_of_le (hh : IsSaddleRadius h) (h₁ : τ 2 + 1 ≤ τ 1) {t : ℝ} (ht : t ≤ τ 2)
    (q : EuclideanSpace ℝ (Fin 3)) : tripleMap h τ (t, q) = saddleMap h 2 (0, q) := by
  have h1 : change τ t = 2 := if_pos (by linarith)
  rw [tripleMap, h1]
  exact hh.saddleMap_of_le 2 (x := (t - τ 2, q)) (by dsimp only; linarith)

/-- The picture of the crossing. -/
theorem saddleMap_mem_cone_iff (hh : IsSaddleRadius h) (q : EuclideanSpace ℝ (Fin 3)) :
    saddleMap h 2 (0, q) ∈ cone ↔ q ∈ longArcs :=
  (hh.turnEquation_eq_zero_iff 2 (0, q)).symm

/-- The points of the plane at a time before the changes. -/
def restPoint (τ : Fin 3 → ℝ) (c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞) (x : Circle × ℂ) :
    ProjectivePlane :=
  (chart 0).symm (c (τ 2), x)

section

variable (hc : IsClock τ c) (h₁ : τ 2 + 1 ≤ τ 1)
include hc h₁

theorem IsClock.mem_target (x : Circle × ℂ) : (c (τ 2), x) ∈ (chart 0).target :=
  (chart_target 0).ge (.inr (hc.mem_arc_zero h₁ le_rfl))

theorem IsClock.chart_restPoint (x : Circle × ℂ) : chart 0 (restPoint τ c x) = (c (τ 2), x) :=
  (chart 0).right_inv (hc.mem_target h₁ x)

theorem IsClock.tube_restPoint (x : Circle × ℂ) : tube 0 (restPoint τ c x) = x :=
  congrArg Prod.snd ((chart_apply 0 _).symm.trans (hc.chart_restPoint h₁ x))

theorem IsClock.injective_restPoint : Injective (restPoint τ c) := fun x y h =>
  (hc.tube_restPoint h₁ x).symm.trans ((congrArg (tube 0) h).trans (hc.tube_restPoint h₁ y))

theorem IsClock.contMDiff_restPoint :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (restPoint τ c) := fun x =>
  ((chart 0).contMDiffOn_invFun.contMDiffAt ((chart 0).open_target.mem_nhds
    (hc.mem_target h₁ x))).comp x (contMDiffAt_const.prodMk contMDiffAt_id)

theorem IsClock.eq_zero_of_mfderiv_restPoint {x : Circle × ℂ}
    {v : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) x}
    (hv : mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 4) (restPoint τ c) x v = 0) : v = 0 := by
  have h1 : MDifferentiableAt (𝓡 4) ((𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (chart 0)
      (restPoint τ c x) := ((chart 0).contMDiffOn_toFun.contMDiffAt ((chart 0).open_source.mem_nhds
        ((chart 0).map_target (hc.mem_target h₁ x)))).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp x h1 ((hc.contMDiff_restPoint h₁).mdifferentiable (by simp) x)
  have h3 : chart 0 ∘ restPoint τ c = fun x => (c (τ 2), x) := funext (hc.chart_restPoint h₁)
  rw [h3, mfderiv_prod_right] at h2
  let D := mfderiv (𝓡 4) ((𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (chart 0) (restPoint τ c x)
  exact congrArg Prod.snd ((congrArg (fun L => L v) h2).trans ((congrArg D hv).trans (map_zero D)))

theorem IsClock.conjugate_restPoint (x : Circle × ℂ) :
    conjugate (restPoint τ c x) = restPoint τ c (x.1⁻¹, conj x.2) := by
  have h1 : restPoint τ c x ∈ (chart 0).source := (chart 0).map_target (hc.mem_target h₁ x)
  have h2 : conjugate (restPoint τ c x) ∈ (chart 0).source := by
    rw [chart_source] at h1 ⊢
    simpa only [mem_ofPred_eq, share_conjugate, imbalance_conjugate] using h1
  rw [← (chart 0).left_inv h2]
  refine congrArg (chart 0).symm ((chart_apply 0 _).trans ?_)
  rw [angle_conjugate, tube_conjugate, hc.tube_restPoint h₁]
  exact congrArg (·, _) (congrArg Prod.fst ((chart_apply 0 _).symm.trans (hc.chart_restPoint h₁ x)))

end

namespace IsTripleCover

variable (hΘ : IsTripleCover h τ c Θ β) (hc : IsClock τ c) (h₁ : τ 2 + 1 ≤ τ 1)
include hΘ hc h₁

theorem restPoint_mem (x : Circle × ℂ) :
    restPoint τ c x ∈ cutPlane ∧ tripleProj c Θ (restPoint τ c x) = (τ 2, β x) := by
  have h1 := chart_symm_eq (hc.mem_target h₁ x)
  rw [restPoint, h1]
  exact hΘ.tripleProj_back hc h₁ le_rfl x.1 x.2

/-- The double cover is smooth. -/
theorem contMDiff_rest : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ β := by
  have h1 : β = fun x => (tripleProj c Θ (restPoint τ c x)).2 :=
    funext fun x => (congrArg Prod.snd (hΘ.restPoint_mem hc h₁ x).2).symm
  rw [h1]
  exact fun x => contDiff_snd.contMDiff.contMDiffAt.comp x
    ((hΘ.contMDiffAt_tripleProj hc (hΘ.restPoint_mem hc h₁ x).1).comp x
      (hc.contMDiff_restPoint h₁ x))

/-- The fibres are the pairs of conjugate points. -/
theorem rest_eq_iff {x y : Circle × ℂ} : β x = β y ↔ x = y ∨ x = (y.1⁻¹, conj y.2) := by
  obtain ⟨h2, h3⟩ := hΘ.restPoint_mem hc h₁ x
  obtain ⟨h4, h5⟩ := hΘ.restPoint_mem hc h₁ y
  have h6 : β x = β y ↔ tripleProj c Θ (restPoint τ c x) = tripleProj c Θ (restPoint τ c y) := by
    rw [h3, h5, Prod.mk_right_inj]
  have h7 := hc.injective_restPoint h₁
  rw [h6, hΘ.tripleProj_eq_iff hc h2 h4, hc.conjugate_restPoint h₁, h7.eq_iff, h7.eq_iff]

omit h₁ in
theorem surjective_rest (hh : IsSaddleRadius h) : Surjective β := fun q => by
  obtain ⟨p, hp, h1⟩ := hΘ.exists_tripleProj_eq hc hh (τ 2, q)
  have h2 : c.symm (angle p) = τ 2 := congrArg Prod.fst h1
  refine ⟨tube 0 p, (hΘ.eq_of_rest hp (.inl ?_)).symm.trans (congrArg Prod.snd h1)⟩
  rw [h2]
  exact fun h => lt_irrefl _ h.1

theorem rest_mem_longArcs_iff (hh : IsSaddleRadius h) (x : Circle × ℂ) :
    β x ∈ longArcs ↔ (x.1⁻¹, conj x.2) = x := by
  obtain ⟨h2, h3⟩ := hΘ.restPoint_mem hc h₁ x
  have h4 := hΘ.tripleMap_mem_cone_iff h2
  rw [h3, tripleMap_of_le hh h₁ le_rfl, saddleMap_mem_cone_iff hh, hc.conjugate_restPoint h₁] at h4
  exact h4.trans (hc.injective_restPoint h₁).eq_iff

/-- **The square roots** of the matrices are square roots over the picture. -/
theorem isRootAt_rest (hh : IsSaddleRadius h) (h₀ : τ 1 + 1 ≤ τ 0) {x : Circle × ℂ}
    {f : ℂ × EuclideanSpace ℝ (Fin 3) → ℂ} {w : ℝ × ProjectivePlane → ℂ}
    (hw : IsRootAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) coneMap f w
      (Θ (restPoint τ c x))) :
    IsRootAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) β (fun q => f (saddleMap h 2 (0, q)))
      (w ∘ Θ ∘ restPoint τ c) x := by
  have h2 := hΘ.exists_isRootAt hc hh h₁ h₀ (hΘ.restPoint_mem hc h₁ x).1 hw
  have h3 := hc.contMDiff_restPoint h₁
  have h4 := (h3 x).continuousAt
  have h5 := h3.mdifferentiable (by simp) x
  refine ⟨.of_forall (hΘ.contMDiff_rest hc h₁), ?_, ?_, fun v hv hv' =>
    hc.eq_zero_of_mfderiv_restPoint h₁ (h2.eq_zero _ ?_ ?_)⟩
  · filter_upwards [h4.eventually h2.eventually_contMDiffAt] with y hy using hy.comp y (h3 y)
  · filter_upwards [h4.eventually h2.eventually_sq] with y hy
    refine hy.trans (congrArg f ?_)
    rw [(hΘ.restPoint_mem hc h₁ y).2, tripleMap_of_le hh h₁ le_rfl]
  · have h6 := mfderiv_comp x
      (h2.eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp)) h5
    have h7 : tripleProj c Θ ∘ restPoint τ c = fun y => (τ 2, β y) :=
      funext fun y => (hΘ.restPoint_mem hc h₁ y).2
    rw [h7] at h6
    let g (q : EuclideanSpace ℝ (Fin 3)) : ℝ × EuclideanSpace ℝ (Fin 3) := (τ 2, q)
    have h8 := mfderiv_comp (g := g) x
      ((contDiff_const.prodMk contDiff_id).contMDiff.mdifferentiableAt (n := ∞) (by simp))
      ((hΘ.contMDiff_rest hc h₁).mdifferentiable (by simp) x)
    let D := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) g (β x)
    exact (congrArg (fun L => L v) h6).symm.trans ((congrArg (fun L => L v) h8).trans
      ((congrArg D hv).trans (map_zero D)))
  · exact (congrArg (fun L => L v) (mfderiv_comp x
      (h2.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)) h5)).symm.trans hv'

/-- Off the arcs the double cover is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_rest (hh : IsSaddleRadius h) (h₀ : τ 1 + 1 ≤ τ 0) {x : Circle × ℂ}
    (hx : (x.1⁻¹, conj x.2) ≠ x) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ β x := by
  have hp := (hΘ.restPoint_mem hc h₁ x).1
  obtain ⟨w, hw⟩ := exists_isRootAt_of_ne_zero (f := fun _ => 1) (isLocalDiffeomorphAt_coneMap
    (hΘ.pos hp) (by rwa [Ne, hΘ.conjugate_snd_eq_iff hp, hc.conjugate_restPoint h₁,
      (hc.injective_restPoint h₁).eq_iff])) (.of_forall fun _ => contMDiffAt_const) one_ne_zero
  exact (hΘ.isRootAt_rest hc h₁ hh h₀ hw).isLocalDiffeomorphAt_proj
    (by simp [Complex.finrank_real_complex]) mdifferentiableAt_const one_ne_zero

/-- **The orientation** at one point. -/
theorem preservesAt_rest (hh : IsSaddleRadius h) (h₀ : τ 1 + 1 ≤ τ 0) :
    windOrientation.PreservesAt (.euclidean 3) (β ∘ torusWind) (Real.pi / 2, 0) := by
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (β ∘ torusWind) (Real.pi / 2, 0) := by
    refine (isLocalDiffeomorph_torusWind _).comp _ _
      (hΘ.isLocalDiffeomorphAt_rest hc h₁ hh h₀ fun h => ?_)
    have h3 := congrArg (fun x : Circle × ℂ => (x.1 : ℂ).im) h
    simp [torusWind] at h3
    norm_num at h3
  exact hΘ.preservesAt_apply hc h₁ (h2.contMDiffAt.mdifferentiableAt (by simp)) fun v hv =>
    (h2.mfderivToContinuousLinearEquiv (by simp)).injective (hv.trans (map_zero _).symm)

end IsTripleCover

end FurtherProofs.SkeinTriangle
