/-
A parametrised level of a cut carried by the flow.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.LevelProjection

/-!
# The level of a cut along the orbits

A parametrised level of a cut, carried by the flow, is an injective local diffeomorphism of the
product with the time.

## Main definitions

* `HandleCalculus.IsCutParam X φ h j`: `j` parametrises the level of the cut `h` of the field `X`.

## Main results

* `HandleCalculus.IsCutParam.isLocalDiffeomorph_flow`, `HandleCalculus.IsCutParam.injective_flow`.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- The map `j` parametrises the level of the cut `h` of the field `X` with the flow `φ`. -/
structure IsCutParam (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (h : M → ℝ) (j : N → M) :
    Prop where
  /-- The flow is that of the field. -/
  isFlow : IsFlowOf φ X
  /-- The cut is crossed upwards. -/
  isFlowCut : IsFlowCut X h
  /-- The parametrisation is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 4) ∞ j
  /-- The parametrisation is injective. -/
  injective : Injective j
  /-- The differential is injective. -/
  injective_mfderiv : ∀ y, Injective (mfderiv (𝓡 3) (𝓡 4) j y)
  /-- The image is the level. -/
  range_eq : range j = {x | h x = 0}

variable {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ} {j : N → M}

namespace IsCutParam

omit [IsManifold (𝓡 3) ∞ N] in
/-- The values lie in the level. -/
theorem apply_eq (H : IsCutParam X φ h j) (y : N) : h (j y) = 0 :=
  H.range_eq.subset (mem_range_self y)

omit [IsManifold (𝓡 3) ∞ N] in
/-- The level along the orbits is smooth. -/
theorem contMDiff_flow (H : IsCutParam X φ h j) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ fun p : N × ℝ => φ p.2 (j p.1) :=
  H.isFlow.contMDiff.comp (contMDiff_snd.prodMk (H.contMDiff.comp contMDiff_fst))

omit [IsManifold (𝓡 3) ∞ N] in
/-- Different points of the level lie on different orbits. -/
theorem injective_flow (H : IsCutParam X φ h j) :
    Injective fun p : N × ℝ => φ p.2 (j p.1) := by
  rintro ⟨y, s⟩ ⟨z, t⟩ (e : φ s (j y) = φ t (j z))
  have e' : φ (s - t) (j y) = j z := by
    rw [sub_eq_add_neg, add_comm, H.isFlow.map_add, e, H.isFlow.neg_apply]
  have hst : s - t = 0 :=
    H.isFlowCut.eq_of_zero H.isFlow (x := j y) (by rw [e', H.apply_eq])
      (by rw [H.isFlow.map_zero, H.apply_eq])
  rw [hst, H.isFlow.map_zero] at e'
  exact Prod.ext (H.injective e') (sub_eq_zero.1 hst)

/-- The level along the orbits is a local diffeomorphism. -/
theorem isLocalDiffeomorph_flow (H : IsCutParam X φ h j) :
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ fun p : N × ℝ => φ p.2 (j p.1) := by
  rintro ⟨y, t⟩
  set G : ℝ × N → M := fun z => φ z.1 (j z.2)
  have h0 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ G (0, y) := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem
      (H.isFlow.contMDiff.comp (contMDiff_fst.prodMk (H.contMDiff.comp contMDiff_snd))).contMDiffOn
      ?_
    set D := differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) G (0, y)
    have hinj : Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
      obtain ⟨a, w⟩ := v
      rw [differential_flowSection H.isFlow (H.contMDiff y)] at hv
      have hc : differential (𝓡 3) 𝓘(ℝ, ℝ) (h ∘ j) y = 0 := by
        rw [show h ∘ j = fun _ => (0 : ℝ) from funext H.apply_eq]
        exact mfderiv_const
      rw [differential_comp (H.isFlowCut.contMDiff.mdifferentiable (by simp) _)
        (H.contMDiff.mdifferentiable (by simp) y)] at hc
      have hpos := H.isFlowCut.pos (j y) (H.apply_eq y)
      have hchain : differential (𝓡 4) 𝓘(ℝ, ℝ) h (j y) (differential (𝓡 3) (𝓡 4) j y w) = 0 :=
        DFunLike.congr_fun hc w
      have := congrArg (differential (𝓡 4) 𝓘(ℝ, ℝ) h (j y)) hv
      rw [map_add, map_smul, map_zero, hchain, add_zero, smul_eq_mul, mul_eq_zero] at this
      obtain rfl := this.resolve_right hpos.ne'
      rw [zero_smul, zero_add] at hv
      exact Prod.ext rfl ((injective_iff_map_eq_zero _).1 (H.injective_mfderiv y) w hv)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp)).1 hinj⟩
  let e : (N × ℝ) ≃ₘ⟮(𝓡 3).prod 𝓘(ℝ), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × N) :=
    { toFun := fun z => (z.2 - t, z.1)
      invFun := fun z => (z.2, z.1 + t)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      contMDiff_toFun := (contMDiff_snd.sub contMDiff_const).prodMk contMDiff_fst
      contMDiff_invFun := contMDiff_snd.prodMk (contMDiff_fst.add contMDiff_const) }
  have h0' : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ G (e (y, t)) := by
    show IsLocalDiffeomorphAt _ _ ∞ G (t - t, y)
    rwa [sub_self]
  refine (((e.isLocalDiffeomorph (y, t)).comp (K := 𝓡 4) (P := M) h0').comp (K := 𝓡 4) (P := M)
    (H.isFlow.isLocalDiffeomorph_time t _)).congr_of_eventuallyEq (.of_forall fun z => ?_)
  show φ z.2 (j z.1) = φ t (φ (z.2 - t) (j z.1))
  rw [← H.isFlow.map_add, add_sub_cancel]

omit [IsManifold (𝓡 3) ∞ N] in
/-- The points of the level are crossed, at the points themselves. -/
theorem crossPoint_flow (H : IsCutParam X φ h j) (y : N) (t : ℝ) :
    φ t (j y) ∈ IsFlowCut.crossed φ h ∧ Cerf.crossPoint φ h (φ t (j y)) = j y :=
  Cerf.crossPoint_eq_of_flow_eq H.isFlowCut H.isFlow (t := -t)
    (by rw [H.isFlow.neg_apply]) (H.apply_eq y)

end IsCutParam

end HandleCalculus

end
