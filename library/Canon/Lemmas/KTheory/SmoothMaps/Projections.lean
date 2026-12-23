/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SmoothMaps.Bundles
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Projections to vector bundles in an inner product space

## Main results

* `KTheory.EquivariantVectorBundle.exists_continuous_projection`: the orthogonal projection to the
  fibres depends continuously on the point.
* `KTheory.EquivariantVectorBundle.exists_projection`: it is equivariant.
-/

noncomputable section

open Bundle Module Set Topology
open scoped InnerProductSpace

namespace KTheory

section least

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The composite of the adjoint of an injective linear map with the map is invertible. -/
theorem isUnit_adjoint_comp {M : U →L[ℝ] W} (hM : Function.Injective M) :
    IsUnit (M.adjoint.comp M) := by
  have : CompleteSpace U := FiniteDimensional.complete ℝ U
  have h : Function.Injective (M.adjoint.comp M) := (injective_iff_map_eq_zero _).2 fun u hu => by
    refine (injective_iff_map_eq_zero _).1 hM u (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact (congrArg _ hu).trans (inner_zero_right _)
  exact ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.2
    ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 h))

end least

namespace EquivariantVectorBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (E E' : EquivariantVectorBundle G X)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {D : ∀ x, E.Fibre x →ₗ[ℝ] W}

/-- **Orthogonal projections to the fibres** of a vector bundle in an inner product space depend
continuously on the point. -/
theorem exists_continuous_projection (hD : Continuous fun v : E.Total => D v.1 v.2)
    (hi : ∀ x, Function.Injective (D x)) :
    ∃ P : ∀ x, W → E.Fibre x, Continuous (fun q : X × W => (⟨q.1, P q.1 q.2⟩ : E.Total)) ∧
      ∀ x w v, ⟪w - D x (P x w), D x v⟫_ℝ = 0 := by
  have hex (x : X) (w : W) : ∃ u, ∀ v, ⟪w - D x u, D x v⟫_ℝ = 0 := by
    have := E.finiteDimensional_fibre x
    have : FiniteDimensional ℝ (LinearMap.range (D x)) := inferInstance
    obtain ⟨u, hu⟩ := ((LinearMap.range (D x)).orthogonalProjectionOnto w).2
    refine ⟨u, fun v => ?_⟩
    rw [hu]
    exact Submodule.starProjection_inner_eq_zero w (D x v) ⟨v, rfl⟩
  choose P hP using hex
  refine ⟨P, continuous_iff_continuousAt.2 fun ⟨x, w⟩ => ?_, hP⟩
  obtain ⟨n, c, hx⟩ := E.exists_coordinates x
  let i : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let M (y : X) : EuclideanSpace ℝ (Fin n) →L[ℝ] W :=
    (D y ∘ₗ c.vec y ∘ₗ i.toLinearMap).toContinuousLinearMap
  have hM : ContinuousOn M c.baseSet := continuousOn_clm_apply.2 fun u =>
    hD.comp_continuousOn (c.continuousOn_vec.comp (f := fun y => (y, i u)) (by fun_prop)
      fun y hy => ⟨hy, trivial⟩)
  have hu (y) (hy : y ∈ c.baseSet) : IsUnit ((M y).adjoint.comp (M y)) :=
    isUnit_adjoint_comp fun u v h => i.injective
      ((c.coord_vec y hy (i u)).symm.trans ((congrArg _ (hi y h)).trans (c.coord_vec y hy (i v))))
  let Q (q : X × W) : EuclideanSpace ℝ (Fin n) :=
    Ring.inverse ((M q.1).adjoint.comp (M q.1)) ((M q.1).adjoint q.2)
  have hQ (q : X × W) (hq : q.1 ∈ c.baseSet) : c.vec q.1 (i (Q q)) = P q.1 q.2 := by
    obtain ⟨y, w⟩ := q
    have h1 : (M y).adjoint (M y (Q (y, w))) = (M y).adjoint w :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu y hq)) ((M y).adjoint w)
    have h2 (v) : ⟪w - M y (Q (y, w)), D y v⟫_ℝ = 0 := by
      have h3 : D y v = M y (i.symm (c.coord y v)) := congrArg (D y)
        ((c.vec_coord y hq v).symm.trans (congrArg _ (i.apply_symm_apply _).symm))
      rw [h3, ← ContinuousLinearMap.adjoint_inner_left, map_sub, h1, sub_self, inner_zero_left]
    refine hi y (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_))
    have h4 := sub_eq_zero.2 ((hP y w (c.vec y (i (Q (y, w))) - P y w)).trans
      (h2 (c.vec y (i (Q (y, w))) - P y w)).symm)
    rw [← inner_sub_left, sub_sub_sub_cancel_left, map_sub] at h4
    exact h4
  have hQc : ContinuousAt Q (x, w) := by
    have h1 : ContinuousAt (fun q : X × W => M q.1) (x, w) :=
      ContinuousAt.comp (g := M) (hM.continuousAt (c.isOpen_baseSet.mem_nhds hx)) continuousAt_fst
    have h2 : ContinuousAt (fun q : X × W => (M q.1).adjoint) (x, w) :=
      ContinuousLinearMap.adjoint.continuous.continuousAt.comp h1
    obtain ⟨u, hux⟩ := hu x hx
    exact (ContinuousAt.comp (g := Ring.inverse) (hux ▸ NormedRing.inverse_continuousAt u)
      (h2.clm_comp h1)).clm_apply (h2.clm_apply continuousAt_snd)
  have h := (c.continuousOn_vec.continuousAt
    ((c.isOpen_baseSet.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)).comp (x := (x, w))
      (f := fun q => (q.1, i (Q q))) (continuousAt_fst.prodMk (i.continuous.continuousAt.comp hQc))
  refine h.congr ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds (c.isOpen_baseSet.mem_nhds hx)] with q hq
  exact congrArg (TotalSpace.mk q.1) (hQ q hq)

/-- **The equivariant projection** to a vector bundle in a space with an isometric action. -/
theorem exists_projection [MulAction G W] (D : EquivariantMap G E.Total W)
    (hl : ∀ x, ∃ L : E.Fibre x →ₗ[ℝ] W, ∀ v, D.1 ⟨x, v⟩ = L v)
    (hi : ∀ v w : E.Total, v.1 = w.1 → D.1 v = D.1 w → v = w)
    (hW : ∀ (g : G) (v w : W), g • (v - w) = g • v - g • w ∧ ⟪g • v, g • w⟫_ℝ = ⟪v, w⟫_ℝ) :
    ∃ P : EquivariantMap G (X × W) E.Total, (∀ q, (P.1 q).1 = q.1) ∧
      ∀ q (v : E.Total), v.1 = q.1 → ⟪q.2 - D.1 (P.1 q), D.1 v⟫_ℝ = 0 := by
  choose L hL using hl
  obtain ⟨P, hP, h⟩ := E.exists_continuous_projection (D := L)
    (D.1.continuous.congr fun v => hL v.1 v.2) fun x v w hvw =>
      TotalSpace.mk_injective (F := ℝ) x (hi _ _ rfl ((hL x v).trans (hvw.trans (hL x w).symm)))
  have h' (q : X × W) (v : E.Total) (hv : v.1 = q.1) :
      ⟪q.2 - D.1 ⟨q.1, P q.1 q.2⟩, D.1 v⟫_ℝ = 0 := by
    obtain ⟨x, v⟩ := v
    obtain rfl : x = q.1 := hv
    rw [hL, hL]
    exact h q.1 q.2 v
  have hu (q : X × W) (u : E.Total) (hu : u.1 = q.1)
      (h : ∀ v : E.Total, v.1 = q.1 → ⟪q.2 - D.1 u, D.1 v⟫_ℝ = 0) : ⟨q.1, P q.1 q.2⟩ = u := by
    have h1 (v : E.Total) (hv : v.1 = q.1) : ⟪D.1 ⟨q.1, P q.1 q.2⟩ - D.1 u, D.1 v⟫_ℝ = 0 := by
      rw [← sub_sub_sub_cancel_left _ _ q.2, inner_sub_left, h v hv, h' q v hv, sub_zero]
    refine hi _ _ hu.symm (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_))
    rw [inner_sub_right, h1 _ rfl, h1 u hu, sub_zero]
  refine ⟨⟨⟨_, hP⟩, fun g q => hu (g • q) _ (E.proj_smul g _) fun v hv => ?_⟩, fun q => rfl, h'⟩
  rw [← smul_inv_smul g v, D.2, D.2]
  change ⟪g • q.2 - _, _⟫_ℝ = 0
  rw [← (hW g _ _).1, (hW g _ _).2]
  exact h' q _ ((E.proj_smul g⁻¹ v).trans ((congrArg (g⁻¹ • ·) hv).trans (inv_smul_smul g _)))

end EquivariantVectorBundle

end KTheory
