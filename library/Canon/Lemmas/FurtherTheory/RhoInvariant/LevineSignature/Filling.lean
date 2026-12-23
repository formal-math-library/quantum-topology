/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.MeridianHom
import Canon.Lemmas.TopologicalTheories.Rank.Base.Seam.Setting
import Canon.Lemmas.TopologicalTheories.Rank.Family.Loops
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.FundamentalCycle
import Canon.Lemmas.Knot.HalfSolvable.Exterior
import Canon.Lemmas.Knot.HalfSolvable.Slice.Entry
import Canon.Lemmas.Knot.HalfSolvable.Slice.HandlebodyProd
import Canon.Lemmas.Knot.HalfSolvable.Slice.Model

/-!
# The filling of a zero surgery along a band

The four-ball and the standard solid times the circle, glued along a band about a surface of genus
`g` in the exterior of a zero framed tube, are a four-manifold bounded by the zero surgery.  The
collapse of the circle gives it a cocycle, trivial on the ball, that maps the fundamental group of
the boundary onto the integers.

## Main results

* `FurtherTheory.Rho.exists_bandFilling`: the filling with its cocycle.
-/

open Set Function Metric Topology CategoryTheory AlgebraicTopology
open Knot.CappedTube (Sphere₃)
open Knot.SliceBoundary (arcPoint)
open Surface (StandardCut.carrier)
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open FarTopology FarTopology.Rank FarTopology.Rank.Base
open TopologicalFour.InfiniteRank (pullCochain)
open scoped Manifold

noncomputable section

namespace FurtherTheory.Rho

/-- The winding cocycle pulled back by a constant map to the point `1` is trivial. -/
theorem pullCochain_circleCochain_const (X : Type) [TopologicalSpace X] :
    pullCochain (ContinuousMap.const X (1 : Circle)) circleCochain = fun _ => 1 := by
  have h : collapse (arcPoint 0) = 1 := collapse_arcPoint (by norm_num)
  have h' : ContinuousMap.const X (1 : Circle) =
      collapse.comp (ContinuousMap.const X (arcPoint 0)) := ContinuousMap.ext fun _ => h.symm
  have hc : pullCochain (collapse.comp (ContinuousMap.const X (arcPoint 0))) circleCochain =
      pullCochain (ContinuousMap.const X (arcPoint 0)) collapseCochain := rfl
  rw [h', hc]
  exact funext fun σ =>
    pullCochain_collapseCochain_eq_one (ContinuousMap.const X (arcPoint 0)) fun _ => h

/-- A cocycle maps the fundamental group onto the integers at every point if it does so at one. -/
theorem surjective_cocycleHom {M : Type} [TopologicalSpace M] [PathConnectedSpace M]
    {a : singularCochain M (Multiplicative ℤ) 1} (ha : IsGroupCocycle a) {y : M}
    {c : FundamentalGroup M y} (hc : Linking.cocycleHom ha y c = Multiplicative.ofAdd 1) (x : M) :
    Surjective (Linking.cocycleHom ha x) := fun n => by
  have h := loopValue_mulEquivOfPath ha (PathConnectedSpace.somePath y x) c
  rw [mul_comm, mul_inv_cancel_left, hc] at h
  exact ⟨_ ^ Multiplicative.toAdd n, by rw [map_zpow, h, ← ofAdd_zsmul]; simp⟩

/-- **The filling of a zero surgery along a band.** -/
theorem exists_bandFilling {L : Knot.Link (𝓡 3) Sphere₃ 1} {T : Knot.Tube L} (hT : T.IsZeroFramed)
    {g : ℕ} (β : C(StandardCut.carrier g × ℝ, T.exterior)) (hβ : IsOpenEmbedding β)
    (r : TopManifold.boundary 2 (StandardCut.carrier g) ≃ₜ Circle)
    (hrim : ∀ z s, β (z.1, s) = T.framingTorus (r z, arcPoint s))
    (htor : ∀ q, β q ∈ range T.framingTorus →
      q.1 ∈ TopManifold.boundary 2 (StandardCut.carrier g)) :
    ∃ (W : Type) (_ : TopologicalSpace W) (j : C(Ball₄, W))
      (j₂ : C(Manifold3.smoothHandlebody g × Circle, W)) (i : C(T.ZeroSurgerySpace, W))
      (z : singularChain W 4) (a : singularCochain W (Multiplicative ℤ) 1)
      (ha : IsGroupCocycle a), IsSeamGlued β j j₂ ∧
      CompactSpace W ∧ ConnectedSpace W ∧ IsTopologicalManifold 4 W ∧ IsEmbedding i ∧
      range i = boundary 4 W ∧ IsRelativeFundamentalCycle z ∧
      Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)) ∧
      Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W) ≃ₗ[ℤ] ℤ) ∧
      Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W) ≃ₗ[ℤ] (Fin (2 * g) → ℤ)) ∧
      pullCochain j a = (fun _ => 1) ∧
      pullCochain j₂ a = pullCochain ContinuousMap.snd collapseCochain ∧
      ∀ x, Surjective (Linking.cocycleHom (Rho.isGroupCocycle_pullCochain ha i) x) := by
  obtain ⟨W, _, j, j₂, hj, hglue, hmeet, ⟨hWc, hWman, hWconn, hWor⟩, hH1, hH2, i, hi, hrange,
    hisur⟩ := Knot.HalfSolvable.exists_model
      (Surface.StandardSolid.nonempty_orientation_prodCircle g) β hβ r hrim htor
  have hbij := Knot.HalfSolvable.bijective_zeroSurgery_of_surjective hT i hH1 hisur
  obtain ⟨z, hz⟩ := exists_isRelativeFundamentalCycle hWman hWor.some
  have := hWman.locallyPathConnectedSpace
  have := hWman.t2Space
  have : PathConnectedSpace W := pathConnectedSpace_iff_connectedSpace.2 hWconn
  have : PathConnectedSpace T.ZeroSurgerySpace :=
    Knot.HalfSolvable.pathConnectedSpace_zeroSurgerySpace T
  have h := IsSeamGlued.of_model hβ r hrim htor hj hglue hmeet
  obtain ⟨p, hpj, hpj₂⟩ := exists_collapseMap h collapse fun t ht => collapse_arcPoint (abs_le.2 ht)
  have := (Surface.StandardCut.isOfType_carrier g).connectedSpace
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (StandardCut.carrier g))
  let c : C(Circle, W) := j₂.comp
    ((ContinuousMap.const Circle
      ⟨x₀.1, Surface.StandardSolid.standard_subset_solid g x₀.2.1⟩).prodMk (ContinuousMap.id _))
  obtain ⟨μ, ψ, -, hψ, ha, hind⟩ := exists_meridianHom i hbij hH1 p c
    (ContinuousMap.ext fun w => hpj₂ _)
  refine ⟨W, _, j, j₂, i, z, pullCochain p circleCochain, ha, h, hWc, hWconn, hWman, hi, hrange, hz,
    hbij, hH1, hH2, ?_, ?_, fun x => surjective_cocycleHom _ (y := μ 1) (c := loopClass μ) ?_ x⟩
  · show pullCochain (p.comp j) circleCochain = _
    rw [show p.comp j = ContinuousMap.const _ 1 from ContinuousMap.ext hpj]
    exact pullCochain_circleCochain_const _
  · show pullCochain (p.comp j₂) circleCochain = _
    rw [show p.comp j₂ = collapse.comp ContinuousMap.snd from ContinuousMap.ext hpj₂]
    rfl
  · exact (loopValue_pullCochain ha i (μ 1) _).trans
      ((DFunLike.congr_fun (loopValue_eq_of_inducesHom ha hind) _).trans hψ)

end FurtherTheory.Rho
