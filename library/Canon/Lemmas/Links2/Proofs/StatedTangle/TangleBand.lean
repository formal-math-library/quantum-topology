/-
Framed curves that form a tangle, and bands that present a tangle.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.ToBands
import Canon.Published2.SurfaceTangle

/-!
# Framed curves and bands of a tangle

Smooth framed curves in `F × (0, 1)`, closed ones and arcs that enter the surface transversally with
vertical framing, form a tangle exactly when bands that present a tangle of the surface run along
them.

## Main results

* `Published2.Links.StatedTangle.isTangleBand_iff_exists_isPresentation`
-/

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- A vector that follows a band is not tangent to its core line. -/
theorem Follows.linearIndependent {p : FramedPoint F} {z : F × ℝ} {u v : Vec3}
    (h : Follows p z u v) (hu : u ≠ 0) : LinearIndependent ℝ ![u, p.vector] := by
  rw [LinearIndependent.pair_iff' hu]
  intro x hx
  exact lt_irrefl 0 (h.2 x 0 (by rw [← hx, zero_smul, add_zero]))

/-- **Framed curves form a tangle exactly when bands of a tangle of the surface run along them**,
among smooth framed curves of heights in `(0, 1)` whose arcs enter the surface transversally, with
vertical framing at their ends. -/
theorem isTangleBand_iff_exists_isPresentation [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]
    (o : ManifoldOrientation (𝓡∂ 2) F) {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} :
    IsTangleBand loop arc ↔
      (∀ i, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (loop i) ∧ Periodic (loop i) 1 ∧
        ∀ t, (loop i t).height ∈ Ioo (0 : ℝ) 1) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc j) (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (arc j t).height ∈ Ioo (0 : ℝ) 1) ∧
        ∀ b, (arcVelocity (fun u => (arc j u).proj) (endTime b)).1 0 ≠ 0 ∧
          ∃ r > (0 : ℝ), (arc j (endTime b)).vector = (0, r)) ∧
      ∃ (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ),
        SurfaceTangle.IsPresentation (𝓡∂ 2) c a ∧
        (∀ i t, Follows (loop i t) (c i (t, 0)) (loopVel (c i) (t, 0)) (loopAcross (c i) (t, 0))) ∧
        ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
          Follows (arc j t) (a j (t, 0)) (bandVel (a j) (t, 0)) (bandAcross (a j) (t, 0)) := by
  constructor
  · intro h
    obtain ⟨T, c, a, hp, -, hl, ha⟩ := exists_isBandsOf o ⟨⟨n, m, loop, arc, h⟩, fun _ => 1⟩
    exact ⟨fun i => ⟨h.loops.smooth i, h.loops.periodic i, h.loop_height i⟩,
      fun j => ⟨h.smooth j, h.arc_height j, fun b => ⟨h.transverse j b, h.vertical j b⟩⟩,
      c, a, hp, hl, ha⟩
  · rintro ⟨hl, ha, c, a, hp, hfl, hfa⟩
    have hg := hp.isTangleGerm_clampArc
    have hproj : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = (arcCurve (clampArc a j) t).proj :=
      fun j t ht => (hfa j t ht).1.trans (clampArc_zero a j t).symm
    have hvel : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun u => (arc j u).proj) t =
        bandVel (clampArc a j) (t, 0) := fun j t ht => by
      rw [← arcVelocity_core (contMDiffOn_bandRect hg j) ht, arcVelocity, arcVelocity,
        mfderivWithin_congr (hproj j) (hproj j _ ht)]
      rfl
    have ht := isTallTangle_core hg fun j b =>
      hvel j _ (endTime_mem_Icc b) ▸ ((ha j).2.2 b).1
    have hc := ht.isMarkedCurves
    have h0 : ∀ i t, (loop i t).proj = (loopCurve (c i) t).proj := fun i t => (hfl i t).1
    refine ⟨⟨fun i => (hl i).1, fun i => (hl i).2.1, fun i j s t e => ?_, fun i t => ?_⟩,
      fun j => (ha j).1, fun i j s hs t ht e => ?_, fun i j s t ht => ?_, fun i => (hl i).2.2,
      fun j => (ha j).2.1, fun i t => ?_, fun j t ht => ?_, fun j b => ?_,
      fun j b => ((ha j).2.2 b).1, fun j t ht => ?_, fun j b => ((ha j).2.2 b).2,
      fun p q hpq hs => ?_⟩
    · rw [h0, h0] at e
      exact hc.loops.injective i j s t e
    · have e : (curveVelocity thickeningModel (fun u => (loop i u).proj) t : Vec3) =
          loopVel (c i) (t, 0) := by
        rw [show (fun u => (loop i u).proj) = fun u => c i (u, 0) from funext fun u => (hfl i u).1]
        exact curveVelocity_core (hp.1.1.1 i) t
      have hv := (hc.loops.independent i t).ne_zero 0
      exact e ▸ (hfl i t).linearIndependent fun h =>
        hv ((curveVelocity_core (hp.1.1.1 i) t).trans h)
    · rw [hproj i s hs, hproj j t ht] at e
      exact hc.injective i j s hs t ht e
    · rw [h0, hproj j t ht]
      exact hc.disjoint i j s t ht
    · rw [h0]
      exact hc.loop_interior i t
    · rw [hproj j t (Ioo_subset_Icc_self ht)]
      exact hc.arc_interior j t ht
    · rw [hproj j _ (endTime_mem_Icc b)]
      exact hc.end_boundary j b
    · have e : bandVel (clampArc a j) (t, 0) = bandVel (a j) (t, 0) :=
        DFunLike.congr_fun (mfderivWithin_clampArc a j t) ((1 : ℝ), (0 : ℝ))
      have hv := (hc.independent j t ht).ne_zero 0
      exact (hvel j t ht).trans e ▸ (hfa j t ht).linearIndependent fun h =>
        hv ((arcVelocity_core (contMDiffOn_bandRect hg j) ht).trans (e.trans h))
    · rw [hproj p.1 _ (endTime_mem_Icc p.2), hproj q.1 _ (endTime_mem_Icc q.2)] at hs
      rw [FramedPoint.height, FramedPoint.height, hproj p.1 _ (endTime_mem_Icc p.2),
        hproj q.1 _ (endTime_mem_Icc q.2)]
      exact ht.heights_ne p q hpq hs

end Published2.Links.StatedTangle
