/-
The neck round the slice with a handle.
-/
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Surface

/-!
# The neck round the slice with a handle

The slice with a handle has an orientation and a neck in the cylinder along which the height grows.

## Main results

* `FurtherProofs.InstantonKnot.Handle.Ball.exists_neck`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle.Ball

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **The neck round the slice with a handle.** -/
theorem exists_neck (e : Ball Y) (oL : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ)
    (oY : Manifold.Orientation (𝓡 3) Y) :
    ∃ (oK : Manifold.Orientation (𝓡 3) e.slice)
      (c : PartialDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × e.slice) (ℝ × Y) ∞)
      (δ : ℝ), 0 < δ ∧ δ < 1 / 2 ∧ c.source = Ioo (-1) 1 ×ˢ univ ∧
        c.target = {z | |e.height z| < δ} ∧ (∀ y, c (0, y) = y) ∧
        (∀ q ∈ c.source, e.height (c q) = δ * q.1 ∧ (oL.prod oK).PreservesAt (oL.prod oY) c q) ∧
          ∀ y : e.slice, y.1.2 ∉ e.core → oK.PreservesAt oY (fun y => y.1.2) y := by
  have : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 (ℝ × Y) := .of_le (n := ∞) (by simp)
  have : LocallyConnectedSpace e.slice :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) e.slice
  obtain ⟨δ, T, hδ, hδ', -, hT0, hTd, hTi, hTim, hTf⟩ := e.isRegularZeroSet.exists_tube
    (δ₀ := 1 / 2) (by norm_num) (by simpa using e.isCompact_abs_height_le)
    fun _ _ => BoundarylessManifold.isInteriorPoint
  let T' : (Fin 1 → ℝ) × e.slice → ℝ × Y := T
  have hT' : ∀ q, (∀ l, |q.1 l| < δ) → IsLocalDiffeomorphAt (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3))
      (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ T' q := hTd
  let L : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.smulLeft (Units.mk0 δ hδ.ne')).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  let Φ : (ℝ × e.slice) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3)⟯
      ((Fin 1 → ℝ) × e.slice) := L.toDiffeomorph.prodCongr (Diffeomorph.refl _ _ _)
  obtain ⟨w, hw, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) oL L.toDiffeomorph
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_preservesAt_cube_prod (oL.prod oY) w hδ hT'
  have hΦ (q : ℝ × e.slice) : (oL.prod R).PreservesAt (w.prod R) Φ q :=
    (hw q.1).prodMap (Manifold.Orientation.preservesAt_id R q.2)
      ((L.toDiffeomorph.mdifferentiable (by simp)) q.1) mdifferentiableAt_id
  have hcube (q : ℝ × e.slice) : q ∈ Ioo (-1 : ℝ) 1 ×ˢ univ ↔ ∀ l, |(Φ q).1 l| < δ := by
    refine (and_iff_left (mem_univ _)).trans (abs_lt.symm.trans (Iff.trans ?_
      Fin.forall_fin_one.symm))
    rw [show (Φ q).1 0 = δ * q.1 from rfl, abs_mul, abs_of_pos hδ, mul_lt_iff_lt_one_right hδ]
  obtain ⟨c, hc, hc', hcT⟩ := Manifold.exists_partialDiffeomorph_of_injOn
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (n := ∞) (f := T' ∘ Φ)
    (U := Ioo (-1 : ℝ) 1 ×ˢ univ) (fun q hq => (Φ.isLocalDiffeomorph q).comp _ _
      (hT' _ ((hcube q).1 hq))) (fun q hq q' hq' h => Φ.injective
        (hTi ((hcube q).1 hq) ((hcube q').1 hq') h)) (isOpen_Ioo.prod isOpen_univ)
  have hc0 (y : e.slice) : c (0, y) = y := by
    have h0 : Φ (0, y) = (0, y) := Prod.ext (map_zero L) rfl
    exact (congrFun hcT _).trans ((congrArg T h0).trans (hT0 y))
  have hcq : ∀ q ∈ c.source,
      e.height (c q) = δ * q.1 ∧ (oL.prod R).PreservesAt (oL.prod oY) c q := fun q hq => by
    have hq' := (hcube q).1 (hc ▸ hq)
    rw [hcT]
    exact ⟨hTf _ hq' 0, (hR _ hq').comp (hΦ q) ((hT' _ hq').mdifferentiableAt (by simp))
      ((Φ.mdifferentiable (by simp)) q)⟩
  refine ⟨R, c, δ, hδ, hδ', hc, ?_, hc0, hcq, fun y hy => ?_⟩
  · rw [hc', image_comp, show Ioo (-1 : ℝ) 1 ×ˢ univ = Φ ⁻¹' {q | ∀ l, |q.1 l| < δ} from
      Set.ext hcube, image_preimage_eq (f := Φ) _ Φ.surjective]
    exact hTim.trans (by simp)
  · have hy0 : ((0 : ℝ), y) ∈ c.source := hc ▸ ⟨by norm_num, mem_univ _⟩
    have hd := c.mdifferentiableAt (by simp) hy0
    refine (preservesAt_of_cylinder hδ ?_ hd (hcq _ hy0).2).congr_of_eventuallyEq
      (.of_forall fun y => congrArg Prod.snd (hc0 y))
    have hO : {z : ℝ × Y | z.1 < 1 / 4 ∧ z.2 ∉ e.core} ∈ 𝓝 (c (0, y)) := by
      rw [hc0]
      refine ((isOpen_lt continuous_fst continuous_const).inter
        (e.isCompact_core.isClosed.isOpen_compl.preimage continuous_snd)).mem_nhds ⟨?_, hy⟩
      rw [mem_ofPred, (mem_slice_iff_of_notMem_core hy).1 y.2]
      norm_num
    filter_upwards [c.open_source.mem_nhds hy0, hd.continuousAt.preimage_mem_nhds hO] with q hq hq'
    rw [← (hcq q hq).1, height_of_notMem_core hq'.2, ramp_of_le hq'.1.le]

end FurtherProofs.InstantonKnot.Handle.Ball

end
