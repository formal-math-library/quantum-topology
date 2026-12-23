/-
The layer of loops in the closed manifold of a knot.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.End.TorusSide

/-!
# The layer of loops

The torus part of the closed manifold of a knot contains the product of the meridian and a
rectangle.  It is the image of a map which is periodic in the direction of the meridian, and a local
diffeomorphism over the interior of the rectangle.

## Main definitions and results

* `FurtherProofs.PropertyP.layerPoint`: the map.
* `FurtherProofs.PropertyP.isLayer_layerPoint`: it is a layer of loops.
* `FurtherProofs.PropertyP.exists_layerFrame`: a frame of the closed manifold which consists of
  the coordinate fields near the loop in the middle.
-/

open Set Filter Topology Real GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

variable {T} in
/-- The torus part is embedded. -/
theorem eq_of_side_eq {y y' : T3} (hy : y ∈ piece) (hy' : y' ∈ piece) (h : side T y = side T y') :
    y = y' := by
  rw [side_of_mem T hy, side_of_mem T hy'] at h
  exact congrArg Subtype.val ((gluing T).inr_injective h)

/-- The coordinates of the torus on the layer. -/
def layerCoord (t : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t.1 / (2 * π), (2 - Real.cos (π * t.2 0)) / 4, t.2 1]

/-- The point of the layer on the loop `w` at the time `p`. -/
def layerPoint (t : ℝ × EuclideanSpace ℝ (Fin 2)) : Closed T :=
  side T (squareInTorus (Circle.exp t.1) ⟨2 - Real.cos (π * t.2 0), 2 * t.2 1⟩)

/-- The coordinates give the points of the torus. -/
theorem proj_layerCoord (t : ℝ × EuclideanSpace ℝ (Fin 2)) :
    Manifold.FlatTorus.proj (layerCoord t) =
      squareInTorus (Circle.exp t.1) ⟨2 - Real.cos (π * t.2 0), 2 * t.2 1⟩ := by
  refine Manifold.FlatTorus.piCircle.injective (funext fun i => ?_)
  refine (Manifold.FlatTorus.piCircle_proj _ i).trans ?_
  have hpi := Real.pi_ne_zero
  fin_cases i
  · refine Eq.trans (congrArg Circle.exp ?_) (torusCoord_zero _ _ _).symm
    show 2 * π * (t.1 / (2 * π)) = t.1
    field_simp
  · refine Eq.trans (congrArg Circle.exp ?_) (torusCoord_one _ _ _).symm
    show 2 * π * ((2 - Real.cos (π * t.2 0)) / 4) = π / 2 * (2 - Real.cos (π * t.2 0))
    ring
  · refine Eq.trans (congrArg Circle.exp ?_) (torusCoord_two _ _ _).symm
    show 2 * π * t.2 1 = π * (2 * t.2 1)
    ring

/-- The coordinates are smooth. -/
theorem contDiff_layerCoord : ContDiff ℝ ∞ layerCoord := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_fst.div_const _
  · show ContDiff ℝ ∞ fun t : ℝ × EuclideanSpace ℝ (Fin 2) => (2 - Real.cos (π * t.2 0)) / 4
    fun_prop
  · show ContDiff ℝ ∞ fun t : ℝ × EuclideanSpace ℝ (Fin 2) => t.2 1
    fun_prop

/-- Over the interior of the rectangle they are coordinates. -/
theorem isLocalDiffeomorphAt_layerCoord {t : ℝ × EuclideanSpace ℝ (Fin 2)} (ht : t.2 0 ∈ Ioo 0 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ layerCoord t := by
  have hpi := Real.pi_pos
  set c := π * Real.sin (π * t.2 0) / 4 with hc
  have hc0 : c ≠ 0 := (div_pos (mul_pos hpi (Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi ht.1)
    (by nlinarith [ht.2]))) (by norm_num)).ne'
  let P := ℝ × EuclideanSpace ℝ (Fin 2)
  let w : Fin 2 → P →L[ℝ] ℝ := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
  let L : P →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![(2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ _, c • w 0, w 1])
  have hL : HasFDerivAt layerCoord L t := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp t (hasFDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · exact ((hasFDerivAt_fst (𝕜 := ℝ)).const_mul (2 * π)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun t => div_eq_inv_mul _ _)
    · have h1 : HasDerivAt (fun r => (2 - Real.cos (π * r)) / 4) c (t.2 0) := by
        refine ((((hasDerivAt_id (t.2 0)).const_mul π).cos.const_sub 2).div_const 4).congr_deriv ?_
        simp only [hc, id]
        ring
      exact h1.comp_hasFDerivAt t (w 0).hasFDerivAt
    · exact (w 1).hasFDerivAt
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective (Eventually.of_forall fun _ =>
    contDiff_layerCoord.contDiffAt) hL ⟨fun v v' h => ?_, fun y => ?_⟩
  · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
    refine Prod.ext (mul_left_cancel₀ (inv_ne_zero (mul_ne_zero two_ne_zero hpi.ne')) h0) ?_
    ext i
    fin_cases i
    exacts [mul_left_cancel₀ hc0 h1, h2]
  · refine ⟨(2 * π * y 0, !₂[y 1 / c, y 2]), ?_⟩
    ext i
    fin_cases i
    exacts [inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero hpi.ne') _, mul_div_cancel₀ _ hc0, rfl]

/-- The layer lies in the torus part. -/
theorem squareInTorus_layer_mem_piece (p : Circle) (r s : ℝ) :
    squareInTorus p ⟨2 - Real.cos (π * r), s⟩ ∈ piece := by
  have h1 := Real.cos_le_one (π * r)
  have h2 := Real.neg_one_le_cos (π * r)
  refine squareInTorus_mem_piece_of_re _ (Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_) <;>
    nlinarith [Real.pi_pos]

/-- The layer is smooth. -/
theorem contMDiff_layerPoint :
    ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (layerPoint T) := by
  refine contMDiff_side T ?_ fun t => squareInTorus_layer_mem_piece _ _ _
  simp only [← proj_layerCoord]
  exact (Manifold.FlatTorus.contMDiff_proj ∞).comp contDiff_layerCoord.contMDiff

/-- Over the interior of the rectangle it is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_layerPoint {t : ℝ × EuclideanSpace ℝ (Fin 2)} (ht : t.2 0 ∈ Ioo 0 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (layerPoint T) t := by
  let g : ℝ × EuclideanSpace ℝ (Fin 2) → piece := fun t =>
    ⟨_, squareInTorus_layer_mem_piece (Circle.exp t.1) (t.2 0) (2 * t.2 1)⟩
  have hg : Subtype.val ∘ g = Manifold.FlatTorus.proj ∘ layerCoord :=
    funext fun t => (proj_layerCoord t).symm
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ g t := by
    refine IsLocalDiffeomorphAt.of_comp_left (I₃ := 𝓡 3) (q := Subtype.val) ?_ ?_ ?_
    · refine (Topology.IsInducing.subtypeVal.continuous_iff.2 ?_).continuousAt
      exact hg ▸ Manifold.FlatTorus.continuous_proj.comp contDiff_layerCoord.continuous
    · exact Manifold.isLocalDiffeomorph_subtype_val piece (g t)
    · rw [hg]
      exact IsLocalDiffeomorphAt.comp (𝓡 3) _ (isLocalDiffeomorphAt_layerCoord ht)
        (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ _)
  have h2 : layerPoint T = (gluing T).inr ∘ g := funext fun t => side_of_mem T _
  rw [h2]
  exact IsLocalDiffeomorphAt.comp (𝓡 3) _ h1
    ((gluing T).isLocalDiffeomorphAt_inr (isSmooth_gluing T) (g t))

/-- **The points of the layer with the same image.** -/
theorem eq_of_layerPoint_eq {t t' : ℝ × EuclideanSpace ℝ (Fin 2)} (ht : t.2 0 ∈ Icc 0 1)
    (ht' : t'.2 0 ∈ Icc 0 1) (h : t.2 1 ∈ Icc (-(1 / 2)) (1 / 2))
    (h' : t'.2 1 ∈ Ioo (-(1 / 2)) (1 / 2)) (he : layerPoint T t = layerPoint T t') :
    t.2 = t'.2 ∧ ∃ m : ℤ, t.1 = t'.1 + m * (2 * π) := by
  have h1 := eq_of_side_eq (squareInTorus_layer_mem_piece _ _ _)
    (squareInTorus_layer_mem_piece _ _ _) he
  rw [← proj_layerCoord, ← proj_layerCoord, Manifold.FlatTorus.proj_eq_proj_iff] at h1
  have hpi := Real.pi_pos
  obtain ⟨m, hm⟩ := h1 0
  obtain ⟨n, hn⟩ := h1 1
  obtain ⟨k, hk⟩ := h1 2
  replace hm : t'.1 / (2 * π) - t.1 / (2 * π) = m := hm
  replace hn : (2 - Real.cos (π * t'.2 0)) / 4 - (2 - Real.cos (π * t.2 0)) / 4 = n := hn
  replace hk : t'.2 1 - t.2 1 = k := hk
  have hz : ∀ {k : ℤ}, -1 < (k : ℝ) → (k : ℝ) < 1 → (k : ℝ) = 0 := fun {k} h1 h2 => by
    norm_cast at h1 h2 ⊢
    omega
  have hn0 := hz (k := n)
    (by linarith [Real.cos_le_one (π * t'.2 0), Real.neg_one_le_cos (π * t.2 0)])
    (by linarith [Real.cos_le_one (π * t.2 0), Real.neg_one_le_cos (π * t'.2 0)])
  have hk0 := hz (k := k) (by linarith [h.2, h'.1]) (by linarith [h.1, h'.2])
  refine ⟨?_, -m, ?_⟩
  · have h2 : π * t.2 0 = π * t'.2 0 := Real.injOn_cos
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ ⟨by nlinarith [ht'.1], by nlinarith [ht'.2]⟩
      (by linarith)
    ext i
    fin_cases i
    exacts [mul_left_cancel₀ hpi.ne' h2, by simp; linarith]
  · field_simp at hm
    push_cast
    linarith

/-- The torus part contains a layer of loops. -/
theorem isLayer_layerPoint : IsLayer (layerPoint T) where
  contMDiff := contMDiff_layerPoint T
  isLocalDiffeomorphAt _ ht := isLocalDiffeomorphAt_layerPoint T ht.1
  apply_add p w m := by rw [layerPoint, layerPoint, Circle.exp_eq_exp.2 ⟨m, rfl⟩]
  eq_of_apply_eq _ _ ht ht' := eq_of_layerPoint_eq T (Ioo_subset_Icc_self ht.1)
    (Ioo_subset_Icc_self ht'.1) (Ioo_subset_Icc_self ht.2) ht'.2

/-- **The frame near the layer.**  If the closed manifold of a knot has an oriented frame and the
coordinate of the meridian extends to a map to the circle, then it has an oriented frame which
consists of the coordinate fields of the layer near the loop in the middle, up to the order of the
last two. -/
theorem exists_layerFrame [CompactSpace M] {o : Manifold.Orientation (𝓡 3) (Closed T)}
    (e : InstantonFloer.Closed.OrientedFrame o) {θ : Closed T → Circle}
    (hθ : ContMDiff (𝓡 3) (𝓡 1) ∞ θ) (hθ' : ∀ y : piece, θ ((gluing T).inr y) = torusCoord 0 y.1) :
    ∃ (e' : InstantonFloer.Closed.OrientedFrame o) (σ : Equiv.Perm (Fin 3)), σ 0 = 0 ∧
      ∀ᶠ w in 𝓝 !₂[(1 / 2 : ℝ), 0], ∀ p i, e'.toFun i (layerPoint T (p, w)) =
        mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) (layerPoint T) (p, w)
          (FarTopology.InstantonClosed.Casson.layerVec (σ i)) := by
  let w₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
  have hr : ∀ x p, θ x = Circle.exp p →
      side T (squareInTorus (θ x) ⟨2 - Real.cos (π * w₀ 0), 2 * w₀ 1⟩) = layerPoint T (p, w₀) :=
    fun x p h => by rw [h, layerPoint]
  refine (isLayer_layerPoint T).exists_frame e (contMDiff_side T
    (fun y => contMDiffAt_squareInTorus (hθ y) contMDiffAt_const)
    fun y => squareInTorus_layer_mem_piece _ _ _) (fun x => ?_) fun p => hr _ p ?_
  · obtain ⟨p, hp⟩ := Circle.exp_surjective (θ x)
    exact ⟨p, hr x p hp.symm⟩
  · rw [layerPoint, side_of_mem T (squareInTorus_layer_mem_piece _ _ _), hθ']
    exact torusCoord_zero _ _ _

end FurtherProofs.PropertyP
