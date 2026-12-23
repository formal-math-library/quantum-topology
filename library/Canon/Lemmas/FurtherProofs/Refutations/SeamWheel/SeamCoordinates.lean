/-
The edges of the wheel in coordinates near the seam.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.SeamForm
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.StraightSign
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.WheelJoins

/-!
# The edges of the wheel on a manifold

Between bulk points near the seam and boundary points near the other part of the boundary, the
propagator made of the maps of the edges is, in coordinates, the sum of the forms of the edges.
Elsewhere it vanishes.

## Main definitions

* `FurtherProofs.SeamWheel.IsSeam`: coordinates and a propagator made of the maps of the edges.
* `FurtherProofs.SeamWheel.modelPoint`: the coordinates of a configuration.

## Main results

* `FurtherProofs.SeamWheel.IsSeam.eta_eq_zero`: edges that start far from the seam vanish.
* `FurtherProofs.SeamWheel.IsSeam.straightValue_edge`: **the others in coordinates.**

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

theorem differentiableAt_cornerMap {σ : E₄ → ℝ} (hσ : ContDiff ℝ ∞ σ) {c a : Fin (3 + 1) → ℝ}
    {i j : Fin (3 + 1)} {z : E₄ × E₄} (hz : z.2 0 ≠ 0) :
    DifferentiableAt ℝ (cornerMap σ c a i j) z := by
  refine differentiableAt_pi.2 fun k => ?_
  have h := (contDiffAt_relativePosition hz).differentiableAt (by simp)
  exact ((contDiff_cornerWeight hσ k).differentiable (by simp) z).mul
    (((contDiff_cornerProfile (c := c) (a := a) (i := i) (j := j) k).differentiable (by simp)
      (relativePosition z.1 z.2)).comp z h)

/-! ### Where the maps of the edges do not vanish -/

/-- The first point of an edge is near the seam. -/
theorem norm_le_of_edgeMap_ne_zero {i : Fin 6} {z : E₄ × E₄ × E₄} (h : edgeMap i z 0 ≠ 0) :
    ‖z.1‖ ≤ 800 := by
  have hw : window 200 z.1 ≠ 0 → ‖z.1‖ ≤ 800 := fun h =>
    norm_le_of_boxPlateau_ne_zero (fun _ => by norm_num) (fun _ => by norm_num) h
  fin_cases i
  · exact hw (left_ne_zero_of_mul h)
  · exact hw (left_ne_zero_of_mul h)
  · exact (norm_le_of_cornerWeight_ne_zero (left_ne_zero_of_mul h)).1
  · exact (norm_le_of_cornerWeight_ne_zero (left_ne_zero_of_mul h)).1
  · exact (norm_le_of_cornerWeight_ne_zero (left_ne_zero_of_mul h)).2
  · exact norm_le_of_boxPlateau_ne_zero (fun k => by fin_cases k <;> norm_num)
      (fun k => by fin_cases k <;> norm_num) (left_ne_zero_of_mul h)

/-! ### The seam -/

/-- Coordinates near the seam and near the other part of the boundary, and a propagator given by the
maps of the edges. -/
structure IsSeam (Q : PolarisedManifold 3) (G : GaugeData 3 Q.M Q.N) (s t : Q.N) (c c' : ℝ)
    (a b : Q.M → E₄) : Prop where
  /-- The gauge data belong to the manifold. -/
  incl_eq : G.incl = Q.incl
  /-- The coordinates near the seam. -/
  left : IsCentredChart Q (Q.incl s) c 1000 a
  /-- The coordinates near the other part. -/
  right : IsCentredChart Q (Q.incl t) c' 1000 b
  /-- No point is near both. -/
  apart : ∀ x, ‖a x‖ < 1000 → 1000 ≤ ‖b x‖
  /-- The propagator is the sum of the volume forms of the edges. -/
  eta_eq : ∀ x : Q.M × Q.M, x.1 ≠ x.2 →
    (∀ i, ContMDiffAt ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1))) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun z : Q.M × Q.M => edgeMap i (a z.1, a z.2, b z.2)) x) ∧
    G.eta x = ∑ i : Fin 6, coordinateDet (V := E₄ × E₄) (mfderiv ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1)))
      𝓘(ℝ, Fin 3 → ℝ) (fun z : Q.M × Q.M => edgeMap i (a z.1, a z.2, b z.2)) x)

variable {Q : PolarisedManifold 3} {G : GaugeData 3 Q.M Q.N} {s t : Q.N} {c c' : ℝ}
  {a b : Q.M → E₄}

/-- The volume form of a map whose first component vanishes nearby is zero. -/
theorem coordinateDet_mfderiv_eq_zero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {Φ : M → Fin 3 → ℝ} {x : M} (hΦ : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) Φ x)
    (h : ∀ᶠ z in 𝓝 x, Φ z 0 = 0) :
    coordinateDet (V := E) (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) Φ x) = 0 := by
  refine coordinateDet_eq_zero 0 0 fun e => ?_
  rw [zero_mul, zero_mul, add_zero]
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun z => Φ z 0) x
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp
        (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) Φ x)) :=
    (ContinuousLinearMap.hasMFDerivAt (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) 0)).comp x hΦ.hasMFDerivAt
  have h2 := h1.mfderiv.symm.trans ((EventuallyEq.mfderiv_eq (f := fun _ => (0 : ℝ)) h).trans
    mfderiv_const)
  exact DFunLike.congr_fun h2 e

/-- **The propagator vanishes** unless its first point is near the seam. -/
theorem IsSeam.eta_eq_zero (h : IsSeam Q G s t c c' a b) {x : Q.M × Q.M} (hx : x.1 ≠ x.2)
    (ha : 1000 ≤ ‖a x.1‖) : G.eta x = 0 := by
  obtain ⟨h1, h2⟩ := h.eta_eq x hx
  have hc : ContinuousAt (fun z : Q.M × Q.M => ‖a z.1‖) x :=
    (h.left.contMDiff.continuous.norm.comp continuous_fst).continuousAt
  have hc' : ∀ᶠ z : Q.M × Q.M in 𝓝 x, 800 < ‖a z.1‖ :=
    hc.eventually (lt_mem_nhds (show 800 < ‖a x.1‖ by linarith))
  have hz : ∀ i, ∀ᶠ z : Q.M × Q.M in 𝓝 x, edgeMap i (a z.1, a z.2, b z.2) 0 = 0 := fun i => by
    filter_upwards [hc'] with z hz
    by_contra h'
    exact hz.not_ge (norm_le_of_edgeMap_ne_zero (z := (a z.1, a z.2, b z.2)) h')
  have h3 := fun i => coordinateDet_mfderiv_eq_zero ((h1 i).mdifferentiableAt (by simp)) (hz i)
  rw [h2]
  exact Finset.sum_eq_zero fun i _ => h3 i

/-! ### Model coordinates -/

/-- The linear part of the coordinates of a configuration. -/
def scaling (c c' : ℝ) : ConfigurationVector 3 3 3 →L[ℝ] ConfigurationVector 3 3 3 :=
  (c • ContinuousLinearMap.fst ℝ _ _).prod (c' • ContinuousLinearMap.snd ℝ _ _)

variable (Q s t c c') in
/-- The stretched coordinates of a configuration near the points `s` and `t`. -/
def modelPoint (v : ConfigurationVector 3 3 3) : ConfigurationVector 3 3 3 :=
  scaling c c' (v - straightBase Q (fun _ => Q.incl s) fun _ => t)

variable (Q s t) in
/-- The points of the configuration with given coordinates at `s` and `t`. -/
abbrev pointAt (v : ConfigurationVector 3 3 3) : Fin 3 ⊕ Fin 3 → Q.M :=
  straightPoint Q (fun _ => Q.incl s) (fun _ => t) v

variable {v : ConfigurationVector 3 3 3}

theorem hasFDerivAt_modelPoint : HasFDerivAt (modelPoint Q s t c c') (scaling c c') v :=
  (scaling c c').hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const _)

/-- The stretched coordinates of a bulk point. -/
theorem position_modelPoint_inl (ha : IsCentredChart Q (Q.incl s) c 1000 a)
    (hv : v ∈ straightRegion Q (fun _ => Q.incl s) fun _ => t) {u : Fin 3}
    (hu : ‖a (pointAt Q s t v (Sum.inl u))‖ < 1000) :
    a (pointAt Q s t v (Sum.inl u)) =
      configurationPosition (Sum.inl u) (modelPoint Q s t c c' v) := by
  rw [(ha.eq_chart _ hu).2]
  have h : extChartAt (𝓡∂ (3 + 1)) (Q.incl s) (pointAt Q s t v (Sum.inl u)) = v.1 u :=
    (extChartAt (𝓡∂ (3 + 1)) (Q.incl s)).right_inv (hv.1 u)
  rw [h]
  rfl

/-- The stretched coordinates of a boundary point. -/
theorem position_modelPoint_inr (hb : IsCentredChart Q (Q.incl t) c' 1000 b)
    (hv : v ∈ straightRegion Q (fun _ => Q.incl s) fun _ => t) {j : Fin 3}
    (hj : ‖b (pointAt Q s t v (Sum.inr j))‖ < 1000) :
    b (pointAt Q s t v (Sum.inr j)) =
      configurationPosition (Sum.inr j) (modelPoint Q s t c c' v) := by
  rw [(hb.eq_chart _ hj).2]
  have h : extChartAt (𝓡∂ (3 + 1)) (Q.incl t) (pointAt Q s t v (Sum.inr j)) =
      horizontalLift 3 (v.2 j) := by
    rw [pointAt, straightPoint, straightPoint_eq hv]
    exact (extChartAt (𝓡∂ (3 + 1)) (Q.incl t)).right_inv (hv.2 j)
  rw [h, extChartAt_incl (mem_extChartAt_source (Q.incl t)), ← map_sub, ← map_smul]
  exact (configurationPosition_inr j (modelPoint Q s t c c' v)).symm

variable (Q s t a b) in
/-- All points of the configuration are near `s` and `t`. -/
def IsNear (v : ConfigurationVector 3 3 3) : Prop :=
  (∀ u, ‖a (pointAt Q s t v (Sum.inl u))‖ < 1000) ∧
    ∀ j, ‖b (pointAt Q s t v (Sum.inr j))‖ < 1000

/-- The volume form of a map whose first component is nonnegative and vanishes. -/
theorem coordinateDet_fderiv_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → Fin 3 → ℝ} {v : V} (hF : ∀ w, 0 ≤ F w 0) (h : F v 0 = 0) :
    coordinateDet (fderiv ℝ F v) = 0 :=
  coordinateDet_eq_zero 0 0 fun e => by
    rw [zero_mul, zero_mul, add_zero]
    exact fderiv_apply_zero_of_nonneg hF h e

/-- The volume form of a map of two near points. -/
theorem coordinateDet_fderiv_points {g : E₄ × E₄ → Fin 3 → ℝ}
    {f f' : ConfigurationVector 3 3 3 → E₄} {p p' : Fin 3 ⊕ Fin 3}
    (hf : ∀ᶠ w in 𝓝 v, f w = configurationPosition p (modelPoint Q s t c c' w))
    (hf' : ∀ᶠ w in 𝓝 v, f' w = configurationPosition p' (modelPoint Q s t c c' w))
    (hg : DifferentiableAt ℝ g (configurationPosition p (modelPoint Q s t c c' v),
      configurationPosition p' (modelPoint Q s t c c' v))) :
    coordinateDet (fderiv ℝ (fun w => g (f w, f' w)) v) =
      (coordinateDet (pairFactor g p p' (modelPoint Q s t c c' v))).compContinuousLinearMap
        (scaling c c') := by
  have h1 := hg.hasFDerivAt.comp v
    ((((configurationPosition p).hasFDerivAt (x := modelPoint Q s t c c' v)).comp v
      hasFDerivAt_modelPoint).prodMk
        (((configurationPosition p').hasFDerivAt (x := modelPoint Q s t c c' v)).comp v
          hasFDerivAt_modelPoint))
  have h2 : (fun w => g (f w, f' w)) =ᶠ[𝓝 v] fun w => g (configurationPosition p
      (modelPoint Q s t c c' w), configurationPosition p' (modelPoint Q s t c c' w)) := by
    filter_upwards [hf, hf'] with w hw hw'
    rw [hw, hw']
  rw [(h1.congr_of_eventuallyEq h2).fderiv, coordinateDet_comp]
  rfl

theorem IsSeam.eventually_inl (h : IsSeam Q G s t c c' a b)
    (hv : v ∈ straightInterior Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t) {u : Fin 3}
    (hu : ‖a (pointAt Q s t v (Sum.inl u))‖ < 1000) : ∀ᶠ w in 𝓝 v,
      a (pointAt Q s t w (Sum.inl u)) =
        configurationPosition (Sum.inl u) (modelPoint Q s t c c' w) := by
  have h1 : ContinuousAt (fun w => ‖a (pointAt Q s t w (Sum.inl u))‖) v :=
    h.left.contMDiff.continuous.norm.continuousAt.comp
      (hasMFDerivAt_straightPoint hv (Sum.inl u)).continuousAt
  filter_upwards [h1.eventually (gt_mem_nhds hu), isOpen_straightInterior.eventually_mem hv]
    with w hw hw'
  exact position_modelPoint_inl h.left hw'.1.1 hw

theorem IsSeam.eventually_inr (h : IsSeam Q G s t c c' a b)
    (hv : v ∈ straightInterior Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t) {j : Fin 3}
    (hj : ‖b (pointAt Q s t v (Sum.inr j))‖ < 1000) : ∀ᶠ w in 𝓝 v,
      b (pointAt Q s t w (Sum.inr j)) =
        configurationPosition (Sum.inr j) (modelPoint Q s t c c' w) := by
  have h1 : ContinuousAt (fun w => ‖b (pointAt Q s t w (Sum.inr j))‖) v :=
    h.right.contMDiff.continuous.norm.continuousAt.comp
      (hasMFDerivAt_straightPoint hv (Sum.inr j)).continuousAt
  filter_upwards [h1.eventually (gt_mem_nhds hj), isOpen_straightInterior.eventually_mem hv]
    with w hw hw'
  exact position_modelPoint_inr h.right hw'.1.1 hw

/-- Near points have positive heights. -/
theorem IsSeam.modelPoint_pos (h : IsSeam Q G s t c c' a b)
    (hv : v ∈ straightInterior Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t) (u : Fin 3) :
    0 < (modelPoint Q s t c c' v).1 u 0 := by
  have h0 : extChartAt (𝓡∂ (3 + 1)) (Q.incl s) (Q.incl s) 0 = 0 :=
    (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source _)).1
      (isBoundaryPoint_incl Q s)
  show 0 < c * (v.1 u 0 - extChartAt (𝓡∂ (3 + 1)) (Q.incl s) (Q.incl s) 0)
  rw [h0, sub_zero]
  exact mul_pos h.left.pos (hv.2 u)

/-- The maps of the edges between two bulk points near the seam. -/
theorem IsSeam.edge_inl (h : IsSeam Q G s t c c' a b)
    (hv : v ∈ straightInterior Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t)
    (hn : IsNear Q s t a b v) (u u' : Fin 3) : ∀ i, coordinateDet (fderiv ℝ (fun w =>
      edgeMap i (a (pointAt Q s t w (Sum.inl u)), a (pointAt Q s t w (Sum.inl u')),
        b (pointAt Q s t w (Sum.inl u')))) v) =
      (edgeForm (modelPoint Q s t c c' v) u (Sum.inl u') i).compContinuousLinearMap
        (scaling c c') := by
  have hu := h.eventually_inl hv (hn.1 u)
  have hu' := h.eventually_inl hv (hn.1 u')
  have hb := box_eq_zero (h.apart _ (hn.1 u'))
  have h0 := (h.modelPoint_pos hv u).ne'
  have h0' := (h.modelPoint_pos hv u').ne'
  have hσ : ContDiff ℝ ∞ fun u : E₄ => Real.smoothTransition (u 1) :=
    Real.smoothTransition.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (3 + 1))).contDiff
  have hleaf : ∀ j, coordinateDet (fderiv ℝ (fun w => leafMap j (a (pointAt Q s t w (Sum.inl u)),
      b (pointAt Q s t w (Sum.inl u')))) v) = 0 := fun j =>
    coordinateDet_fderiv_eq_zero (fun w => mul_nonneg (window_nonneg _) (boxPlateau_nonneg _))
      (mul_eq_zero_of_right _ (hb.2.1 j))
  have hlast : coordinateDet (fderiv ℝ (fun w => lastMap (a (pointAt Q s t w (Sum.inl u)),
      b (pointAt Q s t w (Sum.inl u')))) v) = 0 :=
    coordinateDet_fderiv_eq_zero (fun w => lastMap_nonneg _) (mul_eq_zero_of_right _ hb.2.2.1)
  have h2 := coordinateDet_fderiv_points (g := middleLowMap) hu hu'
    (differentiableAt_cornerMap contDiff_const h0')
  have h3 := coordinateDet_fderiv_points (g := highMiddleMap) hu hu'
    (differentiableAt_cornerMap contDiff_const h0')
  have h4 := coordinateDet_fderiv_points (g := highLowMap) hu' hu
    (differentiableAt_cornerMap hσ h0)
  intro i
  match i with
  | 0 => exact hleaf 0
  | 1 => exact hleaf 1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact hlast

/-- The maps of the edges from a bulk point near the seam to a boundary point at the other part. -/
theorem IsSeam.edge_inr (h : IsSeam Q G s t c c' a b)
    (hv : v ∈ straightInterior Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t)
    (hn : IsNear Q s t a b v) (u j : Fin 3) : ∀ i, coordinateDet (fderiv ℝ (fun w =>
      edgeMap i (a (pointAt Q s t w (Sum.inl u)), a (pointAt Q s t w (Sum.inr j)),
        b (pointAt Q s t w (Sum.inr j)))) v) =
      (edgeForm (modelPoint Q s t c c' v) u (Sum.inr j) i).compContinuousLinearMap
        (scaling c c') := by
  have hu := h.eventually_inl hv (hn.1 u)
  have hj := h.eventually_inr hv (hn.2 j)
  have ha : 1000 ≤ ‖a (pointAt Q s t v (Sum.inr j))‖ :=
    not_lt.1 fun h' => (h.apart _ h').not_gt (hn.2 j)
  have hσ : ∀ (σ : E₄ → ℝ) (k l : E₄), 1000 ≤ ‖k‖ → cornerWeight σ 0 (k, l) = 0 ∧
      cornerWeight σ 0 (l, k) = 0 := fun σ k l hk => by
    constructor
    · exact by_contra fun h' => absurd (hk.trans (norm_le_of_cornerWeight_ne_zero h').1)
        (by norm_num)
    · exact by_contra fun h' => absurd (hk.trans (norm_le_of_cornerWeight_ne_zero h').2)
        (by norm_num)
  have h0 := coordinateDet_fderiv_points (g := leafMap 0) hu hj
    ((contDiff_leafMap 0).differentiable (by simp) _)
  have h1 := coordinateDet_fderiv_points (g := leafMap 1) hu hj
    ((contDiff_leafMap 1).differentiable (by simp) _)
  have h2 : coordinateDet (fderiv ℝ (fun w => middleLowMap (a (pointAt Q s t w (Sum.inl u)),
      a (pointAt Q s t w (Sum.inr j)))) v) = 0 :=
    coordinateDet_fderiv_eq_zero (fun w => cornerMap_nonneg (fun _ => zero_le_one) _)
      (mul_eq_zero_of_left (hσ _ _ _ ha).2 _)
  have h3 : coordinateDet (fderiv ℝ (fun w => highMiddleMap (a (pointAt Q s t w (Sum.inl u)),
      a (pointAt Q s t w (Sum.inr j)))) v) = 0 :=
    coordinateDet_fderiv_eq_zero (fun w => cornerMap_nonneg (fun _ => zero_le_one) _)
      (mul_eq_zero_of_left (hσ _ _ _ ha).2 _)
  have h4 : coordinateDet (fderiv ℝ (fun w => highLowMap (a (pointAt Q s t w (Sum.inr j)),
      a (pointAt Q s t w (Sum.inl u)))) v) = 0 :=
    coordinateDet_fderiv_eq_zero (fun w => cornerMap_nonneg
      (fun u => Real.smoothTransition.nonneg (u 1)) _) (mul_eq_zero_of_left (hσ _ _ _ ha).1 _)
  have h5 := coordinateDet_fderiv_points (g := lastMap) hu hj
    (contDiff_lastMap.differentiable (by simp) _)
  intro i
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5

/-- **An edge between near points in model coordinates.** -/
theorem IsSeam.straightValue_edge (h : IsSeam Q G s t c c' a b)
    (hv : v ∈ straightInterior Q (fun _ : Fin 3 => Q.incl s) fun _ : Fin 3 => t)
    (hn : IsNear Q s t a b v) {u : Fin 3} {p : Fin 3 ⊕ Fin 3} (hp : Sum.inl u ≠ p) :
    straightValue Q (fun _ => Q.incl s) (fun _ => t) G v (PointFactor.edge (Sum.inl u) p) =
      (∑ i, edgeForm (modelPoint Q s t c c' v) u p i).compContinuousLinearMap (scaling c c') := by
  have hsum : ∀ f : Fin 6 → ConfigurationVector 3 3 3 [⋀^Fin 3]→L[ℝ] ℝ,
      (∑ i, f i).compContinuousLinearMap (scaling c c') =
        ∑ i, (f i).compContinuousLinearMap (scaling c c') := fun f => by
    ext w
    simp [ContinuousAlternatingMap.sum_apply]
  rw [hsum]
  refine (FurtherProofs.straightValue_edge h.incl_eq h.eta_eq hv hp).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rcases p with u' | j
  · exact h.edge_inl hv hn u u' i
  · exact h.edge_inr hv hn u j i

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
