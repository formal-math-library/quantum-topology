/-
The projection of a link with a circle split off.
-/
import Canon.Lemmas.Knot.CommonArcs
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.SplitCircle
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Unlinked
import Canon.Lemmas.Skein.BallCompress

/-!
# The projection of a link with a circle split off

## Main results

* `FurtherProofs.SingularCube.IsStrandChart.injOn_vertProj`: no double points appear in the
  projection when a circle is split off.
* `FurtherProofs.SingularCube.IsStrandChart.vertProj_deriv_ne_zero`: no vertical tangents appear.
* `FurtherProofs.SingularCube.IsStrandChart.exists_narrow`: near its middle the strand is not
  changed.
-/

open Diagram Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- A chart over an open set of the plane contains the vertical lines through its points. -/
theorem IsColumnChart.exists_apply_eq {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsColumnChart φ) {q y : EuclideanSpace ℝ (Fin 3)} (h : vertProj (φ q) = vertProj y) :
    ∃ t : ℝ, φ (q + t • EuclideanSpace.single 0 1) = y := by
  obtain ⟨a, ha, hsh⟩ := hφ.exists_shift
  refine ⟨(y 2 - φ q 2) / a, eq_of_vertProj_eq_of_apply_two_eq ?_ ?_⟩ <;> rw [hsh]
  · rw [← h]
    ext k
    fin_cases k <;> simp [vertProj]
  · simp [mul_div_cancel₀ _ ha.ne']

variable {n m : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A chart of the line that fixes the points between `-1` and `1`. -/
private def squeeze (t : ℝ) : ℝ := Skein.compressLine 3 (3 * t) / 3

private theorem hasDerivAt_squeeze (t : ℝ) :
    HasDerivAt squeeze (deriv (Skein.compressLine 3) (3 * t)) t := by
  have h1 := (((Skein.contDiff_compressLine 3).differentiable (by simp) (3 * t)).hasDerivAt.comp t
    ((hasDerivAt_id t).const_mul 3)).div_const 3
  exact h1.congr_deriv (by ring)

private theorem squeeze_of_abs_le {t : ℝ} (ht : |t| ≤ 1) : squeeze t = t := by
  rw [squeeze, Skein.compressLine_of_abs_le three_pos, mul_div_cancel_left₀ _ three_ne_zero]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

private theorem abs_squeeze_lt (t : ℝ) : |squeeze t| < 2 := by
  have := Skein.abs_compressLine_lt three_pos (3 * t)
  rw [squeeze, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_lt_iff₀ (by norm_num)]
  linarith

private theorem injective_squeeze : Function.Injective squeeze :=
  (strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_squeeze t).deriv]
    exact Skein.deriv_compressLine_pos three_pos _).injective

/-- The chart of space over this chart of the line. -/
private def narrow (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, squeeze (q 1), squeeze (q 2)]

private theorem isColumnChart_comp_narrow (h : IsColumnChart ψ) : IsColumnChart (ψ ∘ narrow) := by
  have hs : ContDiff ℝ ∞ squeeze :=
    ((Skein.contDiff_compressLine 3).comp (contDiff_const.mul contDiff_id)).div_const 3
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hn : ContDiff ℝ ∞ narrow := contDiff_euclidean.2 fun k => by
    fin_cases k
    exacts [hk 0, hs.comp (hk 1), hs.comp (hk 2)]
  have hinj : Function.Injective (ψ ∘ narrow) := h.injective.comp fun p q hpq => by
    have h1 := fun k => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x k) hpq
    ext k
    fin_cases k
    exacts [h1 0, injective_squeeze (h1 1), injective_squeeze (h1 2)]
  refine ⟨⟨h.isOrientedBall.1.comp hn.contMDiff, fun q => (h.isOrientedBall.2.1 _).comp ?_
    (h.isOrientedBall.1.mdifferentiable (by simp) _) (hn.contMDiff.mdifferentiable (by simp) _),
    hinj.injOn⟩, hinj, ?_⟩
  · have hd : ∀ v k, fderiv ℝ narrow q v k = ![1, deriv (Skein.compressLine 3) (3 * q 1),
        deriv (Skein.compressLine 3) (3 * q 2)] k * v k := fun v k => by
      have hp : ∀ (k : Fin 3) (p : EuclideanSpace ℝ (Fin 3)), HasFDerivAt
          (fun p : EuclideanSpace ℝ (Fin 3) => p k) (EuclideanSpace.proj (𝕜 := ℝ) k) p :=
        fun k p => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
      have h1 := (hp k _).comp q (hn.differentiable (by simp) q).hasFDerivAt
      fin_cases k
      · exact (congrArg (· v) (h1.unique (hp 0 q))).trans (one_mul _).symm
      · exact congrArg (· v) (h1.unique ((hasDerivAt_squeeze (q 1)).comp_hasFDerivAt q (hp 1 q)))
      · exact congrArg (· v) (h1.unique ((hasDerivAt_squeeze (q 2)).comp_hasFDerivAt q (hp 2 q)))
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
      Matrix.det_fin_three]
    have h1 := fun t => Skein.deriv_compressLine_pos three_pos (3 * t)
    simp [Module.Basis.toMatrix_apply, hd, mul_pos (h1 (q 1)) (h1 (q 2))]
  · obtain ⟨a, ha, hsh⟩ := h.exists_shift
    refine ⟨a, ha, fun q t => ?_⟩
    rw [Function.comp_apply, Function.comp_apply, ← hsh]
    congr 1
    ext k
    fin_cases k <;> simp [narrow]

namespace IsStrandChart

variable (h : IsStrandChart K ψ)
  (hK' : K'.carrier = smoothing K (fun _ : Unit => ψ ∘ bridge) fun _ => 1)
include h hK'

/-- If the projection of the link has no double points, then neither has that of the new link. -/
theorem injOn_vertProj (hK : InjOn vertProj K.carrier) : InjOn vertProj K'.carrier := by
  intro x hx y hy he
  have hc := h.comp_bridge
  by_cases hxr : x ∈ range (ψ ∘ bridge)
  · obtain ⟨q, rfl⟩ := hxr
    obtain ⟨t, rfl⟩ := hc.exists_apply_eq he
    have h1 := eq_of_mem_longArcs (by decide : (1 : ZMod 3) ≠ 2)
      ((h.bridge_mem_iff hK' q).1 hx) ((h.bridge_mem_iff hK' _).1 hy) (by simp) (by simp)
    exact congrArg _ ((LinearIsometryEquiv.injective _) h1)
  · have hyr : y ∉ range (ψ ∘ bridge) := by
      rintro ⟨q, rfl⟩
      obtain ⟨t, rfl⟩ := hc.exists_apply_eq he.symm
      exact hxr (mem_range_self _)
    exact hK ((mem_iff_of_notMem hK' fun h1 => hxr (image_subset_range _ _ h1)).1 hx)
      ((mem_iff_of_notMem hK' fun h1 => hyr (image_subset_range _ _ h1)).1 hy) he

/-- If the link has no vertical tangents, then neither has the new link. -/
theorem vertProj_deriv_ne_zero (hK : ∀ j s, vertProj (deriv (K j) s) ≠ 0) (k : Fin m) (s : ℝ) :
    vertProj (deriv (K' k) s) ≠ 0 := by
  have hc := h.comp_bridge
  by_cases hs : K' k s ∈ (ψ ∘ bridge) '' closedBall 0 1
  · obtain ⟨_, K₂, hK₂⟩ := h.isBallSystem.exists_link fun _ => 2
    have hsys : IsChartSystem K₂ fun _ : Unit => ψ ∘ bridge :=
      ⟨fun _ => ⟨hc, fun q => by
        rw [hK₂]
        exact h.isBallSystem.mem_smoothing_iff _ () q⟩, fun _ _ _ _ _ => rfl⟩
    have hL : K'.carrier = smoothing K₂ (fun _ : Unit => ψ ∘ bridge) fun _ => 1 := by
      ext x
      by_cases hx : x ∈ range (ψ ∘ bridge)
      · obtain ⟨q, rfl⟩ := hx
        exact (h.bridge_mem_iff hK' q).trans (hsys.mem_smoothing_iff (fun _ => 1) () q).symm
      · have hx' : x ∉ ⋃ _ : Unit, (ψ ∘ bridge) '' closedBall 0 1 := by
          rw [iUnion_const]
          exact fun h1 => hx (image_subset_range _ _ h1)
        rw [hK', SingularCube.mem_smoothing_iff_of_notMem _ hx',
          SingularCube.mem_smoothing_iff_of_notMem _ hx', hK₂,
          SingularCube.mem_smoothing_iff_of_notMem _ hx']
    have hi := image_subset_range _ _ hs
    have hcc := hsys.isCrossingChart ()
    obtain ⟨w, -, hw2, hw⟩ := hsys.exists_deriv_chartCurve_eq hL (i := ()) hi
    obtain ⟨A, -, hA, -⟩ := hcc.exists_hasStrictFDerivAt_planeChart
      (chartCurve (ψ ∘ bridge) (K' k) s 1, chartCurve (ψ ∘ bridge) (K' k) s 2)
    rw [← hcc.fderiv_deriv_chartCurve (K'.contDiff k) hi, hA _ _ rfl, hw]
    intro h0
    exact hw2 (congrArg Prod.fst ((map_eq_zero_iff A A.injective).1 h0))
  · obtain ⟨i, σ, ρ, hσ, hρ, H⟩ := K.exists_deriv_eq_smul_of_carrier_diff_subset K'
      (((isCompact_closedBall _ _).image hc.isOrientedBall.1.continuous).isClosed)
      (fun x hx => (mem_iff_of_notMem hK' hx.2).1 hx.1) hs
    obtain ⟨t, c, hc0, -, hd⟩ := H s (by rwa [sub_self, abs_zero])
    rw [hd, ← vertProjL_apply, map_smul]
    refine smul_ne_zero (mul_ne_zero ?_ hc0.ne') (hK i t)
    rcases hσ with rfl | rfl <;> norm_num

/-- **The rest of the strand.**  Near its middle the strand belongs to the new circle. -/
theorem exists_narrow : ∃ ψ', IsStrandChart K' ψ' ∧ (∀ q, ∃ p, |p 1| < 2 ∧ ψ p = ψ' q) ∧
    ∀ q, |q 1| ≤ 1 → |q 2| ≤ 1 → ψ' q = ψ q := by
  have h0 : squeeze 0 = 0 := squeeze_of_abs_le (by norm_num)
  refine ⟨ψ ∘ narrow, ⟨isColumnChart_comp_narrow h.toIsColumnChart, fun q => ?_⟩,
    fun q => ⟨_, abs_squeeze_lt (q 1), rfl⟩, fun q h1 h2 => congrArg ψ ?_⟩
  · have h1 : ψ (narrow q) ∉ (ψ ∘ bridge) '' closedBall 0 1 := by
      rw [image_comp, h.injective.mem_set_image]
      exact notMem_image_bridge (abs_squeeze_lt _) (abs_squeeze_lt _)
    have h2 : squeeze (q 2) = 0 ↔ q 2 = 0 :=
      ⟨fun h2 => injective_squeeze (h2.trans h0.symm), fun h2 => by rw [h2, h0]⟩
    exact (mem_iff_of_notMem hK' h1).trans ((h.mem_iff _).trans (and_congr_right' h2))
  · ext k
    fin_cases k
    exacts [rfl, squeeze_of_abs_le h1, squeeze_of_abs_le h2]

end IsStrandChart

end FurtherProofs.SingularCube
