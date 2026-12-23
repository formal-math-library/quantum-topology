/-
Two flat tori, sewn along a circle about the origin.
-/
import Canon.Lemmas.FloerAnalysis.Stab.Model
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.DoubleTorus
import Canon.Lemmas.Topology.MappingTorus.Bundle

/-!
# A closed surface of genus two from two flat tori

Two copies of the torus of the Gaussian integers are sewn by the rule `z ↦ 1 / (16 z)` of the
coordinates at the origin.  With the complex conjugate coordinate on the second torus the rule is
the inversion in the circle of radius `1/4`, so the sewn surface is a double torus.

## Main definitions

* `FurtherProofs.PropertyP.SewnTori`: the surface.
* `FurtherProofs.PropertyP.upperTorus`, `FurtherProofs.PropertyP.lowerTorus`: its coordinates.

## Main results

* `FurtherProofs.PropertyP.isDoubleTorus_sewnTori`
-/

open Set Metric Topology Real BoundaryCoordinates HeegaardFloer FloerAnalysis.Stab
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.PropertyP

/-- The projection of the plane onto the torus of the Gaussian integers. -/
def torusMap (z : ℂ) : AngleTorus := AngleTorus.proj ((2 * π : ℝ) * z)

theorem torusMap_eq_iff {z z' : ℂ} :
    torusMap z = torusMap z' ↔ ∃ m n : ℤ, z' = z + ⟨m, n⟩ := by
  have h : torusMap z = torusMap z' ↔ (∃ m : ℤ, z'.re = z.re + m) ∧ ∃ n : ℤ, z'.im = z.im + n := by
    rw [← MappingTorusB.exp_two_pi_mul_eq_iff, ← MappingTorusB.exp_two_pi_mul_eq_iff]
    simp only [torusMap, AngleTorus.proj, AngleTorus.mk, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    exact Prod.ext_iff
  rw [h]
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    exact ⟨m, n, Complex.ext (by simpa using hm) (by simpa using hn)⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, by simp⟩, n, by simp⟩

/-- The coordinate `4 z` of the torus at the origin. -/
def originCoord : OpenPartialHomeomorph AngleTorus ℂ :=
  scaledChart (chartAt ℂ (AngleTorus.mk 1 1)) 0 (k := (2 / π : ℝ))
    (Complex.ofReal_ne_zero.2 (by positivity))

theorem originCoord_symm (w : ℂ) : originCoord.symm w = torusMap (w / 4) := by
  show (AngleTorus.chart (AngleTorus.mk 1 1)).symm (((2 / π : ℝ) : ℂ)⁻¹ * w + 0) = _
  rw [AngleTorus.chart_symm_eq_proj, torusMap]
  congr 1
  have h : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
  simp only [AngleTorus.mk, Circle.coe_one, Complex.arg_one]
  push_cast
  field_simp
  ring

theorem mem_originCoord_target {w : ℂ} : w ∈ originCoord.target ↔ |w.re| < 2 ∧ |w.im| < 2 := by
  have h1 : w ∈ originCoord.target ↔ w ∈ ball (0 : ℂ) 4 ∧
      ((2 / π : ℝ) : ℂ)⁻¹ * w + 0 ∈ (chartAt ℂ (AngleTorus.mk 1 1)).target := by
    simp only [originCoord, scaledChart, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.ofSet_target, mem_inter_iff, mem_preimage]
    simp
  have h2 : ∀ z : ℂ, z ∈ (chartAt ℂ (AngleTorus.mk 1 1)).target ↔ |z.re| < π ∧ |z.im| < π :=
    fun z => by
      rw [abs_lt, abs_lt]
      exact Iff.rfl
  have h3 : ∀ r : ℝ, |(2 / π)⁻¹ * r| < π ↔ |r| < 2 := fun r => by
    rw [abs_mul, abs_of_pos (by positivity), inv_div, div_mul_eq_mul_div,
      div_lt_iff₀ two_pos, mul_lt_mul_iff_right₀ pi_pos]
  rw [h1, h2, add_zero, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.im_ofReal_mul, h3, h3,
    and_iff_right_iff_imp, mem_ball_zero_iff]
  rintro ⟨h4, h5⟩
  linarith [Complex.norm_le_abs_re_add_abs_im w]

/-- The torus with its coordinate at the origin. -/
def originCoordinates : BoundaryCoordinates AngleTorus 1 where
  point _ := AngleTorus.mk 1 1
  coord _ := originCoord
  coord_mem _ := scaledChart_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) 0 _
  point_mem _ := by
    have h := originCoord.map_target (mem_originCoord_target.2 (by simp : |(0 : ℂ).re| < 2 ∧ _))
    rwa [originCoord_symm, zero_div, torusMap, mul_zero, AngleTorus.proj, Complex.zero_re,
      Complex.zero_im, Circle.exp_zero] at h
  coord_point _ := by
    have h := originCoord.right_inv (mem_originCoord_target.2 (by simp : |(0 : ℂ).re| < 2 ∧ _))
    rwa [originCoord_symm, zero_div, torusMap, mul_zero, AngleTorus.proj, Complex.zero_re,
      Complex.zero_im, Circle.exp_zero] at h
  closedBall_subset _ w hw := mem_originCoord_target.2 (by
    rw [mem_closedBall_zero_iff] at hw
    exact ⟨by linarith [Complex.abs_re_le_norm w], by linarith [Complex.abs_im_le_norm w]⟩)
  pairwise_disjoint a b h := absurd (Subsingleton.elim a b) h

/-- Two tori, sewn along a circle about the origin. -/
abbrev SewnTori : Type := ConformalSewing originCoordinates 0 originCoordinates 0

section Sewn

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] {n : ℕ} {d : BoundaryCoordinates Y n} {j : Fin n}

/-- The inverse of a piece of a surface is a local diffeomorphism in the coordinates of the
plane. -/
theorem isLocalDiffeomorphAt_symm_torusMap {L : OpenPartialHomeomorph X AngleTorus}
    (hL : ∀ p, L ≫ₕ chartAt ℂ p ∈ atlas ℂ X) {z : ℂ} (hz : torusMap z ∈ L.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => L.symm (torusMap z)) z := by
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (torusMap z) ((2 * π : ℝ) * z)
    (mem_chart_source ℂ (torusMap z))
  have hT : Continuous fun z : ℂ => ((2 * π : ℝ) : ℂ) * z := by fun_prop
  have hA : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => ((2 * π : ℝ) : ℂ) * z + c) z := by
    refine Manifold.isLocalDiffeomorphAt_of_analyticAt (by fun_prop) ?_
    have h : HasDerivAt (fun z : ℂ => ((2 * π : ℝ) : ℂ) * z + c) (((2 * π : ℝ) : ℂ) * 1) z :=
      ((hasDerivAt_id z).const_mul _).add_const c
    rw [h.deriv, mul_one]
    exact Complex.ofReal_ne_zero.2 (by positivity)
  set e := L ≫ₕ chartAt ℂ (torusMap z)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ X := IsManifold.subset_maximalAtlas (hL _)
  have h1 : chartAt ℂ (torusMap z) (torusMap z) = ((2 * π : ℝ) : ℂ) * z + c := hc.self_of_nhds
  have h2 : ((2 * π : ℝ) : ℂ) * z + c ∈ e.symm.source := by
    rw [← h1]
    refine ⟨(chartAt ℂ (torusMap z)).map_source (mem_chart_source ℂ _), ?_⟩
    rwa [mem_preimage, (chartAt ℂ (torusMap z)).left_inv (mem_chart_source ℂ _)]
  have h3 := hA.comp 𝓘(ℝ, ℂ) X (Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn e.symm
    (contMDiffOn_symm_of_mem_maximalAtlas he) (contMDiffOn_of_mem_maximalAtlas he) h2)
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h3 ?_
  filter_upwards [hT.continuousAt.eventually hc, (AngleTorus.continuous_proj.comp
    hT).continuousAt.preimage_mem_nhds ((chartAt ℂ (torusMap z)).open_source.mem_nhds
      (mem_chart_source ℂ _))] with w hw hw'
  show L.symm ((chartAt ℂ (torusMap z)).symm (((2 * π : ℝ) : ℂ) * w + c)) = _
  rw [← hw]
  exact congrArg L.symm ((chartAt ℂ (torusMap z)).left_inv hw')

/-- The sewing removes only points of the squares. -/
theorem torusMap_mem_target (hd : ball 0 2 ⊆ (d.coord j).target) {z : ℂ} (hz : z ∈ holedPlane) :
    torusMap z ∈ (ConformalSewing.toLeft : OpenPartialHomeomorph
      (ConformalSewing originCoordinates 0 d j) AngleTorus).target := by
  rintro ⟨w, hw, h⟩
  obtain ⟨m, n, rfl⟩ := torusMap_eq_iff.1 ((originCoord_symm w).symm.trans h)
  have h1 : 1 / 2 < max |w.re| |w.im| := by
    have h2 := hz m n
    have h3 : w / 4 = ((1 / 4 : ℝ) : ℂ) * w := by push_cast; ring
    simp only [Complex.add_re, Complex.add_im, add_sub_cancel_right, h3, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h2
    exact lt_max_iff.2 (h2.imp (by intro h; linarith) (by intro h; linarith))
  have h2 : 1 / 2 < ‖w‖ :=
    h1.trans_le (max_le (Complex.abs_re_le_norm w) (Complex.abs_im_le_norm w))
  have h3 : 0 < ‖w‖ := by linarith
  refine hw.elim (norm_pos_iff.1 h3) fun h => h (hd (mem_ball_zero_iff.2 ?_))
  rw [norm_sewingRule, inv_lt_comm₀ h3 two_pos, inv_eq_one_div]
  exact h2

variable [RiemannSurface Y]

instance : RiemannSurface (ConformalSewing originCoordinates 0 d j) :=
  (ConformalSewing.sewnSurface originCoordinates 0 d j).2

/-- The coordinates of the torus in a surface sewn to it. -/
theorem isHoledTorus_toLeft_symm (hd : ball 0 2 ⊆ (d.coord j).target) : IsHoledTorus 𝓘(ℝ, ℂ)
    fun z => (ConformalSewing.toLeft : OpenPartialHomeomorph
      (ConformalSewing originCoordinates 0 d j) AngleTorus).symm (torusMap z) where
  isLocalDiffeomorphAt _ hz :=
    isLocalDiffeomorphAt_symm_torusMap (X := ConformalSewing originCoordinates 0 d j)
      (fun p => Or.inl ⟨chartAt ℂ p, chart_mem_atlas ℂ p, rfl⟩) (torusMap_mem_target hd hz)
  eq_iff _ _ hz hz' := (ConformalSewing.toLeft.symm.injOn.eq_iff (torusMap_mem_target hd hz)
    (torusMap_mem_target hd hz')).trans torusMap_eq_iff

end Sewn

theorem ball_subset_originCoord_target : ball 0 2 ⊆ originCoord.target := fun w hw => by
  rw [mem_ball_zero_iff] at hw
  exact mem_originCoord_target.2 ⟨(Complex.abs_re_le_norm w).trans_lt hw,
    (Complex.abs_im_le_norm w).trans_lt hw⟩

instance : CompactSpace SewnTori := ConformalSewing.compactSpace originCoordinates 0 _ 0

theorem isOfType_sewnTori : Surface.IsOfType SewnTori 2 0 0 :=
  have h : Surface.IsOfType AngleTorus 1 0 0 := Surface.isOfType_torus
  isOfType_conformalSewing h h originCoordinates 0 originCoordinates 0

/-- The coordinates of the first torus. -/
def upperTorus (z : ℂ) : SewnTori := ConformalSewing.toLeft.symm (torusMap z)

/-- The coordinates of the second torus. -/
def lowerTorus (z : ℂ) : SewnTori := ConformalSewing.toRight.symm (torusMap (conj z))


theorem conj_mem_holedPlane {z : ℂ} (hz : z ∈ holedPlane) : conj z ∈ holedPlane := fun m n => by
  have h := hz m (-n)
  rw [Complex.conj_re, Complex.conj_im, ← abs_neg (-z.im - n)]
  rw [Int.cast_neg] at h
  rwa [show -(-z.im - n) = z.im - -(n : ℝ) by ring]

theorem torusMap_conj_mem_target {z : ℂ} (hz : z ∈ holedPlane) : torusMap (conj z) ∈
    (ConformalSewing.toRight : OpenPartialHomeomorph SewnTori AngleTorus).target :=
  ⟨torusMap_mem_target ball_subset_originCoord_target (conj_mem_holedPlane hz), mem_univ _⟩

theorem conj_eq_add_iff {z z' : ℂ} :
    (∃ m n : ℤ, conj z' = conj z + ⟨m, n⟩) ↔ ∃ m n : ℤ, z' = z + ⟨m, n⟩ := by
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨m, -n, (starRingEnd ℂ).injective (h.trans ?_)⟩
    rw [map_add]
    congr 1
    simp [Complex.ext_iff]
  · rintro ⟨m, n, rfl⟩
    refine ⟨m, -n, ?_⟩
    rw [map_add]
    congr 1
    simp [Complex.ext_iff]

theorem isHoledTorus_upperTorus : IsHoledTorus 𝓘(ℝ, ℂ) upperTorus :=
  isHoledTorus_toLeft_symm ball_subset_originCoord_target

theorem isHoledTorus_lowerTorus : IsHoledTorus 𝓘(ℝ, ℂ) lowerTorus where
  isLocalDiffeomorphAt z hz :=
    (Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph z).comp 𝓘(ℝ, ℂ) SewnTori
      (isLocalDiffeomorphAt_symm_torusMap (X := SewnTori)
        (fun p => Or.inr ⟨chartAt ℂ p, chart_mem_atlas ℂ p, rfl⟩) (torusMap_conj_mem_target hz))
  eq_iff _ _ hz hz' := (ConformalSewing.toRight.symm.injOn.eq_iff (torusMap_conj_mem_target hz)
    (torusMap_conj_mem_target hz')).trans (torusMap_eq_iff.trans conj_eq_add_iff)

/-- Every point off the sewn disc has coordinates in the holed plane. -/
theorem exists_torusMap_eq {x : AngleTorus} (hx : x ∈ originCoordinates.discCompl 0) :
    ∃ z ∈ holedPlane, torusMap z = x := by
  obtain ⟨u, v⟩ := x
  have h1 : torusMap ((2 * π : ℝ)⁻¹ * (⟨(u : ℂ).arg, (v : ℂ).arg⟩ : ℂ)) = (u, v) := by
    have h : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    rw [torusMap, Complex.ofReal_inv, mul_inv_cancel_left₀ h, AngleTorus.proj, Circle.exp_arg,
      Circle.exp_arg]
    rfl
  set z : ℂ := (2 * π : ℝ)⁻¹ * (⟨(u : ℂ).arg, (v : ℂ).arg⟩ : ℂ)
  refine ⟨z, fun m n => ?_, h1⟩
  by_contra h
  rw [not_or, not_lt, not_lt, abs_le, abs_le] at h
  refine hx ⟨4 * (z - ⟨m, n⟩), mem_ball_zero_iff.2 ?_, ?_⟩
  · rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_mul, mul_pow, Complex.sq_norm (z - _),
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    norm_num
    nlinarith
  · show originCoord.symm _ = _
    rw [originCoord_symm, mul_div_cancel_left₀ _ (by norm_num), ← h1, torusMap_eq_iff]
    exact ⟨m, n, (sub_add_cancel _ _).symm⟩

theorem conj_ringInversion (w : ℂ) : conj (ringInversion w) = (4 * w)⁻¹ / 4 := by
  rw [ringInversion, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_inv (4 : ℂ) w,
    Complex.inv_def w]
  push_cast
  ring

/-- The gluing rule. -/
theorem upperTorus_eq_lowerTorus {w : ℂ} (hw : w ∈ gluingRing) :
    upperTorus w = lowerTorus (ringInversion w) := by
  have hw4 : 4 * w ∈ originCoord.target := by
    have h1 := max_lt_of_mem_gluingRing hw
    rw [mem_originCoord_target, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact ⟨by linarith [le_max_left |w.re| |w.im|], by linarith [le_max_right |w.re| |w.im|]⟩
  have h1 : originCoord.symm (4 * w) = torusMap w := by
    rw [originCoord_symm, mul_div_cancel_left₀ _ (by norm_num)]
  have h2 := torusMap_mem_target (d := originCoordinates) (j := 0) ball_subset_originCoord_target
    (gluingRing_subset_holedPlane hw)
  have h3 : ConformalSewing.toLeft (upperTorus w) = torusMap w :=
    ConformalSewing.toLeft.right_inv h2
  have h4 : torusMap w ∈ originCoord.source := h1 ▸ originCoord.map_target hw4
  have h5 : upperTorus w ∈
      (ConformalSewing.toRight : OpenPartialHomeomorph SewnTori AngleTorus).source := by
    by_contra h
    obtain ⟨x, hx, hx'⟩ := ConformalSewing.exists_eq_inl_of_notMem_toRight_source h
    refine hx' ?_
    have h6 : x.1 = torusMap w := by rw [← h3, hx]; rfl
    exact h6 ▸ h4
  obtain ⟨-, -, -, h6⟩ := ConformalSewing.toRight_eq_symm_inv_coord
    ⟨ConformalSewing.toLeft.map_target h2, h5⟩
  have h7 : originCoord (torusMap w) = 4 * w := by rw [← h1, originCoord.right_inv hw4]
  have h8 : ConformalSewing.toRight (upperTorus w) = torusMap (conj (ringInversion w)) := by
    rw [conj_ringInversion, ← originCoord_symm, ← h7, ← h3]
    exact h6
  rw [lowerTorus, ← h8, ConformalSewing.toRight.left_inv h5]

/-- **The sewn surface is a double torus.** -/
theorem isDoubleTorus_sewnTori : IsDoubleTorus 𝓘(ℝ, ℂ) upperTorus lowerTorus where
  isHoledTorus_up := isHoledTorus_upperTorus
  isHoledTorus_low := isHoledTorus_lowerTorus
  eq_iff z z' hz hz' := by
    have h1 := torusMap_mem_target (d := originCoordinates) (j := 0)
      ball_subset_originCoord_target hz
    have h2 := torusMap_conj_mem_target hz'
    refine ⟨fun h => ?_, ?_⟩
    · have h3 : ConformalSewing.toLeft (upperTorus z) = torusMap z :=
        ConformalSewing.toLeft.right_inv h1
      have h4 : ConformalSewing.toRight (upperTorus z) = torusMap (conj z') := by
        rw [h]
        exact ConformalSewing.toRight.right_inv h2
      have h5 : upperTorus z ∈
          (ConformalSewing.toRight : OpenPartialHomeomorph SewnTori AngleTorus).source := by
        rw [h]
        exact ConformalSewing.toRight.map_target h2
      obtain ⟨h6, h7, -, h8⟩ := ConformalSewing.toRight_eq_symm_inv_coord
        ⟨ConformalSewing.toLeft.map_target h1, h5⟩
      change ConformalSewing.toLeft (upperTorus z) ∈ originCoord.source at h6
      change originCoord (ConformalSewing.toLeft (upperTorus z)) ≠ 0 at h7
      change ConformalSewing.toRight (upperTorus z) = originCoord.symm
        (originCoord (ConformalSewing.toLeft (upperTorus z)))⁻¹ at h8
      rw [h3] at h6 h7 h8
      set w := originCoord (torusMap z) / 4 with hw
      have h9 : originCoord (torusMap z) = 4 * w := by rw [hw]; ring
      have h10 : torusMap w = torusMap z := by rw [hw, ← originCoord_symm, originCoord.left_inv h6]
      rw [h4, originCoord_symm, h9, ← conj_ringInversion] at h8
      obtain ⟨m, n, hm⟩ := torusMap_eq_iff.1 h10
      obtain ⟨m', n', hm'⟩ := conj_eq_add_iff.1 (torusMap_eq_iff.1 h8.symm)
      exact ⟨w, mem_gluingRing_of_mem_holedPlane (mem_holedPlane_of_add (hm ▸ hz))
        (mem_holedPlane_of_add (hm' ▸ hz')), m, n, m', n', hm, hm'⟩
    · rintro ⟨w, hw, m, n, m', n', rfl, rfl⟩
      rw [← (isHoledTorus_upperTorus.eq_iff w _ (gluingRing_subset_holedPlane hw) hz).2 ⟨m, n, rfl⟩,
        ← (isHoledTorus_lowerTorus.eq_iff (ringInversion w) _
          (gluingRing_subset_holedPlane (ringInversion_mem hw)) hz').2 ⟨m', n', rfl⟩]
      exact upperTorus_eq_lowerTorus hw
  exists_eq x := by
    refine Quot.inductionOn x ?_
    rintro (x | x)
    · obtain ⟨z, hz, h⟩ := exists_torusMap_eq x.2
      refine ⟨z, hz, Or.inl ?_⟩
      show ConformalSewing.toLeftInv (torusMap z) = _
      rw [h, ConformalSewing.toLeftInv_of_mem x.2]
      rfl
    · obtain ⟨z, hz, h⟩ := exists_torusMap_eq x.2
      refine ⟨conj z, conj_mem_holedPlane hz, Or.inr ?_⟩
      show ConformalSewing.swap.symm (ConformalSewing.toLeftInv (torusMap (conj (conj z)))) = _
      rw [Complex.conj_conj, h, ConformalSewing.toLeftInv_of_mem x.2]
      rfl

end FurtherProofs.PropertyP
