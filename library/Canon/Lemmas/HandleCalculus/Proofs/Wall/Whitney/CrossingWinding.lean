/-
The winding of a map to the circle about a crossing.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Meridian.CircleMap
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Chart
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.PlaneLinear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The winding about a crossing

A map to the circle off two spheres which winds `ε` times about the meridians of the second
winds, on a small circle about a transverse crossing in a parallel of the first, `ε` times the
sign of the normal derivative.

## Main definitions

* `HandleCalculus.Wall.crossingNormal`: the normal coordinate in the second tube along a parallel
  of the first.

## Main results

* `HandleCalculus.Wall.exists_winding_crossing`: the winding about a crossing.
-/

open Set Function Filter Topology Metric Manifold
open Jordan (dir)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {M : ClosedFour} {F F' : SphereModel → M.carrier}

/-- The normal coordinate in the second tube of a point given by coordinates in the first. -/
def crossingNormal (F F' : SphereModel → M.carrier) (o o' : S2) (z : ℂ × ℂ) : ℂ :=
  (tubeCoords F' o' (chartTube F o z)).2

/-- The change of coordinates is smooth. -/
theorem contDiffAt_tubeCoords_chartTube (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    {o o' : S2} {z : ℂ × ℂ} (hz : chartTube F o z ∈ range (chartTube F' o')) :
    ContDiffAt ℝ ∞ (tubeCoords F' o' ∘ chartTube F o) z :=
  contMDiffAt_iff_contDiffAt.1 ((hF'.contMDiffAt_tubeCoords hz).comp z
    (hF.isLocalDiffeomorph_chartTube o z).contMDiffAt)

/-- Coordinates about a transverse crossing: a box in which the first is the normal coordinate
in the second tube and the second that in the first. -/
private theorem exists_crossingBox (hF : IsSphereTube M F) (hF' : IsSphereTube M F') {o o' : S2}
    {z₀ : ℂ} (h0 : chartTube F o (z₀, 0) ∈ sphereCore F')
    (hr : chartTube F o (z₀, 0) ∈ range (chartTube F' o')) {D : ℂ →L[ℝ] ℂ}
    (hD : HasFDerivAt (fun z => crossingNormal F F' o o' (z, 0)) D z₀) (hdet : D.det ≠ 0) :
    ∃ φ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ), (z₀, 0) ∈ φ.source ∧
      (∀ x ∈ φ.source, φ x = (crossingNormal F F' o o' x, x.2)) ∧
      φ (z₀, 0) = 0 ∧ ∀ x ∈ φ.source, chartTube F o x ∈ range (chartTube F' o') := by
  have hn0 : crossingNormal F F' o o' (z₀, 0) = 0 := by
    rw [crossingNormal, ← hF'.chartTube_mem_core_iff o', hF'.chartTube_tubeCoords hr]
    exact h0
  have hsm := contDiffAt_tubeCoords_chartTube hF hF' hr
  let Ψ : ℂ × ℂ → ℂ × ℂ := fun x => (crossingNormal F F' o o' x, x.2)
  have hΨ : ContDiffAt ℝ ∞ Ψ (z₀, 0) :=
    (contDiffAt_snd.comp _ hsm).prodMk contDiffAt_snd
  have hNd : HasFDerivAt (crossingNormal F F' o o')
      (fderiv ℝ (crossingNormal F F' o o') (z₀, 0)) (z₀, 0) :=
    ((contDiffAt_snd.comp _ hsm).differentiableAt (by simp)).hasFDerivAt
  let Dn := fderiv ℝ (crossingNormal F F' o o') (z₀, 0)
  have hinl : ∀ z, Dn (z, 0) = D z := fun z => by
    have hc : HasFDerivAt (fun z => crossingNormal F F' o o' (z, 0))
        (Dn.comp ((ContinuousLinearMap.id ℝ ℂ).prod 0)) z₀ :=
      HasFDerivAt.comp (g := crossingNormal F F' o o') (f := fun z : ℂ => (z, (0 : ℂ))) z₀ hNd
        ((hasFDerivAt_id z₀).prodMk (hasFDerivAt_const (0 : ℂ) z₀))
    rw [hD.unique hc]
    simp
  let L : ℂ × ℂ →L[ℝ] ℂ × ℂ := Dn.prod (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hL : Bijective L := by
    have hDi : Injective D := by
      intro a b hab
      exact (LinearMap.equivOfDetNeZero (D : ℂ →ₗ[ℝ] ℂ) hdet).injective hab
    have hLi : Injective L := (injective_iff_map_eq_zero L).2 fun x hx => by
      obtain ⟨z, v⟩ := x
      have h2 : v = 0 := congrArg Prod.snd hx
      subst h2
      have h1 : Dn (z, 0) = 0 := congrArg Prod.fst hx
      rw [hinl] at h1
      rw [hDi (h1.trans (map_zero D).symm), Prod.mk_zero_zero]
    exact ⟨hLi, LinearMap.injective_iff_surjective.1 hLi⟩
  let Le : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
    (LinearEquiv.ofBijective (L : _ →ₗ[ℝ] _) hL).toContinuousLinearEquiv
  have hst : HasStrictFDerivAt Ψ (Le : ℂ × ℂ →L[ℝ] ℂ × ℂ) (z₀, 0) :=
    hΨ.hasStrictFDerivAt' ((hNd.prodMk hasFDerivAt_snd).congr_fderiv rfl) (by simp)
  let S : Set (ℂ × ℂ) := chartTube F o ⁻¹' range (chartTube F' o')
  have hS : IsOpen S := (hF'.isOpen_range_chartTube o').preimage
    (hF.isLocalDiffeomorph_chartTube o).contMDiff.continuous
  let φ := (hst.toOpenPartialHomeomorph Ψ).restrOpen S hS
  refine ⟨φ, ⟨hst.mem_toOpenPartialHomeomorph_source, hr⟩, fun x _ => ?_, ?_, fun x hx => hx.2⟩
  · show (hst.toOpenPartialHomeomorph Ψ) x = _
    rw [hst.toOpenPartialHomeomorph_coe]
  · show (hst.toOpenPartialHomeomorph Ψ) (z₀, 0) = 0
    rw [hst.toOpenPartialHomeomorph_coe]
    simp [Ψ, hn0]

/-- A loop in a punctured disc followed by a map winds as the map times the directions. -/
private theorem degree_comp_punctured {k : ℂ → Circle} {η ρ : ℝ} (hρ : 0 < ρ) (hρη : ρ < η)
    (hk : ContinuousOn k (ball 0 η \ {0})) {c : C(Circle, ℂ)} (hc : ∀ u, c u ∈ ball 0 η \ {0})
    (hd : Continuous fun u => dir (c u)) (hkc : Continuous fun u => k (c u))
    (hkρ : Continuous fun u : Circle => k (ρ * u)) :
    Circle.degree ⟨_, hkc⟩ = Circle.degree ⟨_, hkρ⟩ * Circle.degree ⟨_, hd⟩ := by
  rw [← Circle.degree_comp]
  refine Circle.degree_eq_of_homotopic ⟨{
    toFun := fun q => k ((((1 - q.1) * ‖c q.2‖ + q.1 * ρ : ℝ) : ℂ) * dir (c q.2))
    continuous_toFun := hk.comp_continuous
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul
        (continuous_subtype_val.comp (hd.comp continuous_snd))) fun q => ?_
    map_zero_left := fun u => by
      simp [Jordan.norm_mul_dir (show c u ≠ 0 from (hc u).2)]
    map_one_left := fun u => by simp }⟩
  have h1 : ‖c q.2‖ < η := mem_ball_zero_iff.1 (hc q.2).1
  have h2 : 0 < ‖c q.2‖ := norm_pos_iff.2 (hc q.2).2
  have ht0 := q.1.2.1
  have ht1 := q.1.2.2
  have hpos : 0 < (1 - (q.1 : ℝ)) * ‖c q.2‖ + q.1 * ρ := by
    rcases ht1.lt_or_eq with h | h
    · nlinarith [mul_nonneg ht0 hρ.le, mul_pos (sub_pos.2 h) h2]
    · rw [h]; linarith
  refine ⟨?_, fun h0 => ?_⟩
  · rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
    rcases ht1.lt_or_eq with h | h
    · nlinarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 h), mul_le_mul_of_nonneg_left hρη.le ht0]
    · rw [h]; linarith
  · have := mul_eq_zero.1 (mem_singleton_iff.1 h0)
    exact this.elim (fun h => hpos.ne' (Complex.ofReal_eq_zero.1 h)) (Circle.coe_ne_zero _)

/-- A punctured transversal disc to the second sphere, off the first, carries `ε`. -/
private theorem exists_winding_transversal (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    {f : M.carrier → Circle} (hf : ContinuousOn f (sphereCore F ∪ sphereCore F')ᶜ) {ε : ℤ}
    (hw' : ∀ (x : S2) (r : ℝ), 0 < r →
      (∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ r → F' (x, w) ∉ sphereCore F) →
        Circle.winding (fun z => f (F' (x, planeVector z))) 0 r = ε)
    {o o' : S2} {φ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)}
    (hφ : ∀ x ∈ φ.source, φ x = (crossingNormal F F' o o' x, x.2))
    (hφr : ∀ x ∈ φ.source, chartTube F o x ∈ range (chartTube F' o'))
    {η : ℝ} (hbox : ball (0 : ℂ) η ×ˢ ball (0 : ℂ) η ⊆ φ.target) {v : ℂ} (hv0 : v ≠ 0)
    (hv : ‖v‖ < η) :
    ContinuousOn (fun w => f (chartTube F o (φ.symm (w, v)))) (ball 0 η \ {0}) ∧
    ∃ ρ, 0 < ρ ∧ ρ < η ∧ ∀ hc : Continuous fun u : Circle =>
      f (chartTube F o (φ.symm ((ρ : ℂ) * u, v))), Circle.degree ⟨_, hc⟩ = ε := by
  have hA := (hF.isLocalDiffeomorph_chartTube o).contMDiff.continuous
  have hA' := (hF'.isLocalDiffeomorph_chartTube o').contMDiff.continuous
  have hη : 0 < η := (norm_nonneg v).trans_lt hv
  -- the two cores in the box
  have hval : ∀ p ∈ ball (0 : ℂ) η ×ˢ ball (0 : ℂ) η,
      crossingNormal F F' o o' (φ.symm p) = p.1 ∧ (φ.symm p).2 = p.2 := fun p hp => by
    have h := φ.right_inv (hbox hp)
    rw [hφ _ (φ.map_target (hbox hp))] at h
    exact Prod.ext_iff.1 h
  have hoff : ∀ p ∈ ball (0 : ℂ) η ×ˢ ball (0 : ℂ) η, p.1 ≠ 0 → p.2 ≠ 0 →
      chartTube F o (φ.symm p) ∈ (sphereCore F ∪ sphereCore F')ᶜ := by
    rintro p hp h1 h2 (h | h)
    · exact h2 ((hval p hp).2.symm.trans ((hF.chartTube_mem_core_iff o).1 h))
    · rw [← hF'.chartTube_tubeCoords (hφr _ (φ.map_target (hbox hp))),
        hF'.chartTube_mem_core_iff] at h
      exact h1 ((hval p hp).1.symm.trans h)
  refine ⟨hf.comp ((hA.comp_continuousOn φ.continuousOn_symm).comp (by fun_prop)
    fun w hw => hbox ⟨hw.1, mem_ball_zero_iff.2 hv⟩) fun w hw =>
      hoff (w, v) ⟨hw.1, mem_ball_zero_iff.2 hv⟩ hw.2 hv0, ?_⟩
  -- the point of the second sphere under the disc
  have hp0 : ((0 : ℂ), v) ∈ ball (0 : ℂ) η ×ˢ ball (0 : ℂ) η :=
    ⟨mem_ball_self hη, mem_ball_zero_iff.2 hv⟩
  let x₁ := φ.symm (0, v)
  have hx₁s : x₁ ∈ φ.source := φ.map_target (hbox hp0)
  let a := (tubeCoords F' o' (chartTube F o x₁)).1
  have hy : chartTube F' o' (a, 0) = chartTube F o x₁ := by
    conv_rhs => rw [← hF'.chartTube_tubeCoords (hφr _ hx₁s)]
    exact congrArg _ (Prod.ext rfl (hval _ hp0).1.symm)
  let δ := min ‖v‖ (η - ‖v‖)
  have hδ : 0 < δ := lt_min (norm_pos_iff.2 hv0) (sub_pos.2 hv)
  let q : ℂ → ℂ × ℂ := fun w => tubeCoords F o (chartTube F' o' (a, w))
  have hAs : IsOpen (chartTube F o '' φ.source) :=
    (hF.isLocalDiffeomorph_chartTube o).isOpenMap _ φ.open_source
  have hcA : ContinuousOn (tubeCoords F o) (range (chartTube F o)) := fun y hy =>
    (hF.contMDiffAt_tubeCoords hy).continuousAt.continuousWithinAt
  -- the fibres near it
  have hnhd : ∀ᶠ w in 𝓝 (0 : ℂ), chartTube F' o' (a, w) ∈ chartTube F o '' φ.source ∧
      ‖(q w).2 - v‖ < δ ∧ ‖w‖ < η := by
    have hc : ContinuousAt (fun w : ℂ => chartTube F' o' (a, w)) 0 :=
      (hA'.comp (Continuous.prodMk_right a)).continuousAt
    have hy0 : chartTube F' o' (a, 0) ∈ chartTube F o '' φ.source := ⟨x₁, hx₁s, hy.symm⟩
    refine (hc.eventually (hAs.mem_nhds hy0)).and (Eventually.and ?_ ?_)
    · have hq : ContinuousAt q 0 :=
        ContinuousAt.comp (f := fun w : ℂ => chartTube F' o' (a, w))
        (hF.contMDiffAt_tubeCoords (image_subset_range _ _ hy0)).continuousAt hc
      have hq0 : (q 0).2 = v := by
        show (tubeCoords F o (chartTube F' o' (a, 0))).2 = v
        rw [hy, hF.tubeCoords_chartTube]
        exact (hval _ hp0).2
      have := (continuousAt_snd.comp hq).eventually (ball_mem_nhds _ hδ)
      filter_upwards [this] with w hw
      rw [dist_eq_norm, comp_apply, comp_apply, hq0] at hw
      exact hw
    · filter_upwards [ball_mem_nhds (0 : ℂ) hη] with w hw using mem_ball_zero_iff.1 hw
  obtain ⟨ρ₀, hρ₀, hρmem⟩ := nhds_basis_closedBall.eventually_iff.1 hnhd
  refine ⟨min ρ₀ (η / 2), lt_min hρ₀ (half_pos hη), (min_le_right _ _).trans_lt (half_lt_self hη),
    fun hc => ?_⟩
  set ρ := min ρ₀ (η / 2)
  have hρ : 0 < ρ := lt_min hρ₀ (half_pos hη)
  have hmem : ∀ w : ℂ, ‖w‖ ≤ ρ → q w ∈ φ.source ∧ chartTube F o (q w) = chartTube F' o' (a, w) ∧
      φ (q w) = (w, (q w).2) ∧ ‖(q w).2 - v‖ < δ ∧ ‖w‖ < η := by
    intro w hw
    obtain ⟨⟨x, hx, hxe⟩, h2, h3⟩ :=
      hρmem (mem_closedBall_zero_iff.2 (hw.trans (min_le_left _ _)))
    have hqx : q w = x := by
      rw [show q w = tubeCoords F o _ from rfl, ← hxe, hF.tubeCoords_chartTube]
    refine ⟨hqx ▸ hx, hqx ▸ hxe, ?_, h2, h3⟩
    rw [hφ _ (hqx ▸ hx)]
    refine Prod.ext ?_ rfl
    show (tubeCoords F' o' (chartTube F o (q w))).2 = w
    rw [hqx, hxe, hF'.tubeCoords_chartTube]
  have hvne : ∀ w : ℂ, ‖w‖ ≤ ρ → (q w).2 ≠ 0 := fun w hw h => by
    have := (hmem w hw).2.2.2.1
    rw [h, zero_sub, norm_neg] at this
    exact this.not_ge (min_le_left _ _)
  have hn : ∀ u : Circle, ‖(ρ : ℂ) * u‖ = ρ := fun u => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  -- the winding of the meridian
  have hd : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ ρ →
      F' (planeChart o' a, w) ∉ sphereCore F := fun w hw hwF => by
    obtain ⟨w', rfl⟩ := planeVector.surjective w
    rw [planeVector.norm_map] at hw
    change chartTube F' o' (a, w') ∈ sphereCore F at hwF
    rw [← (hmem w' hw).2.1, hF.chartTube_mem_core_iff] at hwF
    exact hvne w' hw hwF
  rw [← hw' (planeChart o' a) ρ hρ hd]
  have hcm : ContinuousOn (fun z => f (F' (planeChart o' a, planeVector z)))
      (sphere (0 : ℂ) ρ) := by
    refine hf.comp (hA'.comp (Continuous.prodMk_right a)).continuousOn fun z hz => ?_
    rw [mem_sphere_zero_iff_norm] at hz
    refine fun h => h.elim (fun h => hd _ (by rw [planeVector.norm_map, hz]) h) fun h => ?_
    change chartTube F' o' (a, z) ∈ sphereCore F' at h
    rw [hF'.chartTube_mem_core_iff] at h
    rw [show z = 0 from h, norm_zero] at hz
    exact hρ.ne hz
  rw [Circle.winding_eq_degree hρ.le hcm]
  have hqc : Continuous fun u : Circle => q (ρ * u) := by
    refine hcA.comp_continuous (hA'.comp (by fun_prop)) fun u => ?_
    rw [← (hmem _ (hn u).le).2.1]
    exact mem_range_self _
  refine Circle.degree_eq_of_homotopic ⟨{
    toFun := fun p => f (chartTube F o (φ.symm
      ((ρ : ℂ) * p.2, (1 - p.1 : ℂ) * v + (p.1 : ℂ) * (q (ρ * p.2)).2)))
    continuous_toFun := hf.comp_continuous (hA.comp (φ.continuousOn_symm.comp_continuous
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).prodMk
        (Continuous.add (by fun_prop) ((by fun_prop : Continuous fun p : unitInterval × Circle =>
          ((p.1 : ℝ) : ℂ)).mul (continuous_snd.comp (hqc.comp continuous_snd)))))
      fun p => hbox ?_)) fun p => hoff _ ?_ ?_ ?_
    map_zero_left := fun u => by simp [ρ]
    map_one_left := fun u => by
      obtain ⟨hs, he, hφq, -, -⟩ := hmem ((ρ : ℂ) * u) (hn u).le
      show f (chartTube F o (φ.symm (_, _))) = f (chartTube F' o' (a, 0 + (ρ : ℂ) * u))
      rw [zero_add, ← he]
      congr 2
      conv_rhs => rw [← φ.left_inv hs, hφq]
      simp }⟩
  all_goals
    have hδv := (hmem ((ρ : ℂ) * p.2) (hn p.2).le).2.2.2.1
    set v' := (q ((ρ : ℂ) * p.2)).2
    have he : ‖(1 - (p.1 : ℝ) : ℂ) * v + (p.1 : ℂ) * v' - v‖ < δ := by
      rw [show (1 - (p.1 : ℝ) : ℂ) * v + (p.1 : ℂ) * v' - v = (p.1 : ℂ) * (v' - v) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg p.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans_lt hδv
    have hbx : ((ρ : ℂ) * p.2, (1 - p.1 : ℂ) * v + (p.1 : ℂ) * v') ∈
        ball (0 : ℂ) η ×ˢ ball (0 : ℂ) η := by
      refine ⟨mem_ball_zero_iff.2 (hmem _ (hn p.2).le).2.2.2.2, mem_ball_zero_iff.2 ?_⟩
      have := norm_le_norm_add_norm_sub' ((1 - p.1 : ℂ) * v + (p.1 : ℂ) * v') v
      linarith [min_le_right ‖v‖ (η - ‖v‖)]
  · exact hbx
  · exact hbx
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Circle.coe_ne_zero _)
  · intro h
    replace h : (1 - (p.1 : ℝ) : ℂ) * v + (p.1 : ℂ) * v' = 0 := h
    rw [h, zero_sub, norm_neg] at he
    exact he.not_ge (min_le_left _ _)

/-- **The winding about a transverse crossing**: on every small enough circle, in every parallel
close enough, it is `ε` times the sign of the normal derivative. -/
theorem exists_winding_crossing (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    {f : M.carrier → Circle} (hf : ContinuousOn f (sphereCore F ∪ sphereCore F')ᶜ) {ε : ℤ}
    (hw' : ∀ (x : S2) (r : ℝ), 0 < r →
      (∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ r → F' (x, w) ∉ sphereCore F) →
        Circle.winding (fun z => f (F' (x, planeVector z))) 0 r = ε)
    {o o' : S2} {z₀ : ℂ} (h0 : chartTube F o (z₀, 0) ∈ sphereCore F')
    (hr : chartTube F o (z₀, 0) ∈ range (chartTube F' o')) {D : ℂ →L[ℝ] ℂ}
    (hD : HasFDerivAt (fun z => crossingNormal F F' o o' (z, 0)) D z₀) (hdet : D.det ≠ 0) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ᶠ v in 𝓝[≠] (0 : ℂ),
      Circle.winding (fun z => f (chartTube F o (z, v))) z₀ r = ε * planeSign D := by
  obtain ⟨φ, hz₀, hφ, hφ0, hφr⟩ := exists_crossingBox hF hF' h0 hr hD hdet
  have hn0 : crossingNormal F F' o o' (z₀, 0) = 0 :=
    congrArg Prod.fst ((hφ _ hz₀).symm.trans hφ0)
  -- a box
  obtain ⟨η, hη, hbox⟩ : ∃ η > 0, ball (0 : ℂ) η ×ˢ ball (0 : ℂ) η ⊆ φ.target := by
    obtain ⟨η, hη, h⟩ := Metric.isOpen_iff.1 φ.open_target 0 (hφ0 ▸ φ.map_source hz₀)
    exact ⟨η, hη, by rwa [ball_prod_same, Prod.mk_zero_zero]⟩
  -- the bound of the derivative
  obtain ⟨K, hK, hKD⟩ := (D : ℂ →ₗ[ℝ] ℂ).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (LinearMap.equivOfDetNeZero (D : ℂ →ₗ[ℝ] ℂ) hdet).injective)
  let c : ℝ := (K : ℝ)⁻¹
  have hc : 0 < c := inv_pos.2 (NNReal.coe_pos.2 hK)
  have hcD : ∀ x, c * ‖x‖ ≤ ‖D x‖ := fun x => by
    have := hKD.le_mul_dist x 0
    simp only [dist_zero_right, map_zero, ContinuousLinearMap.coe_coe] at this
    rw [inv_mul_le_iff₀ (NNReal.coe_pos.2 hK)]
    exact this
  obtain ⟨r₁, hr₁, hsmall⟩ := nhds_basis_closedBall.eventually_iff.1
    ((hD.isLittleO.def (half_pos hc)).and ((φ.open_source.preimage
      (Continuous.prodMk_left (0 : ℂ))).eventually_mem hz₀))
  have hD' : 0 < ‖D‖ + c := add_pos_of_nonneg_of_pos (norm_nonneg _) hc
  let r₀ := min r₁ (η / (2 * (‖D‖ + c)))
  refine ⟨r₀, lt_min hr₁ (div_pos hη (by positivity)), fun r hr0 hrr => ?_⟩
  -- parallels close enough
  let O : Set (ℂ × ℂ) := φ.source ∩ (fun x => ((φ x).1 - D (x.1 - z₀), x.2)) ⁻¹'
    (ball 0 (c * r) ×ˢ ball 0 η)
  have hO : IsOpen O :=
    ((continuous_fst.comp_continuousOn φ.continuousOn).sub
      (D.continuous.comp (continuous_fst.sub continuous_const)).continuousOn).prodMk
        continuous_snd.continuousOn |>.isOpen_inter_preimage φ.open_source
          (isOpen_ball.prod isOpen_ball)
  have hsub : sphere z₀ r ×ˢ {(0 : ℂ)} ⊆ O := by
    rintro ⟨z, v⟩ ⟨hz, hv⟩
    obtain rfl : v = 0 := hv
    obtain ⟨hb, hs⟩ := hsmall (sphere_subset_closedBall.trans
      (closedBall_subset_closedBall (hrr.trans (min_le_left _ _))) hz)
    have hs' : ((z, 0) : ℂ × ℂ) ∈ φ.source := hs
    refine ⟨hs', ?_, mem_ball_self hη⟩
    rw [mem_sphere_iff_norm] at hz
    change ‖crossingNormal F F' o o' (z, 0) - crossingNormal F F' o o' (z₀, 0) - D (z - z₀)‖ ≤
      c / 2 * ‖z - z₀‖ at hb
    rw [mem_ball_zero_iff]
    show ‖(φ (z, 0)).1 - D (z - z₀)‖ < c * r
    rw [hφ _ hs']
    rw [hn0, sub_zero, hz] at hb
    exact hb.trans_lt ((mul_lt_mul_iff_left₀ hr0).2 (half_lt_self hc))
  obtain ⟨U, V, -, hV, hU, hV0, hUV⟩ :=
    generalized_tube_lemma (isCompact_sphere z₀ r) isCompact_singleton hO hsub
  filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds (hV0 rfl)), self_mem_nhdsWithin] with v hvV hv0
  have hvne : v ≠ 0 := hv0
  have hin : ∀ u : Circle, ((z₀ + (r : ℂ) * u, v) : ℂ × ℂ) ∈ O := fun u =>
    hUV (mk_mem_prod (hU (Circle.add_mul_mem_sphere hr0.le u)) hvV)
  have hv : ‖v‖ < η := mem_ball_zero_iff.1 (hin 1).2.2
  obtain ⟨hh, ρ, hρ, hρη, hdeg⟩ := exists_winding_transversal hF hF' hf hw' hφ hφr hbox hvne hv
  -- the loop of normal coordinates
  let w : C(Circle, ℂ) := ⟨fun u => (φ (z₀ + (r : ℂ) * u, v)).1,
    continuous_fst.comp (φ.continuousOn.comp_continuous (by fun_prop) fun u => (hin u).1)⟩
  have hnu : ∀ u : Circle, ‖(r : ℂ) * u‖ = r := fun u => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hclose : ∀ u : Circle, ‖w u - D ((r : ℂ) * u)‖ < c * r := fun u => by
    have := (hin u).2.1
    simpa [w] using this
  have hne : ∀ (t : unitInterval) (u : Circle),
      (1 - t : ℂ) * w u + (t : ℂ) * D ((r : ℂ) * u) ≠ 0 := fun t u h => by
    have h1 := hcD ((r : ℂ) * u)
    rw [hnu] at h1
    have e : D ((r : ℂ) * u) = (1 - (t : ℝ) : ℂ) * (D ((r : ℂ) * u) - w u) := by
      linear_combination h
    rw [e, norm_mul, norm_sub_rev (D _) (w u)] at h1
    have ht : ‖(1 - (t : ℝ) : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      linarith [t.2.1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt (hclose u)).not_ge h1
  have hwη : ∀ u, w u ∈ ball (0 : ℂ) η \ {0} := fun u => by
    refine ⟨mem_ball_zero_iff.2 ?_, fun h => hne 0 u (by simp [show w u = 0 from h])⟩
    have h1 : ‖D ((r : ℂ) * u)‖ ≤ ‖D‖ * r := (D.le_opNorm _).trans_eq (by rw [hnu])
    have h2 := norm_le_norm_add_norm_sub' (w u) (D ((r : ℂ) * u))
    have h3 : r * (2 * (‖D‖ + c)) ≤ η :=
      (le_div_iff₀ (by positivity)).1 (hrr.trans (min_le_right _ _))
    nlinarith [hclose u]
  have hd : Continuous fun u => dir (w u) :=
    Jordan.continuousOn_dir.comp_continuous w.continuous fun u => (hwη u).2
  have hkρ : Continuous fun u : Circle => f (chartTube F o (φ.symm ((ρ : ℂ) * u, v))) :=
    hh.comp_continuous (by fun_prop) fun u => ⟨mem_ball_zero_iff.2 (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      exact hρη), mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Circle.coe_ne_zero _)⟩
  have hloop : ∀ u : Circle, φ.symm (w u, v) = (z₀ + (r : ℂ) * u, v) := fun u => by
    conv_rhs => rw [← φ.left_inv (hin u).1]
    congr 1
    exact Prod.ext rfl (by rw [hφ _ (hin u).1])
  have hcont : Continuous fun u : Circle => f (chartTube F o (z₀ + (r : ℂ) * u, v)) := by
    have := hh.comp_continuous w.continuous hwη
    simpa only [hloop, comp_def] using this
  rw [Circle.winding, dif_pos hcont]
  have key := degree_comp_punctured hρ hρη hh hwη hd (hh.comp_continuous w.continuous hwη) hkρ
  rw [hdeg hkρ] at key
  have hDc : Continuous fun u : Circle => dir (D u) :=
    Jordan.continuousOn_dir.comp_continuous (D.continuous.comp continuous_subtype_val) fun u h =>
      Circle.coe_ne_zero u ((LinearMap.equivOfDetNeZero (D : ℂ →ₗ[ℝ] ℂ) hdet).injective
        (h.trans (map_zero D).symm))
  have hdir : Circle.degree (⟨_, hd⟩ : C(Circle, Circle)) = Circle.degree ⟨_, hDc⟩ :=
    Circle.degree_eq_of_homotopic ⟨{
      toFun := fun q => dir ((1 - q.1 : ℂ) * w q.2 + (q.1 : ℂ) * D ((r : ℂ) * q.2))
      continuous_toFun := Jordan.continuousOn_dir.comp_continuous (by fun_prop)
        fun q => hne q.1 q.2
      map_zero_left := fun u => by simp
      map_one_left := fun u => by
        have hDu : D (u : ℂ) ≠ 0 := fun h => Circle.coe_ne_zero u
          ((LinearMap.equivOfDetNeZero (D : ℂ →ₗ[ℝ] ℂ) hdet).injective (h.trans (map_zero D).symm))
        have : D ((r : ℂ) * u) = (r : ℂ) * D u := by
          rw [← Complex.real_smul, map_smul, Complex.real_smul]
        simp only [Set.Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul, zero_add, one_mul,
          ContinuousMap.coe_mk, this]
        rw [← Jordan.norm_mul_dir hDu, ← mul_assoc, ← Complex.ofReal_mul,
          Jordan.dir_ofReal_mul (mul_pos hr0 (norm_pos_iff.2 hDu)),
          Jordan.dir_ofReal_mul (norm_pos_iff.2 hDu)] }⟩
  rw [hdir, degree_dir_eq_planeSign hdet] at key
  rw [← key]
  congr 1
  exact ContinuousMap.ext fun u => by simp [hloop]

end HandleCalculus.Wall
