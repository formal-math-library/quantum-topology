import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.Piece
import Canon.Lemmas.Manifold.OrientedBoundaryGerms
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PieceLift
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PuncturePolar

/-!
# Holes at marked points of the interior

A marked point in the interior of a marked surface comes to the boundary when an open disc is
removed whose rim runs through the point. An arc which leaves the point on the other side of the
tangent of the rim is an arc of the surface with the hole.

## Main definitions

* `Published.Links.IntegerLamination.rim`: the function which cuts out the disc.

## Main statements

* `Published.Links.IntegerLamination.exists_hole`
* `Published.Links.IntegerLamination.endVelocity_zero_ne`
-/

open Set Topology Real
open scoped Manifold ContDiff

namespace Published.Links.IntegerLamination

open Canon.MarkedSurface

variable {F M : Canon.MarkedSurface} (Q : PunctureChart M) {ρ : ℝ}

open Classical in
/-- The function which is negative in the open disc of radius `ρ` that touches the first axis from
below at the marked point. -/
noncomputable def rim (Q : PunctureChart M) (ρ : ℝ) (x : M.carrier) : ℝ :=
  if x ∈ range Q.toFun then ‖Q.coords x‖ ^ 2 + 2 * ρ * Q.coords x 1 else 1

theorem rim_apply (z : EuclideanSpace ℝ (Fin 2)) :
    rim Q ρ (Q.toFun z) = ‖z‖ ^ 2 + 2 * ρ * z 1 := by
  rw [rim, if_pos (mem_range_self z), PunctureChart.coords_toFun]

theorem rim_polar (r θ : ℝ) : rim Q ρ (Q.polar r θ) = r ^ 2 + 2 * ρ * (r * sin θ) := by
  rw [PunctureChart.polar, rim_apply, norm_polarPlane, sq_abs]
  simp [polarPlane, Canon.planePoint]

theorem contDiff_rim_apply (ρ : ℝ) :
    ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 + 2 * ρ * z 1 :=
  (contDiff_norm_sq ℝ).add (by fun_prop)

theorem contMDiffOn_rim (ρ : ℝ) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (rim Q ρ) (range Q.toFun) :=
  ((contDiff_rim_apply ρ).contMDiff.comp_contMDiffOn Q.coords.contMDiffOn_toFun).congr
    fun _ hx ↦ if_pos hx

/-- The points of the closed disc. -/
theorem exists_eq_of_rim_nonpos (hρ : 0 < ρ) {x : M.carrier} (hx : rim Q ρ x ≤ 0) :
    ∃ z, ‖z‖ ≤ 2 * ρ ∧ Q.toFun z = x := by
  by_cases h : x ∈ range Q.toFun
  · obtain ⟨z, rfl⟩ := h
    refine ⟨z, ?_, rfl⟩
    rw [rim_apply] at hx
    have h1 : |z 1| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z 1
    by_contra h2
    nlinarith [neg_abs_le (z 1), norm_nonneg z]
  · rw [rim, if_neg h] at hx
    norm_num at hx

theorem mem_nhds_of_rim_pos (hρ : 0 < ρ) {x : M.carrier} (hx : 0 < rim Q ρ x) :
    {y | 0 ≤ rim Q ρ y} ∈ 𝓝 x := by
  have h : {y | rim Q ρ y ≤ 0} = Q.toFun '' {z | ‖z‖ ^ 2 + 2 * ρ * z 1 ≤ 0} := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, -, rfl⟩ := exists_eq_of_rim_nonpos Q hρ hy
      exact ⟨z, (rim_apply Q z).symm.trans_le hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact (rim_apply Q z).trans_le hz
  have hc : IsClosed {y | rim Q ρ y ≤ 0} := by
    rw [h]
    refine (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * ρ)).of_isClosed_subset
      (isClosed_le (contDiff_rim_apply ρ).continuous continuous_const) fun z hz ↦ ?_).image
      Q.contMDiff.continuous).isClosed
    obtain ⟨w, hw, hwz⟩ := exists_eq_of_rim_nonpos Q hρ ((rim_apply Q z).trans_le hz)
    rw [← Q.injective hwz]
    simpa using hw
  exact Filter.mem_of_superset (hc.isOpen_compl.mem_nhds (not_le.2 hx)) fun y hy ↦
    (not_le.1 (show ¬rim Q ρ y ≤ 0 from hy)).le

/-- **The surface with a hole.** -/
theorem exists_hole (hρ : 0 < ρ) :
    ∃ (F : Canon.MarkedSurface) (f : F.carrier → M.carrier), IsPiece f ∧
      range f = {x | 0 ≤ rim Q ρ x} := by
  refine exists_isPiece ⟨isOpen_iff_mem_nhds.2 fun x hx ↦ ?_⟩ fun x hx ↦ ?_
  · have hx : rim Q ρ x < 0 := not_le.1 hx
    obtain ⟨z, -, rfl⟩ := exists_eq_of_rim_nonpos Q hρ hx.le
    have hc := ((contMDiffOn_rim Q ρ).continuousOn.continuousAt
      (Q.isOpenMap.isOpen_range.mem_nhds (mem_range_self z))).eventually (Iio_mem_nhds hx)
    exact hc.mono fun y hy ↦ not_le.2 hy
  · rcases (show 0 ≤ rim Q ρ x from hx).eq_or_lt with h0 | h0
    · obtain ⟨z, -, rfl⟩ := exists_eq_of_rim_nonpos Q hρ h0.symm.le
      refine Or.inr ⟨Q.isInteriorPoint z, rim Q ρ, range Q.toFun,
        Q.isOpenMap.isOpen_range.mem_nhds (mem_range_self z), contMDiffOn_rim Q ρ, h0.symm,
        fun hd ↦ ?_, fun y _ ↦ Iff.rfl⟩
      have hz : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 + 2 * ρ * z 1)
          (2 • innerSL ℝ z + (2 * ρ) • EuclideanSpace.proj (1 : Fin 2)) z :=
        (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul _)
      have hr := ((contMDiffOn_rim Q ρ).contMDiffAt (Q.isOpenMap.isOpen_range.mem_nhds
        (mem_range_self z))).mdifferentiableAt (by simp)
      have hc := hr.hasMFDerivAt.comp z ((Q.contMDiff z).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [hd, ContinuousLinearMap.zero_comp] at hc
      have he : ∀ w, (2 • innerSL ℝ z + (2 * ρ) • EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) w = 0 := DFunLike.congr_fun <|
        hz.unique ((hasMFDerivAt_iff_hasFDerivAt.1 hc).congr_of_eventuallyEq
          (.of_forall fun w ↦ (rim_apply Q w).symm))
      have e1 := he (EuclideanSpace.single 1 1)
      have e2 := he z
      simp [EuclideanSpace.inner_single_right] at e1 e2
      rw [rim_apply] at h0
      nlinarith
    · exact Or.inl (mem_nhds_of_rim_pos Q hρ h0)

variable {Q} in
/-- An arc which leaves the marked point on a ray above the first axis is transverse to the rim. -/
theorem endVelocity_zero_ne {f : F.carrier → M.carrier} (hf : IsPiece f)
    (hr : range f = {x | 0 ≤ rim Q ρ x}) (hρ : 0 < ρ) {c : ℝ → F.carrier}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (Icc 0 1)) {b : Bool}
    (hb : (𝓡∂ 2).IsBoundaryPoint (c (endParam b))) {σ θ : ℝ} (hσ : 0 < σ) (hθ : θ ∈ Ioo 0 π)
    (hray : ∀ᶠ u in 𝓝[≥] (0 : ℝ), f (c (orient (!b) u)) = Q.polar (σ * u) θ) :
    endVelocity F c b 0 ≠ 0 := by
  intro h0
  have hbI := endParam_mem_paramDomain b
  have h1 := hray.self_of_nhdsWithin (mem_Ici.2 le_rfl)
  rw [mul_zero, PunctureChart.polar_zero, orient_zero, Bool.not_not] at h1
  -- the function is differentiable on the surface with the hole, with its minimum on the rim
  have hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (rim Q ρ ∘ f) (c (endParam b)) := by
    refine MDifferentiableAt.comp (I' := 𝓡∂ 2) _ ?_ (hf.contMDiff.mdifferentiableAt (by simp))
    rw [h1]
    exact ((contMDiffOn_rim Q ρ).contMDiffAt (Q.isOpenMap.isOpen_range.mem_nhds
      (mem_range_self 0))).mdifferentiableAt (by simp)
  have hmin : ∀ y, (rim Q ρ ∘ f) (c (endParam b)) ≤ (rim Q ρ ∘ f) y := fun y ↦ by
    have hy : f y ∈ {x | 0 ≤ rim Q ρ x} := hr ▸ mem_range_self y
    rw [Function.comp_apply, h1, rim_apply]
    simpa using hy
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (rim Q ρ ∘ f) (c (endParam b))
  let B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (Icc 0 1) (endParam b)
  have hv : A (endVelocity F c b) = 0 := by
    let _ : ChartedSpace (EuclideanHalfSpace (1 + 1)) F.carrier := F.chartedSpace
    have hm : ∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ v 0 → 0 ≤ A v := fun v hv ↦
      Manifold.mfderiv_apply_nonneg_of_boundary_min (m := 1) hg hb hmin hv
    refine le_antisymm (neg_nonneg.1 ?_) (hm _ h0.ge)
    rw [← map_neg]
    exact hm _ (by simp [h0])
  have hgc : HasFDerivWithinAt (fun u ↦ rim Q ρ (f (c u))) (A ∘L B) (Icc 0 1) (endParam b) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (hg.hasMFDerivAt.comp_hasMFDerivWithinAt _
      ((hc _ hbI).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt)
  -- its derivative along the arc, computed in two ways
  have hd : HasDerivWithinAt (fun u ↦ rim Q ρ (f (c (orient (!b) u)))) 0 (Icc 0 1) 0 := by
    have h2 := hgc.hasDerivWithinAt
    rw [← Bool.not_not b, ← orient_zero] at h2
    have h3 := h2.comp (0 : ℝ) (hasDerivAt_orient (!b) 0).hasDerivWithinAt
      fun u hu ↦ orient_mem_Icc (!b) hu
    refine h3.congr_deriv ?_
    have h4 : endVelocity F c b = signOf (!b) • B 1 := by cases b <;> rfl
    rw [h4, map_smul, smul_eq_mul] at hv
    rw [mul_comm]
    exact hv
  have hd' : HasDerivWithinAt (fun u ↦ rim Q ρ (f (c (orient (!b) u)))) (2 * ρ * (σ * sin θ))
      (Icc 0 1) 0 := by
    have h2 : HasDerivAt (fun u ↦ (σ * u) ^ 2 + 2 * ρ * (σ * u * sin θ)) (2 * ρ * (σ * sin θ))
        0 := by
      have h3 : HasDerivAt (fun u ↦ σ * u) σ 0 := by simpa using (hasDerivAt_id 0).const_mul σ
      exact ((h3.fun_pow 2).fun_add ((h3.mul_const (sin θ)).const_mul (2 * ρ))).congr_deriv
        (by simp)
    refine h2.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_mono _ Icc_subset_Ici_self hray] with u hu
      rw [hu, rim_polar]
    · rw [orient_zero, Bool.not_not, h1, rim_apply]
      simp
  have := (uniqueDiffOn_Icc one_pos 0 (left_mem_Icc.2 zero_le_one)).eq_deriv _ hd hd'
  have := mul_pos hρ (mul_pos hσ (sin_pos_of_mem_Ioo hθ))
  linarith

/-- Homotopic arcs of the surface are isotopic if they do not have both ends at one marked point in
the interior. -/
def HomotopicArcsIsotopic (F : Canon.MarkedSurface) : Prop :=
  ∀ {E E' : CurveDiagram F} {k : Fin E.numCurves} {k' : Fin E'.numCurves} {K : ℝ × ℝ → F.carrier},
    IsSingleArc E k → IsSingleArc E' k' → IsInnerHomotopy (E.curve k) (E'.curve k') K →
      (E.curve k 0 = E.curve k 1 → E.curve k 0 ∈ F.boundary) → E.IsIsotopic E'

variable {Q} {D D' : CurveDiagram M} {i : Fin D.numCurves} {i' : Fin D'.numCurves}
  {H : ℝ × ℝ → M.carrier}

/-- **Arcs beside a hole.** Homotopic arcs are isotopic if this is so in the surface with a hole at
a marked point of the interior and the homotopy takes place beside the hole. -/
theorem isIsotopic_of_hole (hD : IsSingleArc D i) (hD' : IsSingleArc D' i')
    (h : IsInnerHomotopy (D.curve i) (D'.curve i') H) {r : ℝ} (hr : 0 < r)
    (hup : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∈ Q.toFun '' Metric.ball 0 r →
      ∃ a > 0, ∃ θ ∈ Ioo 0 π, H (s, t) = Q.polar a θ)
    (hray : ∀ b, D.curve i (endParam b) = Q.toFun 0 → ∃ σ > 0, ∃ θ ∈ Ioo 0 π,
      ∀ᶠ u in 𝓝[≥] (0 : ℝ), D.curve i (orient (!b) u) = Q.polar (σ * u) θ)
    (hray' : ∀ b, D'.curve i' (endParam b) = Q.toFun 0 → ∃ σ > 0, ∃ θ ∈ Ioo 0 π,
      ∀ᶠ u in 𝓝[≥] (0 : ℝ), D'.curve i' (orient (!b) u) = Q.polar (σ * u) θ)
    (hends : D.curve i 0 = D.curve i 1 → D.curve i 0 ∈ M.boundary ∨ D.curve i 0 = Q.toFun 0)
    (ih : ∀ F : Canon.MarkedSurface, ((F.marked : Set F.carrier) \ F.boundary).ncard <
      ((M.marked : Set M.carrier) \ M.boundary).ncard → HomotopicArcsIsotopic F) :
    D.IsIsotopic D' := by
  have hρ : 0 < r / 4 := by positivity
  obtain ⟨F, f, hf, hfr⟩ := exists_hole Q hρ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- inner points are off the hole
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, range f ∈ 𝓝 (H (s, t)) := fun s hs t ht ↦ by
    rw [hfr]
    refine mem_nhds_of_rim_pos Q hρ ?_
    by_contra hn
    obtain ⟨z, hz, hzx⟩ := exists_eq_of_rim_nonpos Q hρ (not_lt.1 hn)
    obtain ⟨a, ha, θ, hθ, hx⟩ := hup s hs t ht ⟨z, by simpa using hz.trans_lt (by linarith), hzx⟩
    rw [hx, rim_polar] at hn
    have := sin_pos_of_mem_Ioo hθ
    exact hn (by positivity)
  -- of the marked points, only the given one comes to the boundary
  have hQ : range f ∉ 𝓝 (Q.toFun 0) := fun hn ↦ by
    have hc : Continuous fun u ↦ Q.polar u (-(π / 2)) :=
      Q.contMDiff.continuous.comp (contDiff_polarPlane contDiff_id contDiff_const).continuous
    rw [hfr] at hn
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), 0 ≤ rim Q (r / 4) (Q.polar u (-(π / 2))) :=
      (hc.tendsto' 0 _ (Q.polar_zero _)).eventually hn
    obtain ⟨u, hu, hu'⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hρ)).exists
    rw [rim_polar, sin_neg, sin_pi_div_two] at hu
    nlinarith [hu'.1, hu'.2]
  have hmk : ∀ x ∈ M.marked, rim Q (r / 4) x ≤ 0 → x = Q.toFun 0 := fun x hx hx' ↦ by
    obtain ⟨z, -, rfl⟩ := exists_eq_of_rim_nonpos Q hρ hx'
    by_contra hne
    exact Q.notMem_marked (fun h ↦ hne (h ▸ rfl)) hx
  have hmem : ∀ x ∈ M.marked, x ∈ range f := fun x hx ↦ by
    rw [hfr]
    by_contra hn
    have hn : rim Q (r / 4) x < 0 := not_le.1 hn
    rw [hmk x hx hn.le, rim_apply] at hn
    simp at hn
  have hnear : ∀ x ∈ M.marked, range f ∉ 𝓝 x → x = Q.toFun 0 := fun x hx hn ↦
    hmk x hx (not_lt.1 fun h ↦ hn (hfr ▸ mem_nhds_of_rim_pos Q hρ h))
  have harc : ∀ {D : CurveDiagram M} {i : Fin D.numCurves}, IsSingleArc D i →
      (∀ t ∈ Ioo (0 : ℝ) 1, range f ∈ 𝓝 (D.curve i t)) →
      (∀ b, D.curve i (endParam b) = Q.toFun 0 → ∃ σ > 0, ∃ θ ∈ Ioo 0 π,
        ∀ᶠ u in 𝓝[≥] (0 : ℝ), D.curve i (orient (!b) u) = Q.polar (σ * u) θ) →
      ∃ (E : CurveDiagram F) (k : Fin E.numCurves), IsSingleArc E k ∧
        (∀ t ∈ Icc (0 : ℝ) 1, f (E.curve k t) = D.curve i t) ∧ D.image = f '' E.image := by
    intro D i hD hin hray
    have hm := D.isTransverse.end_mem_marked hD.isArc
    refine hf.exists_arc hD hin (fun b ↦ hmem _ (hm b)) fun c hc hce b hb hbd ↦ ?_
    obtain ⟨σ, hσ, θ, hθ, hr⟩ := hray b (hnear _ (hm b) hb)
    refine endVelocity_zero_ne hf hfr hρ hc hbd hσ hθ ?_
    filter_upwards [hr, Icc_mem_nhdsGE one_pos] with u hu hu1
    rw [hce _ (orient_mem_Icc _ hu1), hu]
  obtain ⟨E, k, hE, hEc, hEi⟩ := harc hD
    (fun t ht ↦ h.zero t (Ioo_subset_Icc_self ht) ▸ hin 0 h0 t ht) hray
  obtain ⟨E', k', hE', hEc', hEi'⟩ := harc hD'
    (fun t ht ↦ h.one t (Ioo_subset_Icc_self ht) ▸ hin 1 h1 t ht) hray'
  obtain ⟨K, hK⟩ := hf.exists_isInnerHomotopy h hin hEc hEc'
  refine hf.isIsotopic (ih F ?_ hE hE' hK fun he ↦ ?_) hEi hEi'
  · rw [← ncard_image_of_injective _ hf.isEmbedding.injective]
    refine ncard_lt_ncard ((ssubset_iff_of_subset ?_).2 ⟨Q.toFun 0, ⟨Q.zero_mem_marked, ?_⟩, ?_⟩)
      (M.marked.finite_toSet.sdiff)
    · rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩
      exact ⟨(hf.mem_marked_iff x).1 hx, fun h ↦ hxb ((hf.isBoundaryPoint_iff x).2 (Or.inl h))⟩
    · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (Q.isInteriorPoint 0)
    · rintro ⟨x, ⟨-, hxb⟩, hx⟩
      exact hxb ((hf.isBoundaryPoint_iff x).2 (Or.inr (hx ▸ hQ)))
  · have he' : D.curve i 0 = D.curve i 1 := by rw [← hEc 0 h0, he, hEc 1 h1]
    refine (hf.isBoundaryPoint_iff _).2 ?_
    rw [hEc 0 h0]
    exact (hends he').imp_right fun h ↦ by rwa [h]

end Published.Links.IntegerLamination
