/-
Removing a loop from a smooth diagram, and its monogons, in terms of the points of the diagram.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.Resolution
import Canon.Lemmas.MarkedSurface.DiskBoundary
import Canon.Published2.MarkedSurface.LoopRemoval

/-!
# Loops and monogons

The proofs remove loops from smooth curve diagrams and look for their monogons; officially both
notions concern the set of points of a diagram.  For all smooth diagrams on a marked surface the two
versions agree.

## Main results

* `Published2.Links.MarkedSurface.isLoopRemoval_image_iff`;
* `Published2.Links.MarkedSurface.hasMonogon_image_iff`.
-/

open Set Topology Metric
open scoped Manifold
open Canon.MarkedSurface (CurveDiagram paramDomain innerDomain endParam)

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface} {D D' : CurveDiagram S}

/-- A point of a diagram which is not marked lies in the interior of the surface. -/
theorem isInteriorPoint_of_mem_image {x : S.carrier} (hx : x ∈ D.image) (hM : x ∉ S.marked) :
    (𝓡∂ 2).IsInteriorPoint x := by
  obtain ⟨i, t, ht, rfl⟩ := D.mem_image.1 hx
  refine D.isTransverse.isInteriorPoint ((Canon.MarkedSurface.mem_innerDomain_or_eq_endParam
    ht).resolve_right fun h => hM ((D.isTransverse.mem_marked_iff ht).2 h))

/-- **Removing a loop.**  For smooth diagrams `D` and `D'` on a marked surface and every number `k`:
`D'` is `D` without a loop that bounds a disc with `k` marked points, in the sense of the proofs,
exactly if this holds officially for their sets of points. -/
theorem isLoopRemoval_image_iff {k : ℕ} : CurveDiagram.IsLoopRemoval k D D' ↔
    Published2.MarkedSurface.IsLoopRemoval (S.marked : Set S.carrier) D.image D'.image k := by
  constructor
  · intro h
    obtain ⟨P, hk, hP, h⟩ := h.exists_image_isLoopRemoval
    exact ⟨P, by rw [← hP.cast_ncard_eq, hk], h⟩
  · rintro ⟨P, hk, B, C, ⟨f, hf, rfl, rfl⟩, hD, hd, rfl, hC⟩
    have hCM : ∀ x ∈ f '' {z | ‖(z : ℂ)‖ = 1}, x ∉ S.marked := fun x hx hM =>
      (hC.subset ⟨⟨image_subset_range _ _ hx, hM⟩, hx⟩).elim
    have hCD : f '' {z | ‖(z : ℂ)‖ = 1} ⊆ D.image := hD ▸ subset_union_right
    have hin : Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) (f '' {z | ‖(z : ℂ)‖ = 1}) :=
      (disjoint_image_iff hf.injective).2 (disjoint_left.2 fun z h h' => h.ne h')
    refine ⟨f, hf, hCD, fun x hx => ⟨isInteriorPoint_of_mem_image (hCD hx) (hCM x hx), hCM x hx⟩,
      ?_, ?_, ?_⟩
    · rw [hD]
      exact Disjoint.union_right ((disjoint_iff_inter_eq_empty.2 hd).mono_left
        (image_subset_range _ _)) hin
    · rw [← ENat.natCast_inj, ← hk, (S.marked.finite_toSet.inter_of_right _).cast_ncard_eq,
        Canon.MarkedSurface.image_univ_eq_circle_union f, union_inter_distrib_right,
        (disjoint_iff_inter_eq_empty.1 (disjoint_left.2 hCM) :
          f '' {z | ‖(z : ℂ)‖ = 1} ∩ (S.marked : Set S.carrier) = ∅), empty_union]
    · rw [hD, union_sdiff_right, sdiff_eq_left.2]
      exact ((disjoint_iff_inter_eq_empty.2 hd).mono_left (image_subset_range _ _)).symm

/-- The unit circle without a point is connected. -/
theorem isPreconnected_circle_diff (z₀ : closedBall (0 : ℂ) 1) (h0 : ‖(z₀ : ℂ)‖ = 1) :
    IsPreconnected ({z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} \ {z₀}) := by
  have hm : ∀ t : ℝ, (-z₀ * Complex.exp (t * Complex.I) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff, norm_mul, norm_neg, h0, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hz0 : (z₀ : ℂ) ≠ 0 := norm_pos_iff.1 (by rw [h0]; exact one_pos)
  convert (isPreconnected_Ioo (a := -Real.pi) (b := Real.pi)).image
    (fun t => (⟨_, hm t⟩ : closedBall (0 : ℂ) 1)) (by fun_prop) using 1
  ext z
  constructor
  · rintro ⟨hz : ‖(z : ℂ)‖ = 1, hne⟩
    have h1 : ‖-(z : ℂ) / z₀‖ = 1 := by rw [norm_div, norm_neg, hz, h0, div_one]
    have h2 := Complex.norm_mul_exp_arg_mul_I (-(z : ℂ) / z₀)
    rw [h1, Complex.ofReal_one, one_mul] at h2
    refine ⟨(-(z : ℂ) / z₀).arg, ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne
      fun h => hne (Subtype.ext ?_)⟩, Subtype.ext ?_⟩
    · rw [h, Complex.exp_pi_mul_I] at h2
      field_simp at h2
      exact (neg_injective h2).symm
    · show -(z₀ : ℂ) * Complex.exp _ = z
      rw [h2]
      field_simp
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, fun h => ?_⟩
    · show ‖-(z₀ : ℂ) * Complex.exp (t * Complex.I)‖ = 1
      rw [norm_mul, norm_neg, h0, Complex.norm_exp_ofReal_mul_I, one_mul]
    · have h2 : -(z₀ : ℂ) * Complex.exp (t * Complex.I) = z₀ := congrArg Subtype.val h
      have h3 := congrArg Complex.arg (mul_left_cancel₀ (neg_ne_zero.2 hz0)
        (h2.trans (by rw [neg_mul_neg, mul_one]) : _ = -(z₀ : ℂ) * -1))
      rw [Complex.arg_exp_mul_I, Complex.arg_neg_one, (toIocMod_eq_self _).2] at h3
      · exact ht.2.ne h3
      · exact ⟨ht.1, by linarith [ht.2]⟩

/-- An unmarked point of a curve is passed at an inner parameter. -/
theorem exists_innerDomain {x : S.carrier} {i : Fin D.numCurves} (hx : x ∈ D.component i)
    (hM : x ∉ S.marked) : ∃ t ∈ innerDomain (D.isArc i), D.curve i t = x := by
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨t, (Canon.MarkedSurface.mem_innerDomain_or_eq_endParam ht).resolve_right fun h =>
    hM ((D.isTransverse.mem_marked_iff ht).2 h), rfl⟩

/-- An unmarked point on two curves of a diagram is a crossing. -/
theorem mem_crossingPoints {x : S.carrier} {i j : Fin D.numCurves} (hi : x ∈ D.component i)
    (hj : x ∈ D.component j) (hij : j ≠ i) (hM : x ∉ S.marked) : x ∈ D.crossingPoints := by
  obtain ⟨s, hs, rfl⟩ := exists_innerDomain hi hM
  obtain ⟨t, ht, h⟩ := exists_innerDomain hj hM
  exact ⟨i, j, s, hs, t, ht, rfl, h, fun h => hij h.1.symm⟩

/-- **Circles in a diagram.**  If a diagram is made of the boundary circle of a disc and of a closed
set which meets the circle in marked points only, and if the circle without the marked points is
connected and not empty, then this part of the circle is the inner part of one curve of the diagram,
and no crossing lies on it. -/
theorem exists_curve_of_isDisk {B C K' : Set S.carrier} (hB : MarkedSurface.IsDisk B C)
    (hC : IsClosed C) (hK' : IsClosed K') (hD : D.image = K' ∪ C) (hCK : C ∩ K' ⊆ S.marked)
    (hA : IsPreconnected (C \ S.marked)) (hne : (C \ S.marked).Nonempty) :
    ∃ i, D.curve i '' innerDomain (D.isArc i) = C \ S.marked ∧
      ∀ x ∈ C \ S.marked, x ∉ D.crossingPoints := by
  have hcross : ∀ x ∈ C \ S.marked, x ∉ D.crossingPoints := fun x hx h => by
    obtain ⟨-, -, h⟩ := isCrossing_image_iff.2 h
    refine hB.not_planarAt_cross x (h.of_inter_eq hK'.isOpen_compl (fun h => hx.2 (hCK ⟨hx.1, h⟩))
      ?_)
    rw [hD, union_inter_distrib_right, inter_compl_self, empty_union]
  obtain ⟨x₁, hx₁⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hD ▸ .inr hx₁.1 : x₁ ∈ D.image)
  refine ⟨i, Subset.antisymm ?_ fun x hx => ?_, hcross⟩
  · -- the inner part of the curve is connected and stays on the circle
    have hI : IsPreconnected (innerDomain (D.isArc i)) := by
      cases D.isArc i
      exacts [isPreconnected_univ, isPreconnected_Ioo]
    have hsub := Canon.MarkedSurface.innerDomain_subset (D.isArc i)
    have hmem : D.curve i '' innerDomain (D.isArc i) ⊆ K' ∪ C :=
      image_subset_iff.2 fun r hr => hD.subset (D.apply_mem_image i (hsub hr))
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨by_contra fun hK => ?_, D.isTransverse.notMem_marked ht⟩
    obtain ⟨s, hs, e⟩ := exists_innerDomain hi hx₁.2
    obtain ⟨_, ⟨r, hr, rfl⟩, h1, h2⟩ := isPreconnected_closed_iff.1
      (hI.image _ ((D.isTransverse.continuousOn i).mono hsub)) K' C hK' hC hmem
      ⟨_, mem_image_of_mem _ ht, (hmem (mem_image_of_mem _ ht)).resolve_right hK⟩
      ⟨_, mem_image_of_mem _ hs, e ▸ hx₁.1⟩
    exact D.isTransverse.notMem_marked hr (hCK ⟨h2, h1⟩)
  · -- this part of the circle is connected and does not leave the curve
    refine exists_innerDomain (by_contra fun hxi => ?_) hx.2
    have hcov : C \ S.marked ⊆ D.component i ∪ ⋃ j ∈ ({i}ᶜ : Set _), D.component j := fun y hy => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hD ▸ .inr hy.1 : y ∈ D.image)
      by_cases h : k = i
      exacts [.inl (h ▸ hk), .inr (mem_biUnion (show k ∈ ({i}ᶜ : Set _) from h) hk)]
    obtain ⟨y, hy, hyi, hyj⟩ := isPreconnected_closed_iff.1 hA _ _
      (D.isCompact_component i).isClosed (isClosed_iUnion_of_finite fun j =>
        isClosed_iUnion_of_finite fun _ => (D.isCompact_component j).isClosed) hcov
      ⟨_, hx₁, hi⟩ ⟨x, hx, (hcov hx).resolve_left hxi⟩
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hyj
    exact hcross y hy (mem_crossingPoints hyi hyk hk hy.2)

/-- The boundary circle of a disc is closed and connected. -/
theorem isClosed_isPreconnected_circle {f : closedBall (0 : ℂ) 1 → S.carrier}
    (hf : IsEmbedding f) : IsClosed (f '' {z | ‖(z : ℂ)‖ = 1}) ∧
      IsPreconnected (f '' {z | ‖(z : ℂ)‖ = 1}) := by
  refine ⟨((isClosed_eq (by fun_prop) continuous_const).isCompact.image hf.continuous).isClosed,
    (IsInducing.subtypeVal.isPreconnected_image.1 ?_).image f hf.continuous.continuousOn⟩
  convert isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) 1 using 1
  ext z
  simp only [mem_image, mem_ofPred_eq, mem_sphere_zero_iff_norm]
  exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun h => ⟨⟨z, mem_closedBall_zero_iff.2 h.le⟩, h, rfl⟩⟩

/-- **Monogons.**  A smooth diagram on a marked surface has a monogon in the sense of the proofs
exactly if its set of points has one officially. -/
theorem hasMonogon_image_iff : D.HasMonogon ↔
    Published2.MarkedSurface.HasMonogon (S.marked : Set S.carrier) D.image := by
  refine ⟨fun h => h.image_hasMonogon, ?_⟩
  rintro ⟨B, C, K', p, hB, hK', hD, hBK, hBM, hpC⟩
  obtain ⟨f, hf, rfl, rfl⟩ := id hB
  obtain ⟨hCc, hcirc⟩ := isClosed_isPreconnected_circle hf
  set C := f '' {z | ‖(z : ℂ)‖ = 1} with hCdef
  have hCB : C ⊆ range f := image_subset_range _ _
  obtain ⟨z₀, hz₀, hzp⟩ := id hpC
  have hpM : p ∈ S.marked := (hBM.superset rfl).2
  have hCM : C \ S.marked = C \ {p} := by
    ext x
    exact and_congr_right fun hx => not_congr ⟨fun h => hBM.subset ⟨hCB hx, h⟩, fun h => h ▸ hpM⟩
  obtain ⟨i, hi, hcross⟩ := exists_curve_of_isDisk hB hCc hK' hD
    (fun x hx => (hBK ⟨hCB hx.1, hx.2⟩ : x = p) ▸ hpM) (by
      have h := (isPreconnected_circle_diff z₀ hz₀).image f hf.continuous.continuousOn
      rwa [image_sdiff hf.injective, image_singleton, hzp, ← hCM] at h) (by
      have h1 : ‖-(z₀ : ℂ)‖ = 1 := (norm_neg _).trans hz₀
      rw [hCM]
      refine ⟨f ⟨-z₀, mem_closedBall_zero_iff.2 h1.le⟩, ⟨_, h1, rfl⟩, fun h => ?_⟩
      have h2 : -(z₀ : ℂ) = z₀ := congrArg Subtype.val (hf.injective (h.trans hzp.symm))
      have h3 : (z₀ : ℂ) = 0 := by linear_combination -h2 / 2
      rw [h3, neg_zero, norm_zero] at h1
      exact zero_ne_one h1)
  rw [hCM] at hi hcross
  cases hia : D.isArc i
  · -- a loop would be the whole circle without the marked point
    rw [hia] at hi
    have hK : IsClosed (C \ {p}) := by
      have h := (D.isCompact_component i).isClosed
      rwa [CurveDiagram.component, hia, show paramDomain false = innerDomain false from rfl,
        hi] at h
    have hx := hi.subset (mem_image_of_mem _ (show (0 : ℝ) ∈ innerDomain false from trivial))
    obtain ⟨y, -, hy, rfl⟩ := isPreconnected_closed_iff.1 hcirc (C \ {p}) {p} hK isClosed_singleton
      (fun x hx => (em (x = p)).elim .inr fun h => .inl ⟨hx, h⟩) ⟨_, hx.1, hx⟩ ⟨p, hpC, rfl⟩
    exact absurd rfl hy.2
  · have hend : ∀ b, D.curve i (endParam b) = p := fun b => by
      refine hBM.subset ⟨hCB ?_, D.isTransverse.end_mem_marked hia b⟩
      have hc := D.isTransverse.continuousOn i
      rw [hia] at hc hi
      refine hCc.closure_subset (((mapsTo_iff_image_subset.2 hi.subset).mono_right
        sdiff_subset).closure_of_continuousOn ?_ ?_)
      all_goals rw [innerDomain, cond_true, closure_Ioo zero_ne_one]
      exacts [hc, Canon.MarkedSurface.endParam_mem_paramDomain b]
    have hp : p ∈ D.component i := ⟨endParam false,
      hia ▸ Canon.MarkedSurface.endParam_mem_paramDomain false, hend false⟩
    have hCi : C = D.component i := by
      refine Subset.antisymm (fun x hx => ?_) ?_
      · by_cases hxp : x = p
        · exact hxp ▸ hp
        · obtain ⟨t, ht, rfl⟩ := hi.superset ⟨hx, hxp⟩
          exact mem_image_of_mem _ (Canon.MarkedSurface.innerDomain_subset _ ht)
      · rintro _ ⟨t, ht, rfl⟩
        rcases Canon.MarkedSurface.mem_innerDomain_or_eq_endParam ht with h | ⟨-, b, rfl⟩
        exacts [(hi.subset (mem_image_of_mem _ h)).1, hend b ▸ hpC]
    refine ⟨i, hia, (hend false).trans (hend true).symm, fun j hj => ?_, f, hf, hCi, ?_⟩
    · refine disjoint_left.2 fun x hxj hx => hcross x ⟨hCi ▸ hx.1, fun h => hx.2 (h ▸ hpM)⟩
        (mem_crossingPoints hx.1 hxj hj hx.2)
    · rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ h
      have hzC : f z ∉ C := fun ⟨w, hw, e⟩ => (hf.injective e ▸ hz).ne hw
      have hzp : f z ≠ p := fun h => hzC (h ▸ hpC)
      rcases h with h | h
      · exact (hD.subset h).elim (fun h => hzp (hBK ⟨mem_range_self z, h⟩)) hzC
      · exact hzp (hBM.subset ⟨mem_range_self z, h⟩)

end Published2.Links.MarkedSurface
