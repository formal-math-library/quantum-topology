/-
Variations of a cylindrical almost complex structure along a holomorphic map.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedStructure

/-!
# Variations along a holomorphic map

Where a holomorphic map is not tangent to the planes over the lines of the Reeb flow, its equation
changes when the cylindrical structure varies.  Near a point whose value is not close to other
values of the map, translations in the symplectisation admitted, the change is any vector of the
contact plane, cut off to any neighbourhood of the point.

## Main results

* `KnotContact.exists_cutoff`: fields that are cut off to neighbourhoods of a point.
* `KnotContact.IsContactVariation.contactPart_ne_zero`: the equation changes.
* `KnotContact.IsVariationFamily.exists_change`: the changes.
-/

open Set Metric Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {O : Set Phase} {J W : Phase → Phase →L[ℝ] Phase} {μ : ℕ → Phase → Phase →L[ℝ] Phase}

/-- If a field on an open set can be cut off to each neighbourhood of a point such that the results
are among some continuous fields, this can be done by fields with compact support. -/
theorem exists_cutoff {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Set ℂ}
    (hH : IsOpen H) {z : ℂ} (hz : z ∈ H) {f : ℂ → E} {G : ι → ℂ → E}
    (hG : ∀ t, ContinuousOn (G t) H)
    (h : ∀ B ∈ 𝓝 z, ∃ (β : ℂ → ℝ) (t : ι), (∀ y, 0 ≤ β y) ∧ 0 < β z ∧
      ∀ y ∈ H, (β y ≠ 0 → y ∈ B) ∧ β y • f y = G t y) {A : Set ℂ} (hA : A ∈ 𝓝 z) :
    ∃ β : ℂ → ℝ, (∀ y, 0 ≤ β y) ∧ 0 < β z ∧ Continuous (fun y => β y • f y) ∧
      HasCompactSupport (fun y => β y • f y) ∧ tsupport (fun y => β y • f y) ⊆ A ∧
        ∃ t, ∀ y ∈ H, β y • f y = G t y := by
  obtain ⟨r, hr, hrA⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem hA (hH.mem_nhds hz))
  obtain ⟨β, t, hβ, hβz, hβG⟩ := h _ (closedBall_mem_nhds z hr)
  have hB0 : ∀ y ∉ closedBall z r, (closedBall z r).indicator β y • f y = 0 := fun y hy => by
    rw [indicator_of_notMem hy, zero_smul]
  have hBH : ∀ y ∈ H, (closedBall z r).indicator β y • f y = G t y := fun y hy => by
    rw [indicator_apply_eq_self.2 fun hyr => by_contra fun h1 => hyr ((hβG y hy).1 h1),
      (hβG y hy).2]
  have hts : tsupport (fun y => (closedBall z r).indicator β y • f y) ⊆ closedBall z r :=
    closure_minimal (Function.support_subset_iff'.2 hB0) isClosed_closedBall
  refine ⟨(closedBall z r).indicator β, indicator_nonneg fun y _ => hβ y, ?_,
    continuous_iff_continuousAt.2 fun y => ?_, (isCompact_closedBall z r).of_isClosed_subset
      (isClosed_tsupport _) hts, hts.trans fun y hy => (hrA hy).1, t, hBH⟩
  · rwa [indicator_of_mem (mem_closedBall_self hr.le)]
  by_cases hy : y ∈ H
  · exact ((hG t).continuousAt (hH.mem_nhds hy)).congr
      (Filter.mem_of_superset (hH.mem_nhds hy) fun y hy => (hBH y hy).symm)
  · exact continuousAt_const.congr (f := fun _ => (0 : E)) (Filter.mem_of_superset
      (isClosed_closedBall.isOpen_compl.mem_nhds fun h1 => hy (hrA h1).2)
        fun y hy => (hB0 y hy).symm)

/-- Where a holomorphic map for a varied structure is not tangent to the Reeb plane, its equation
changes with the variation. -/
theorem IsContactVariation.contactPart_ne_zero (hJ : IsCylindrical J) (hW : IsContactVariation J W)
    {x A B : Phase} (hx : x.2 ≠ 0) (h : A + vary J W x B = 0) (hB : B ∉ reebPlane x) :
    contactPart x (A - J x B) ≠ 0 := fun h0 => hB <| by
  have h1 := (contactPart_eq_zero_iff hx).1 h0
  have h2 := ((hW.isContraction hJ hx).add_uncayley_eq_zero_iff A B).1 h
  rw [hW.apply_eq_zero hJ hx h1] at h2
  have h3 : B = (2⁻¹ : ℝ) • J x (A - J x B) := by
    rw [eq_neg_of_add_eq_zero_left h2, map_sub, map_neg, hJ.apply_apply x hx]
    module
  rw [h3]
  exact (reebPlane x).smul_mem _ (hJ.apply_mem_reebPlane hx h1)

/-- The sums of a family of contact variations vanish on the Reeb plane. -/
theorem IsVariationFamily.combine_apply_eq_zero (hJ : IsCylindrical J) (h : IsVariationFamily J O μ)
    (t : Parameters) {x v : Phase} (hx : x.2 ≠ 0) (hv : v ∈ reebPlane x) : combine μ t x v = 0 :=
  (h.hasSum t hx v).unique (by
    simpa only [(h.isContactVariation _).apply_eq_zero hJ hx hv, smul_zero] using hasSum_zero)

/-- **Variations along a holomorphic map.**  At a point where the map is not tangent to the Reeb
plane and that is apart from other points, the change of its equation is any vector of the contact
plane, cut off to any neighbourhood. -/
theorem IsVariationFamily.exists_change (hJ : IsCylindrical J) (h : IsVariationFamily J O μ)
    (hW : IsContactVariation J W) {u : ℂ → Phase} {H : Set ℂ} (hH : IsOpen H)
    (hu : ContDiffOn ℝ ∞ u H) (h0 : ∀ z ∈ H, (u z).2 ≠ 0) {z : ℂ} (hz : z ∈ H) (hzO : u z ∈ O)
    (hol : fderiv ℝ u z 1 + vary J W (u z) (fderiv ℝ u z Complex.I) = 0)
    (hzr : fderiv ℝ u z Complex.I ∉ reebPlane (u z))
    (hzA : ∀ A ∈ 𝓝 z, ∃ V ∈ 𝓝 (u z), ∀ y ∈ H, ∀ c > 0, scaleFibre c (u y) ∈ V → y ∈ A) {v : Phase}
    (hv : v ∈ contactSpace (u z)) :
    ∃ f : ℂ → Phase, ContinuousAt f z ∧ f z = v ∧ ∀ A ∈ 𝓝 z, ∃ β : ℂ → ℝ, (∀ y, 0 ≤ β y) ∧
      0 < β z ∧ Continuous (fun y => β y • f y) ∧ HasCompactSupport (fun y => β y • f y) ∧
      tsupport (fun y => β y • f y) ⊆ A ∧ ∃ t : Parameters, ∀ y ∈ H, β y • f y =
        (ContinuousLinearMap.id ℝ Phase - W (u y)).inverse (combine μ t (u y)
          (fderiv ℝ u y 1 - J (u y) (fderiv ℝ u y Complex.I))) := by
  have hHz := hH.mem_nhds hz
  have hx := h0 z hz
  set a : ℂ → Phase := fun y => fderiv ℝ u y 1 - J (u y) (fderiv ℝ u y Complex.I)
  have ha : ContinuousOn a H :=
    have h1 := hu.continuousOn_fderiv_of_isOpen hH (by simp)
    (h1.clm_apply continuousOn_const).sub ((hJ.contDiffOn.continuousOn.comp hu.continuousOn
      h0).clm_apply (h1.clm_apply continuousOn_const))
  set Q : ℂ → Phase →L[ℝ] Phase := fun y => (ContinuousLinearMap.id ℝ Phase - W (u y)).inverse
  have hQi {y : ℂ} (hy : y ∈ H) := (hW.isContraction hJ (h0 y hy)).isInvertible_sub
  have hQ : ContinuousOn Q H := fun y hy => by
    have h1 : ContinuousAt (fun y => ContinuousLinearMap.id ℝ Phase - W (u y)) y :=
      continuousAt_const.sub ((hW.contDiffOn.continuousOn.comp hu.continuousOn
        h0).continuousAt (hH.mem_nhds hy))
    exact (ContinuousAt.comp (f := fun y => ContinuousLinearMap.id ℝ Phase - W (u y))
      ((hQi hy).contDiffAt_map_inverse (n := 0)).continuousAt h1).continuousWithinAt
  have hWv := hW.mem_contact _ hx v
  obtain ⟨ν, hνc, hνv, hν⟩ := h.rich _ hzO _ (contactPart_mem_contactSpace hx (a z))
    (hW.contactPart_ne_zero hJ hx hol hzr) ((ContinuousLinearMap.id ℝ Phase - W (u z)) v)
    ⟨by simp [inner_sub_right, hv.1, hWv.1], by simp [inner_sub_right, hv.2, hWv.2]⟩
  have hνa : ν (u z) (a z) = (ContinuousLinearMap.id ℝ Phase - W (u z)) v := by
    obtain ⟨β, t, -, -, hβ, -, hβν⟩ := hν univ Filter.univ_mem
    have h1 := h.combine_apply_eq_zero hJ t hx (sub_contactPart_mem (u z) (a z))
    rw [hβν _ hx, smul_apply, map_sub, hνv] at h1
    exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left hβ.ne')
  refine ⟨fun y => Q y (ν (u y) (a y)), ?_, ?_, fun A hA => exists_cutoff hH hz
    (G := fun t y => Q y (combine μ t (u y) (a y))) (fun t => hQ.clm_apply
      (((h.contDiffOn_combine t).continuousOn.comp hu.continuousOn h0).clm_apply ha))
        (fun B hB => ?_) hA⟩
  · exact (hQ.continuousAt hHz).clm_apply ((ContinuousAt.comp (f := u) hνc
      (hu.continuousOn.continuousAt hHz)).clm_apply (ha.continuousAt hHz))
  · exact (congrArg (Q z) hνa).trans ((hQi hz).inverse_apply_self v)
  obtain ⟨V, hV, hVB⟩ := hzA B hB
  obtain ⟨β, t, -, hβ0, hβz, hβV, hβν⟩ := hν V hV
  refine ⟨β ∘ u, t, fun y => hβ0 _, hβz, fun y hy => ⟨fun h1 => ?_, ?_⟩⟩
  · obtain ⟨c, hc, hcV⟩ := hβV _ (h0 y hy) h1
    exact hVB y hy c hc hcV
  · rw [Function.comp_apply, hβν _ (h0 y hy), smul_apply, map_smul]

end KnotContact

end
