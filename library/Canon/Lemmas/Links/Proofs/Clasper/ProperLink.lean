/-
Links with arcs in the two parts of the library: which of them come from a link of a pattern.
-/
import Canon.Lemmas.Links.Proofs.Clasper.ComponentCurves
import Canon.Other.Proofs.Lemmas.FiniteType.Proper.Vassiliev
import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Germ
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Links with arcs and links of a pattern

A link of `Clasper.Link` ends in points near which some function cuts out the boundary at first
order.  The links of `Canon.ProperLink` that come from a link of a pattern are those for which this
holds at the ends.  In a manifold modelled on a half-space these are all links.  At a corner, where
the vectors tangent to the boundary span the tangent space, no link of a pattern ends.

## Main results

* `Published.Links.Goussarov.exists_type_toProperLink_eq_iff`: the links that come from a pattern.
* `Published.Links.Goussarov.hasBoundaryFunction_of_range_eq`: the boundary of a manifold modelled
  on a half-space.
* `Published.Links.Goussarov.not_hasBoundaryFunction_of_span_eq_top`: corners.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Filter Function

namespace Published.Links.Goussarov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] {a c : ℕ} {P : Fin a × Bool → M}

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
/-- Near the ends of a link of a pattern the boundary is cut out at first order. -/
theorem hasBoundaryFunction (γ : Clasper.Link J M P c) (e : Fin a × Bool) :
    HasBoundaryFunction J (P e) := by
  obtain ⟨i, b⟩ := e
  have hb : Clasper.fromEnd b 0 ∈ Icc (0 : ℝ) 1 := Clasper.fromEnd_mem_Icc (by simp)
  obtain ⟨f, hf, hf0, hne⟩ := γ.arc_transverse' i ⟨_, hb⟩ (Clasper.fromEnd_zero_mem b)
  have hP : γ.arc i ⟨_, hb⟩ = P (i, b) := by
    cases b
    · refine Eq.trans (congrArg _ (Subtype.ext ?_)) (γ.arc_zero i)
      simp [Clasper.fromEnd]
    · refine Eq.trans (congrArg _ (Subtype.ext ?_)) (γ.arc_one i)
      simp [Clasper.fromEnd]
  refine ⟨f, hf, hf0, fun h0 => hne ?_⟩
  rw [show (fun s => f (γ.arc i s)) = f ∘ γ.arc i from rfl,
    mfderiv_comp _ (hf.mdifferentiableAt (by simp))
      ((γ.arc_contMDiff i).mdifferentiableAt (by simp)), hP, h0]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold J ∞ M] in
/-- The points of a proper immersion do not depend on the choice of a parameter of a point. -/
theorem curvesOf_eq_of_sameParam {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M}
    (h : Canon.IsProperImmersionFamily J circle arc) {x y : Clasper.CurveParam a c}
    (hxy : Clasper.SameParam x y) : curvesOf circle arc x = curvesOf circle arc y := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩ <;> rcases y with ⟨i', t'⟩ | ⟨j', s'⟩
  · rw [Clasper.sameParam_inl_inl.1 hxy]
  · exact absurd hxy Clasper.not_sameParam_inl_inr
  · exact absurd hxy Clasper.not_sameParam_inr_inl
  · obtain ⟨h1, n, hn⟩ := isSame_toComponent_iff.2 hxy
    obtain rfl : j = j' := Sum.inl_injective h1
    simp only [toComponent_inr] at hn
    rw [curvesOf_inr, curvesOf_inr, hn]
    simpa using ((h.circle_periodic j).int_mul n ((2 * π)⁻¹ * s)).symm

/-- A link of `Canon.ProperLink` comes from a link of the pattern of its ends if the boundary is cut
out at first order there. -/
theorem exists_curves_eq (L : Canon.ProperLink J M c a)
    (hP : ∀ i b, L.arc i (Clasper.fromEnd b 0) = P (i, b)) (hb : ∀ e, HasBoundaryFunction J (P e)) :
    ∃ γ : Clasper.Link J M P c, γ.curves = curvesOf L.circle L.arc := by
  have h := L.isProperLinkFamily.toIsProperImmersionFamily
  refine Clasper.Link.exists_curves_eq (fun i => ?_) (fun j => ?_) (velocity_curvesOf_ne_zero h)
    (isProper_curvesOf h fun i b => hP i b ▸ hb _) (fun x y => ⟨fun h => ?_,
      curvesOf_eq_of_sameParam h⟩) fun i => ⟨?_, ?_⟩
  · exact (h.arc_smooth i).comp_contMDiff contMDiff_subtypeVal_Icc fun t => t.2
  · exact (h.circle_smooth j).comp (contDiff_const.mul contDiff_id).contMDiff
  · exact isSame_toComponent_iff.1
      (L.isSame_of_point_eq (isValid_toComponent x) (isValid_toComponent y) h)
  · simpa [Clasper.fromEnd] using hP i false
  · simpa [Clasper.fromEnd] using hP i true

/-- The curve system of a link, in the terms of `Canon.ProperLink`. -/
theorem curves_eq (γ : Clasper.Link J M P c) :
    γ.curves = curvesOf γ.toProperLink.circle γ.toProperLink.arc := by
  funext x
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · simp
  · simp only [Clasper.Link.curves_inr, curvesOf_inr, Clasper.Link.toProperLink_circle]
    rw [mul_inv_cancel_left₀ (by positivity : (2 * π : ℝ) ≠ 0)]

/-- Links with one curve system have one class. -/
theorem type_toProperLink {γ : Clasper.Link J M P c} {L : Canon.ProperLink J M c a}
    (h : γ.curves = curvesOf L.circle L.arc) : γ.toProperLink.type = L.type := by
  have h' : ∀ p : Canon.ComponentParam c a, p.IsValid →
      p.point γ.toProperLink.circle γ.toProperLink.arc = p.point L.circle L.arc := fun p hp => by
    rw [← curvesOf_ofComponent hp, ← curvesOf_ofComponent hp, ← h, curves_eq]
  exact Canon.ProperLink.type_congr (fun j t => h' (Sum.inl j, t) trivial)
    fun i t ht => h' (Sum.inr i, t) ht

/-- The links of `Canon.ProperLink` that come, up to isotopy, from a link of a pattern are those
with the ends of the pattern, if the boundary is cut out at first order there. -/
theorem exists_type_toProperLink_eq_iff (L : Canon.ProperLink J M c a) :
    (∃ γ : Clasper.Link J M P c, γ.toProperLink.type = L.type) ↔
      (∀ i b, L.arc i (Clasper.fromEnd b 0) = P (i, b)) ∧ ∀ e, HasBoundaryFunction J (P e) := by
  refine ⟨fun ⟨γ, h⟩ => ⟨fun i b => ?_, hasBoundaryFunction γ⟩, fun ⟨hP, hb⟩ => ?_⟩
  · have h1 := congrFun (congrArg Canon.ProperLinkType.ends h) i
    simp only [Canon.ProperLinkType.ends_type, Prod.mk.injEq] at h1
    cases b
    · simpa [Clasper.fromEnd, γ.arc_zero] using h1.1.symm
    · simpa [Clasper.fromEnd, γ.arc_one] using h1.2.symm
  · obtain ⟨γ, hγ⟩ := exists_curves_eq L hP hb
    exact ⟨γ, type_toProperLink hγ⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- At a corner the boundary is not cut out at first order. -/
theorem not_hasBoundaryFunction_of_span_eq_top {x : M} (hx : J.IsBoundaryPoint x)
    (h : Submodule.span ℝ {v : E | Canon.IsTangentToBoundary J x v} = ⊤) :
    ¬HasBoundaryFunction J x := by
  rintro ⟨f, hf, hf0, hne⟩
  exact hne (ContinuousLinearMap.coe_injective (LinearMap.ext_on h fun v hv =>
    Clasper.mfderiv_apply_eq_zero_of_isTangentToBoundary hx hf hf0 hv))

/-- In a manifold modelled on a half-space the boundary is cut out at first order everywhere. -/
theorem hasBoundaryFunction_of_range_eq {l : E →L[ℝ] ℝ} (hl : range J = {v | 0 ≤ l v}) {x : M}
    (hx : J.IsBoundaryPoint x) : HasBoundaryFunction J x := by
  set κ := extChartAt J x
  have hzero : ∀ y ∈ J.boundary M, y ∈ κ.source → l (κ y) = 0 := fun y hy hs => by
    have h0 : 0 ≤ l (κ y) := by
      have : κ y ∈ range J := mem_range_self _
      rwa [hl] at this
    refine h0.eq_of_not_lt' fun hlt => (J.isBoundaryPoint_iff_not_isInteriorPoint y).1 hy ?_
    rw [Canon.Skein.isInteriorPoint_iff_extChartAt hs]
    refine mem_interior.2 ⟨{v | 0 < l v}, fun v hv => ?_,
      isOpen_lt continuous_const l.continuous, hlt⟩
    rw [hl]
    exact (show 0 < l v from hv).le
  have hl0 : l ≠ 0 := by
    rintro rfl
    have h : range J = univ := by simp [hl]
    have hx' : κ x ∈ frontier (range J) := hx
    simp [h] at hx'
  let ψ : SmoothBumpFunction J x := Classical.arbitrary _
  have hf : ContMDiff J 𝓘(ℝ) ∞ fun y => ψ y • l (κ y) :=
    ψ.contMDiff_smul (l.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt)
  refine ⟨_, hf, fun y hy => ?_, fun h0 => hl0 ?_⟩
  · by_cases hs : y ∈ κ.source
    · simp only [hzero y hy hs, smul_zero]
    · have h : ψ y = 0 := notMem_support.1 fun h => hs <| by
        simpa [κ] using ψ.support_subset_source h
      simp only [h, zero_smul]
  · have h := (hf.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.2
    rw [h0] at h
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe] at h
    refine (J.uniqueDiffOn (κ x) (mem_range_self _)).eq l.hasFDerivWithinAt
      (HasFDerivWithinAt.congr_of_eventuallyEq h ?_ ?_)
    · have h1 := (continuousAt_extChartAt_symm (I := J) x).tendsto
      rw [extChartAt_to_inv] at h1
      filter_upwards [nhdsWithin_le_nhds (h1 ψ.eventuallyEq_one),
        extChartAt_target_mem_nhdsWithin x] with z hz hzt
      have hz' : ψ (κ.symm z) = 1 := hz
      show l z = ψ (κ.symm z) • l (κ (κ.symm z))
      rw [hz', one_smul, κ.right_inv hzt]
    · show l (κ x) = ψ (κ.symm (κ x)) • l (κ (κ.symm (κ x)))
      rw [κ.left_inv (mem_extChartAt_source x), ψ.eq_one, one_smul]

end Published.Links.Goussarov
