/-
Bends of sides, their complements, and bends in the surgered manifold.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.BendNode
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTube
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BendOff

/-!
# Bends of sides

A bend of a side is a side.  The complements of the closures of a bend are a bend, by the linear map
that turns the model round.  Bends off a tube are bends in the surgered manifold.

## Main results

* `FurtherProofs.ContactClass.isSide_of_isBendOff`;
* `FurtherProofs.ContactClass.isBendOff_compl_closure`;
* `FurtherProofs.ContactClass.isBendOff_preimage`.
-/

open Set Filter Metric FloerAnalysis Canon
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

open BirthModel Bridge.Stable

/-- A bend of a side is a side. -/
theorem isSide_of_isBendOff {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {U V A : Set M.carrier} (hU : MOV.IsSide U) (h : HandleCalculus.IsBendOff A U V) :
    MOV.IsSide V := by
  obtain ⟨N, hN⟩ := hU
  obtain ⟨ψ, hψ, -, hb⟩ := h
  obtain ⟨N', -, hN'⟩ := IsBend.exists_node hN ⟨ψ, hψ, hb⟩
  exact ⟨N', hN'.symm⟩

section Closure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- In a chart in which a set is the negative side of a function with regular zeros, its closure is
where the function is at most zero. -/
theorem mem_closure_iff_le {U : Set M} {ψ : OpenPartialHomeomorph M Space}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {L : Space → ℝ} (hL : ContDiff ℝ ∞ L)
    (hd : ∀ y, L y = 0 → fderiv ℝ L y ≠ 0) (hin : ∀ x ∈ ψ.source, x ∈ U ↔ L (ψ x) < 0) {x : M}
    (hx : x ∈ ψ.source) : x ∈ closure U ↔ L (ψ x) ≤ 0 := by
  rw [closure_eq_self_union_frontier, mem_union, hin x hx, le_iff_lt_or_eq]
  refine or_congr_right ⟨apply_eq_zero_of_mem_frontier hL.continuous hin hx, fun h0 => ?_⟩
  obtain ⟨e, -, hxe, hex, hsub, he⟩ :=
    exists_chart_coord hψ isOpen_univ hL.contDiffOn hx (mem_univ _) h0 (hd _ h0)
  exact mem_frontier_of_apply_eq_zero (fun y hy => by rw [he y hy]; exact hin y (hsub hy)) hxe
    (by simp [hex])

/-- The complements of the closures of a bend are a bend. -/
theorem isBendOff_compl_closure [T2Space M] {U V A : Set M} (h : HandleCalculus.IsBendOff A U V) :
    HandleCalculus.IsBendOff A (closure U)ᶜ (closure V)ᶜ := by
  obtain ⟨ψ, hψ, hA, hball, hin, hout⟩ := h
  let τ : Space ≃ₗᵢ[ℝ] Space := swapYZ.trans (.neg ℝ)
  have hflat (p : Space) : flat 1 (-1) (τ p) = -flat 1 (-1) p := by
    rw [← flat_swapYZ (-1) 1 p, show τ p = -swapYZ p from rfl]
    simp only [flat, PiLp.neg_apply]
    ring
  have hheight (p : Space) : height 1 (-1) 0 (τ p) = -height 1 (-1) 0 p := by
    rw [← height_swapYZ (-1) 1 0 p, show τ p = -swapYZ p from rfl]
    simp only [height, coeff, cutoff, PiLp.neg_apply, norm_neg]
    ring
  have hU {x : M} (hx : x ∈ ψ.source) : x ∈ closure U ↔ flat 1 (-1) (ψ x) ≤ 0 :=
    mem_closure_iff_le hψ (contDiff_flat _ _) (fun y _ => fderiv_flat_ne_zero y)
      (fun y hy => (hin y hy).1) hx
  have hV {x : M} (hx : x ∈ ψ.source) : x ∈ closure V ↔ height 1 (-1) 0 (ψ x) ≤ 0 :=
    mem_closure_iff_le hψ (contDiff_height _ _ _) (fun y hy => fderiv_height_ne_zero hy)
      (fun y hy => (hin y hy).2) hx
  refine ⟨ψ.transHomeomorph τ.toHomeomorph, ?_, by simpa using hA, fun y hy => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact transHomeomorph_mem_maximalAtlas_of_contDiff hψ _
      τ.toContinuousLinearEquiv.contDiff τ.symm.toContinuousLinearEquiv.contDiff
  · rw [mem_closedBall_zero_iff] at hy
    exact hball (mem_closedBall_zero_iff.2 ((τ.symm.norm_map y).le.trans hy))
  · replace hx : x ∈ ψ.source := by simpa using hx
    change (x ∉ closure U ↔ flat 1 (-1) (τ (ψ x)) < 0) ∧
      (x ∉ closure V ↔ height 1 (-1) 0 (τ (ψ x)) < 0)
    rw [hflat, hheight, hU hx, hV hx, not_le, not_le, neg_lt_zero, neg_lt_zero]
    exact ⟨.rfl, .rfl⟩
  · replace hx : x ∉ ψ.source := by simpa using hx
    have h46 : closedBall (0 : Space) 46 ⊆ ψ.target :=
      (closedBall_subset_closedBall (by norm_num)).trans hball
    have hK : IsClosed (ψ.symm '' closedBall 0 46) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono h46)).isClosed
    have hev : ∀ᶠ y in 𝓝 x, (y ∈ V ↔ y ∈ U) := by
      refine eventually_of_mem (hK.isOpen_compl.mem_nhds ?_) fun y hy =>
        mem_iff_of_notMem_core hin hout fun hys => le_of_not_gt fun h =>
          hy ⟨ψ y, mem_closedBall_zero_iff.2 h.le, ψ.left_inv hys⟩
      rintro ⟨y, hy, rfl⟩
      exact hx (ψ.map_target (h46 hy))
    rw [mem_compl_iff, mem_compl_iff, mem_closure_iff_frequently, mem_closure_iff_frequently,
      frequently_congr hev]

end Closure

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {L L' : Set X.carrier}

/-- A bend off the tube is a bend in the surgered manifold. -/
theorem isBendOff_preimage (h : HandleCalculus.IsBendOff T.closedTube L L') :
    HandleCalculus.IsBendOff E.tube.closedTube (E.toBase ⁻¹' L) (E.toBase ⁻¹' L') := by
  obtain ⟨ψ, hψ, hT, hball, hin, hout⟩ := h
  have hd {y : X₀.carrier} (hy : E.toBase y ∈ ψ.source) :
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ E.toBase y := by
    refine E.isLocalDiffeomorphAt_toBase fun h => Set.disjoint_left.1 hT hy ?_
    obtain ⟨t, ht⟩ := (E.toBase_mem_core_iff y).2 h
    exact T.mem_closedTube_iff_one.2 ⟨(t, 0), by simp, (T.core 0 t).trans ht⟩
  have hd' {x : X.carrier} (hx : x ∈ ψ.source) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ E.toBase.symm x :=
    DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt (hd ((E.toBase.apply_symm_apply x).symm ▸ hx))
  let φ : OpenPartialHomeomorph X₀.carrier X.carrier :=
    { toPartialEquiv := E.toBase.toPartialEquivOfImageEq (E.toBase ⁻¹' ψ.source) ψ.source
        (image_preimage_eq _ E.toBase.surjective)
      open_source := isOpen_iff_mem_nhds.2 fun y hy =>
        (hd hy).contMDiffAt.continuousAt (ψ.open_source.mem_nhds hy)
      open_target := ψ.open_source
      continuousOn_toFun := fun y hy => (hd hy).contMDiffAt.continuousAt.continuousWithinAt
      continuousOn_invFun := fun x hx => (hd' hx).continuousAt.continuousWithinAt }
  have hsource : (φ.trans ψ).source = E.toBase ⁻¹' ψ.source := inter_self _
  have htarget : (φ.trans ψ).target = ψ.target :=
    inter_eq_left.2 fun y hy => ψ.map_target hy
  refine ⟨φ.trans ψ, (φ.trans ψ).mem_maximalAtlas_of_contMDiffOn ?_ ?_, ?_, htarget ▸ hball, ?_, ?_⟩
  · exact (contMDiffOn_of_mem_maximalAtlas hψ).comp (fun y hy =>
      (hd hy.1).contMDiffAt.contMDiffWithinAt) fun y hy => hy.2
  · rw [htarget]
    exact fun q hq => (hd' (ψ.map_target hq)).comp_contMDiffWithinAt q
      (contMDiffOn_symm_of_mem_maximalAtlas hψ q hq)
  · rw [hsource]
    exact Set.disjoint_left.2 fun y hy hy' =>
      Set.disjoint_left.1 hT hy ((E.toBase_mem_closedTube_iff y).2 hy')
  · rw [hsource]
    exact fun y hy => hin _ hy
  · rw [hsource]
    exact fun y hy => hout _ hy

end FurtherProofs.ContactClass

end
