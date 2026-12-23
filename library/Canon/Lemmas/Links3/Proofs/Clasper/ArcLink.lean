import Canon.Bridge.Proofs.Clasper.LinkIsotopy
import Canon.Clasper.CurveSystem
import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Germ

/-!
# Links with arcs: the links of the proofs are official links

Some proofs use links `Canon.ProperLink` with circles of period one and arcs on `[0, 1]`, both as
maps of the real line. The official links `Clasper.Link` run their circles with period `2π` and have
a pattern, the places of the ends of their arcs. In a manifold with smooth boundary the links of
the proofs run through the curves of the official links.

## Main definitions and results

* `Published3.Links.HasBoundaryFunctions`: transversality to the boundary is seen by functions;
  this holds in manifolds with boundary, `Published3.Links.hasBoundaryFunctions_halfSpace`, and in
  manifolds without boundary.
* `Published3.Links.SameCurves`: curves of an official link and of a link of the proofs.
* `Published3.Links.exists_link_sameCurves`: every link of the proofs has an official one.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- At every boundary point of the manifold `M` some smooth function on `M` vanishes on the boundary
and changes at the first order in every direction that is not tangent to the boundary. -/
def HasBoundaryFunctions (J : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : Prop :=
  ∀ x : M, J.IsBoundaryPoint x → ∃ f : M → ℝ, ContMDiff J 𝓘(ℝ) ∞ f ∧
    (∀ y ∈ J.boundary M, f y = 0) ∧
      ∀ v : E, ¬Canon.IsTangentToBoundary J x v → (mfderiv J 𝓘(ℝ) f x v : ℝ) ≠ 0

/-- Without boundary there is nothing to show. -/
theorem hasBoundaryFunctions_boundaryless (J : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold J M] :
    HasBoundaryFunctions J M := fun x hx =>
  absurd BoundarylessManifold.isInteriorPoint ((J.isBoundaryPoint_iff_not_isInteriorPoint x).1 hx)

/-- Manifolds with boundary, modelled on the half-space, have such functions: cut off, the first
coordinate of a chart is one. -/
theorem hasBoundaryFunctions_halfSpace (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M] :
    HasBoundaryFunctions (𝓡∂ n) M := by
  intro x hx
  set κ := extChartAt (𝓡∂ n) x with hκ
  have hzero : ∀ y ∈ (𝓡∂ n).boundary M, y ∈ κ.source → κ y 0 = 0 := fun y hy hys => by
    have h1 : κ y ∉ interior (range (𝓡∂ n)) := fun h =>
      ((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint y).1 hy
        ((Canon.Skein.isInteriorPoint_iff_extChartAt hys).2 h)
    have h2 : κ y ∈ range (𝓡∂ n) := extChartAt_target_subset_range x (κ.map_source hys)
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h1
    rw [range_modelWithCornersEuclideanHalfSpace] at h2
    exact le_antisymm (not_lt.1 h1) h2
  obtain ⟨ρ⟩ : Nonempty (SmoothBumpFunction (𝓡∂ n) x) := inferInstance
  have hp : ContMDiffOn (𝓡∂ n) 𝓘(ℝ) ∞ (fun y => κ y 0) (chartAt (EuclideanHalfSpace n) x).source :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt (I := 𝓡∂ n) (x := x) (n := ∞))
  refine ⟨fun y => ρ y • κ y 0, ρ.contMDiff_smul hp, fun y hy => ?_, fun v hv h0 => hv ?_⟩
  · by_cases hys : y ∈ κ.source
    · simp [hzero y hy hys]
    · have : ρ y = 0 := by
        by_contra h
        exact hys (by rw [hκ, extChartAt_source]; exact ρ.support_subset_source h)
      simp [this]
  · have he : (fun y => ρ y • κ y 0) =ᶠ[𝓝 x] fun y => κ y 0 := by
      filter_upwards [ρ.eventuallyEq_one] with y hy
      simp [hy]
    have hd : HasMFDerivAt (𝓡∂ n) 𝓘(ℝ) (fun y => κ y 0) x
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).comp (tangentCoordChange (𝓡∂ n) x x x)) := by
      have h := hasMFDerivAt_extChartAt (I := 𝓡∂ n) (mem_chart_source (EuclideanHalfSpace n) x)
      rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source (EuclideanHalfSpace n) x)] at h
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).hasMFDerivAt.comp x h
    have hv0 : v 0 = 0 := by
      rw [he.mfderiv_eq, hd.mfderiv] at h0
      rw [← tangentCoordChange_self (I := 𝓡∂ n) (v := v) (mem_extChartAt_source (I := 𝓡∂ n) x)]
      exact h0
    have hx0 : κ x 0 = 0 := hzero x hx (mem_extChartAt_source x)
    have hseg : segment ℝ (κ x) (κ x + v) ⊆ frontier (range (𝓡∂ n)) := by
      rw [frontier_range_modelWithCornersEuclideanHalfSpace, segment_eq_image']
      rintro _ ⟨t, -, rfl⟩
      simp [hx0, hv0]
    have h := mem_tangentConeAt_of_segment_subset hseg
    rwa [add_sub_cancel_left] at h

/-- An arc that is not tangent to the boundary at one of its ends is transverse to it in the sense
of functions. -/
theorem HasBoundaryFunctions.exists_mfderiv_arc_ne_zero {J : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (hJ : HasBoundaryFunctions J M) {γ : Icc (0 : ℝ) 1 → M}
    (hγ : ContMDiff (𝓡∂ 1) J ∞ γ) {t : Icc (0 : ℝ) 1} (ht : J.IsBoundaryPoint (γ t))
    (hv : ¬Canon.IsTangentToBoundary J (γ t) (mfderiv (𝓡∂ 1) J γ t 1 : E)) :
    ∃ f : M → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ J.boundary M, f x = 0) ∧
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s => f (γ s)) t ≠ 0 := by
  obtain ⟨f, hf, hf0, hne⟩ := hJ _ ht
  refine ⟨f, hf, hf0, fun h0 => hne _ hv ?_⟩
  have h := (show mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (f ∘ γ) t = 0 from h0).symm.trans
    (mfderiv_comp t (hf.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (x := t) (by simp)))
  exact (congrArg (fun A => A 1) h).symm

end Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {a c : ℕ}
  {P : Fin a × Bool → M}

/-- The official curve system `C` and the circles and arcs of the proofs are the same curves, the
circles being run with period `2π` in the first case and with period one in the second. -/
def SameCurves (C : Clasper.CurveParam a c → M) (circle : Fin c → ℝ → M) (arc : Fin a → ℝ → M) :
    Prop :=
  (∀ j t, circle j t = C (Sum.inr (j, 2 * Real.pi * t))) ∧
    ∀ i (t : Icc (0 : ℝ) 1), arc i t = C (Sum.inl (i, t))

/-- A link of the proofs with the curves of an official link is isotopic to the converted link. -/
theorem SameCurves.isIsotopic {γ : Clasper.Link J M P c} {L : Canon.ProperLink J M c a}
    (h : SameCurves γ.curves L.circle L.arc) : γ.toProperLink.IsIsotopic L :=
  (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 <| Quot.eqvGen_exact <|
    Canon.ProperLink.type_congr (fun j t => (h.1 j t).symm) fun i t ht => by
      simp [h.2 i ⟨t, ht⟩, Clasper.Link.curves, projIcc_of_mem _ ht]

/-- **Links with arcs.** In a manifold with smooth boundary every link of the proofs runs through
the curves of an official link, whose pattern is formed by the ends of the arcs. -/
theorem exists_link_sameCurves (hJ : HasBoundaryFunctions J M) (L : Canon.ProperLink J M c a)
    (h : ∀ i, L.arc i 0 = P (i, false) ∧ L.arc i 1 = P (i, true)) :
    ∃ γ : Clasper.Link J M P c, SameCurves γ.curves L.circle L.arc := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hvel : ∀ i (t : Icc (0 : ℝ) 1),
      (mfderiv (𝓡∂ 1) J (fun s : Icc (0 : ℝ) 1 => L.arc i s) t 1 : E) =
        mfderivWithin 𝓘(ℝ) J (L.arc i) (Icc 0 1) t (1 : ℝ) := fun i t => by
    have h := mfderivWithin_comp_projIcc_one (I := J) (f := fun s : Icc (0 : ℝ) 1 => L.arc i s)
      (w := t)
    rw [mfderivWithin_congr (f := L.arc i) (fun s hs => by simp [projIcc_of_mem _ hs])
      (by simp)] at h
    exact h.symm
  have hsm : ∀ i, ContMDiff (𝓡∂ 1) J ∞ fun t : Icc (0 : ℝ) 1 => L.arc i t := fun i =>
    (L.isProperLinkFamily.arc_smooth i).comp_contMDiff contMDiff_subtypeVal_Icc fun t => t.2
  refine ⟨⟨⟨fun j s => L.circle j ((2 * Real.pi)⁻¹ * s),
    fun j => (L.isProperLinkFamily.circle_smooth j).comp
      (contDiff_const.mul contDiff_id).contMDiff, fun j s => ?_, fun j s h0 => ?_,
    fun i j s t h0 => ?_⟩, fun i t => L.arc i t, fun i => (h i).1, fun i => (h i).2, hsm,
    fun i t h0 => ?_, fun i i' t t' h0 => ?_,
    fun i t j s h0 => L.isProperLinkFamily.disjoint j i _ t t.2 h0.symm,
    fun i t => L.isProperLinkFamily.arc_boundary i t t.2, fun i t ht => ?_,
    fun j s => L.isProperLinkFamily.circle_interior j _⟩, fun j t => ?_, fun i t => rfl⟩
  · show L.circle j _ = L.circle j _
    rw [mul_add, inv_mul_cancel₀ hπ, L.isProperLinkFamily.circle_periodic j]
  · have hv := Canon.curveVelocity_comp (I := J) (γ := L.circle j)
      (h := fun s => (2 * Real.pi)⁻¹ * s) (t := s)
      ((L.isProperLinkFamily.circle_smooth j).mdifferentiableAt (by simp)) (by fun_prop)
    have hz : Canon.curveVelocity J (L.circle j ∘ fun s => (2 * Real.pi)⁻¹ * s) s = 0 := by
      rw [Canon.curveVelocity]
      exact congrArg (fun A => A (1 : ℝ)) h0
    rw [hz, deriv_const_mul_field, deriv_id'', mul_one] at hv
    exact smul_ne_zero (by positivity) (L.isProperLinkFamily.circle_velocity j _) hv.symm
  · obtain ⟨rfl, k, hk⟩ := L.isProperLinkFamily.circle_injective i j _ _ h0
    refine ⟨rfl, -k, ?_⟩
    field_simp at hk
    push_cast
    linarith
  · refine L.isProperLinkFamily.arc_velocity i t t.2 ((hvel i t).symm.trans ?_)
    rw [h0]
    rfl
  · obtain ⟨hi, ht⟩ := L.isProperLinkFamily.arc_injective i i' t t.2 t' t'.2 h0
    exact ⟨hi, Subtype.ext ht⟩
  · refine hJ.exists_mfderiv_arc_ne_zero (hsm i)
      ((L.isProperLinkFamily.arc_boundary i t t.2).2 ht) ?_
    rw [hvel]
    exact L.isProperLinkFamily.arc_transverse i t (by simpa using ht)
  · exact congrArg (L.circle j) (inv_mul_cancel_left₀ hπ t).symm

end Published3.Links
