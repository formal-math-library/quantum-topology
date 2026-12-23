/-
Links with arcs in a manifold with boundary: the links of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Clasper.LinkIsotopy
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Links with arcs

The links `Canon.ProperLink` of the proofs have circles of period `1` and arcs that are maps of the
line, of which only the values on `[0, 1]` count; an arc leaves the boundary in a direction outside
its tangent cone.  The official links `Clasper.Link` have circles of period `2π`, arcs on the
interval, a pattern of end points, and for each end point a smooth function that vanishes on the
boundary and has a non-zero derivative along the arc.  Here `IsSame` says that an official link and
one of the proofs run through the same points.

## Main definitions and results

* `IsSame γ L`: the official link `γ` is the link `L` of the proofs.
* `exists_isSame_iff`: the links of the proofs that are official ones.
* `exists_isSame`: in a manifold with smooth boundary these are all.
* `IsSame.isIsotopic_iff`: the two notions of isotopy agree.
-/

open Set Filter Clasper
open scoped Manifold ContDiff Topology

namespace Published2.Links.ProperLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {a c : ℕ} {P : Fin a × Bool → M}

/-- The official link `γ` and the link `L` of the proofs are the same: the circles agree when the
period `2π` is rescaled to `1`, and the arcs agree on `[0, 1]`. -/
structure IsSame (γ : Link J M P c) (L : Canon.ProperLink J M c a) : Prop where
  /-- The circles agree. -/
  circle : ∀ j t, L.circle j t = γ.toFun j (2 * Real.pi * t)
  /-- The arcs agree on the interval. -/
  arc : ∀ i (t : Icc (0 : ℝ) 1), L.arc i t = γ.arc i t

/-- Every official link is a link of the proofs. -/
theorem isSame_toProperLink (γ : Link J M P c) : IsSame γ γ.toProperLink :=
  ⟨fun _ _ => rfl, fun i t => by simp⟩

namespace IsSame

variable {γ γ' : Link J M P c} {L L' : Canon.ProperLink J M c a}

/-- At most one official link is a given link of the proofs. -/
theorem unique (h : IsSame γ L) (h' : IsSame γ' L) : γ = γ' := by
  refine Link.ext (fun i t => (h.arc i t).symm.trans (h'.arc i t)) fun j s => ?_
  have e := (h.circle j ((2 * Real.pi)⁻¹ * s)).symm.trans (h'.circle j _)
  rwa [mul_inv_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)] at e

/-- The pattern of the official link lists the ends of the arcs. -/
theorem arc_fromEnd (h : IsSame γ L) (i : Fin a) (b : Bool) : L.arc i (fromEnd b 0) = P (i, b) := by
  cases b
  · simpa [fromEnd, γ.arc_zero] using h.arc i 0
  · simpa [fromEnd, γ.arc_one] using h.arc i 1

/-- A link of the proofs that is an official link is isotopic to the converted one. -/
theorem isIsotopic_toProperLink (h : IsSame γ L) : L.IsIsotopic γ.toProperLink :=
  Canon.ProperLink.isIsotopic_of_eqOn h.circle fun i t ht => by
    rw [h.arc i ⟨t, ht⟩, Link.toProperLink_arc, projIcc_of_mem _ ht]

/-- Isotopy of links relative to the ends of the arcs is official equivalence. -/
theorem isIsotopic_iff (h : IsSame γ L) (h' : IsSame γ' L') :
    L.IsIsotopic L' ↔ γ.Equivalent γ' := by
  rw [Link.equivalent_iff_isIsotopic]
  exact ⟨fun e => h.isIsotopic_toProperLink.symm.trans _ _ _
      (e.trans _ _ _ h'.isIsotopic_toProperLink),
    fun e => h.isIsotopic_toProperLink.trans _ _ _
      (e.trans _ _ _ (h'.isIsotopic_toProperLink.symm _ _))⟩

end IsSame

/-- A link of the proofs is an official link exactly when for each end of an arc some smooth
function that vanishes on the boundary has a non-zero derivative along the arc there. -/
theorem exists_isSame_iff (L : Canon.ProperLink J M c a) :
    (∃ (P : Fin a × Bool → M) (γ : Link J M P c), IsSame γ L) ↔ ∀ i b, ∃ f : M → ℝ,
      ContMDiff J 𝓘(ℝ) ∞ f ∧ (∀ x ∈ J.boundary M, f x = 0) ∧
        derivWithin (fun t => f (L.arc i (fromEnd b t))) (Icc 0 1) 0 ≠ 0 := by
  constructor
  · rintro ⟨P, γ, h⟩ i b
    obtain ⟨f, hf, hf0, hne⟩ := γ.exists_boundaryFunction (i, b)
    exact ⟨f, hf, hf0, hne L i b (h.arc_fromEnd i b)⟩
  intro hL
  refine ⟨fun e => L.arc e.1 (fromEnd e.2 0),
    { toFun := fun j s => L.circle j ((2 * Real.pi)⁻¹ * s)
      contMDiff' := fun j => (L.isProperLinkFamily.circle_smooth j).comp
        (contDiff_const.mul contDiff_id).contMDiff
      periodic' := fun j s => ?_
      mfderiv_ne_zero' := fun j s h0 => ?_
      injective' := fun i j s t h0 => ?_
      arc := fun i t => L.arc i t
      arc_zero' := fun i => by simp [fromEnd]
      arc_one' := fun i => by simp [fromEnd]
      arc_contMDiff' := fun i =>
        (L.isProperLinkFamily.arc_smooth i).comp_contMDiff contMDiff_subtypeVal_Icc fun t => t.2
      arc_mfderiv_ne_zero' := fun i t h0 => ?_
      arc_injective' := fun i i' t t' h0 => ?_
      arc_ne_circle' := fun i t j s h0 => L.isProperLinkFamily.disjoint j i _ t t.2 h0.symm
      arc_mem_boundary_iff' := fun i t => L.isProperLinkFamily.arc_boundary i t t.2
      arc_transverse' := fun i t ht => ?_
      circle_mem_interior' := fun j s => L.isProperLinkFamily.circle_interior j _ },
    fun j t => ?_, fun i t => rfl⟩
  · show L.circle j _ = L.circle j _
    rw [mul_add, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
      L.isProperLinkFamily.circle_periodic j]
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
  · refine L.isProperLinkFamily.arc_velocity i t t.2 ?_
    have h := mfderivWithin_comp_projIcc_one (I := J) (f := fun s : Icc (0 : ℝ) 1 => L.arc i s)
      (w := t)
    rw [mfderivWithin_congr (f := L.arc i) (fun s hs => by simp [projIcc_of_mem _ hs])
      (by simp)] at h
    refine h.trans ?_
    rw [h0]
    rfl
  · obtain ⟨hi, ht⟩ := L.isProperLinkFamily.arc_injective i i' t t.2 t' t'.2 h0
    exact ⟨hi, Subtype.ext ht⟩
  · obtain ⟨b, hb⟩ : ∃ b, fromEnd b 0 = (t : ℝ) := by
      rcases ht with h' | h'
      exacts [⟨false, by simp [fromEnd, h']⟩, ⟨true, by simp [fromEnd, h']⟩]
    obtain ⟨f, hf, hf0, hne⟩ := hL i b
    refine ⟨f, hf, hf0, fun h0 => hne ?_⟩
    have h1 : derivWithin (fun s => f (L.arc i s)) (Icc 0 1) (fromEnd b 0) = 0 := by
      rw [hb, derivWithin_congr (f := fun s => f (L.arc i (projIcc (0 : ℝ) 1 zero_le_one s)))
        (fun s hs => by simp [projIcc_of_mem _ hs]) (by simp),
        Link.derivWithin_comp_projIcc (f := fun s => f (L.arc i s)), h0]
      rfl
    have hfe : HasDerivWithinAt (fromEnd b) (if b then (-1 : ℝ) else 1) (Icc 0 1) 0 := by
      cases b
      · exact hasDerivWithinAt_id _ _
      · exact (hasDerivWithinAt_id _ _).const_sub 1
    have hd : DifferentiableWithinAt ℝ (fun s => f (L.arc i s)) (Icc 0 1) (fromEnd b 0) :=
      ((hf.comp_contMDiffOn (L.isProperLinkFamily.arc_smooth i)).contDiffOn _
        (fromEnd_mem_Icc (by simp))).differentiableWithinAt (by simp)
    rw [HasDerivWithinAt.derivWithin (f := fun s => f (L.arc i (fromEnd b s)))
      (hd.hasDerivWithinAt.scomp (0 : ℝ) hfe fun s hs => fromEnd_mem_Icc hs)
      (uniqueDiffOn_Icc one_pos 0 (by simp)), h1, smul_zero]
  · show L.circle j t = L.circle j _
    rw [inv_mul_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]

/-- In a manifold with smooth boundary every link of the proofs is an official link. -/
theorem exists_isSame {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N] [T2Space N]
    (L : Canon.ProperLink (𝓡∂ n) N c a) :
    ∃ (P : Fin a × Bool → N) (γ : Link (𝓡∂ n) N P c), IsSame γ L := by
  refine (exists_isSame_iff L).2 fun i b => ?_
  set x := L.arc i (fromEnd b 0) with hx
  set κ := extChartAt (𝓡∂ n) x
  obtain ⟨φ⟩ : Nonempty (SmoothBumpFunction (𝓡∂ n) x) := inferInstance
  have hzero : ∀ y ∈ (𝓡∂ n).boundary N, y ∈ κ.source → κ y 0 = 0 := fun y hy hs => by
    have hi : κ y ∉ interior (range (𝓡∂ n)) := fun h =>
      ((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint y).1 hy
        ((Canon.Skein.isInteriorPoint_iff_extChartAt hs).2 h)
    have hr : κ y ∈ range (𝓡∂ n) := mem_range_self _
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hi
    rw [range_modelWithCornersEuclideanHalfSpace] at hr
    exact le_antisymm (not_lt.1 hi) hr
  refine ⟨fun y => φ y • κ y 0, φ.contMDiff_smul ?_, fun y hy => ?_, ?_⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt (I := 𝓡∂ n) (x := x))
  · by_cases hs : y ∈ κ.source
    · simp [hzero y hy hs]
    · have h0 : φ y = 0 := by
        by_contra h
        exact hs (by
          rw [extChartAt_source]
          exact φ.support_subset_source h)
      simp [h0]
  · obtain ⟨v, ⟨τ, hτ, hv⟩, hd⟩ := hasDerivWithinAt_extChartAt_fromEnd L i b
    have hxb : x ∈ (𝓡∂ n).boundary N :=
      (L.isProperLinkFamily.arc_boundary i _ (fromEnd_mem_Icc (by simp))).2 (fromEnd_zero_mem b)
    have hv0 : v 0 ≠ 0 := by
      rw [interior_range_modelWithCornersEuclideanHalfSpace] at hv
      have h0 : κ x 0 = 0 := hzero x hxb (mem_extChartAt_source x)
      intro h
      have hv' : 0 < κ x 0 + τ * v 0 := hv
      rw [h0, h, mul_zero, add_zero] at hv'
      exact hv'.false
    have hd' : HasDerivWithinAt (fun t => κ (L.arc i (fromEnd b t)) 0) (v 0) (Icc 0 1) 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hd)
    have hcont : ContinuousWithinAt (fun t => L.arc i (fromEnd b t)) (Icc 0 1) 0 :=
      ContinuousWithinAt.comp
        (L.isProperLinkFamily.arc_smooth i _ (fromEnd_mem_Icc (by simp))).continuousWithinAt
        (contDiff_fromEnd b).continuous.continuousWithinAt fun t ht => fromEnd_mem_Icc ht
    rw [(hd'.congr_of_eventuallyEq ?_ (by simp [← hx])).derivWithin
      (uniqueDiffOn_Icc one_pos 0 (by simp))]
    · exact hv0
    · filter_upwards [hcont.eventually φ.eventuallyEq_one] with t ht
      simp [ht]

end Published2.Links.ProperLink
