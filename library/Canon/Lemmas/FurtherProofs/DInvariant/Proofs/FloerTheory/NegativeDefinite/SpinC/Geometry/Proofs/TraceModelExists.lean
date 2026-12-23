import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.FrameChange
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.CollarRegular
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.SaddleTube
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.CollarHeight

/-!
# The trace model of a bordism of one two-handle

The collars of a saddle flow have the orbits as lines and miss the zero only, and the orbits
that run from end to end are dense, so the flow gives a regular trace model.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.orbitCollarsOfFlow`: the collars of a
  saddle flow.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.traceModelOfFlow`: their trace model.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.dense_range_inter`: the orbits from
  end to end are dense.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.isRegular_traceModelOfFlow`,
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.traceModelOfFlow_inEnd`,
  `traceModelOfFlow_outEnd`: the trace model of a saddle flow. -/

open Set Filter Function Topology Manifold Bundle

open Module

open Canon.FlowHandle (boxDomain boxFlow_apply isOpen_boxDomain)

open FurtherProofs.DInvariant.BordismPresentation.Signature (orbitPoint)

open FurtherProofs.DInvariant.FloerAnalysis (collarFrame)

open FloerAnalysis.SpinClass

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

variable {M N : BordismB.ClosedOrientedManifold 3} {U : Type} [TopologicalSpace U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {φ : ℝ → U → U} {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U}
  {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')

include S

/-- The zero does not move. -/
theorem flow_centre (t : ℝ) : φ t p = p := by
  have h := S.isNarrowBox.isFlowBox.flow_eq 0 HandleCalculus.zero_mem_boxDomain t
    (by rw [map_zero]; exact HandleCalculus.zero_mem_boxDomain)
  rwa [map_zero, S.isNarrowBox.center] at h

/-- An orbit that comes from the zero and goes to it is the zero. -/
theorem eq_centre_of_tendsto [T2Space U] {x : U} (h₁ : Tendsto (fun t => φ t x) atBot (𝓝 p))
    (h₂ : Tendsto (fun t => φ t x) atTop (𝓝 p)) : x = p := by
  obtain ⟨t, q, hq, hq1, e⟩ := (S.isNarrowBox.tendsto_atBot_iff S.isFlow).1 h₁
  obtain ⟨t', q', hq', hq2, e'⟩ := (S.isNarrowBox.tendsto_atTop_iff S.isFlow).1 h₂
  have hb := S.isNarrowBox.eq_boxFlow q hq q' hq' (t' - t)
    (by rw [← e, ← S.isFlow.map_add, sub_add_cancel, e'])
  have h0 : q' = 0 := by
    refine Prod.ext ?_ hq2
    rw [hb, boxFlow_apply]
    simp [hq1]
  rw [h0, S.isNarrowBox.center] at e'
  have := congrArg (φ (-t')) e'
  rwa [← S.isFlow.map_add, neg_add_cancel, S.isFlow.map_zero, flow_centre S] at this

/-- The zero is on none of the orbits of the collars. -/
theorem centre_notMem_orbit :
    p ∉ range (orbitPoint φ κ) ∧ p ∉ range (orbitPoint φ κ') := by
  refine ⟨fun h => (S.mem_range_low p).1 h ?_, fun h => (S.mem_range_high p).1 h ?_⟩ <;>
    simp only [flow_centre S] <;> exact tendsto_const_nhds

/-- An orbit from the incoming end is in its collar. -/
theorem incl_orbitPoint_low (τ : ℝ) (y : M.carrier) :
    ι (orbitPoint φ κ (τ, y)) = C (halfLineMk (Real.exp τ), y) := by
  have h : halfLineCoord (halfLineMk (Real.exp τ)) = Real.exp τ :=
    halfLineCoord_mk_of_nonneg (Real.exp_pos τ).le
  rw [S.inCollar_pos _ (by rw [h]; exact Real.exp_pos τ), h, Real.log_exp]

/-- An orbit to the outgoing end is in its collar. -/
theorem incl_orbitPoint_high (τ : ℝ) (z : N.carrier) :
    ι (orbitPoint φ κ' (τ, z)) = C' (halfLineMk (Real.exp (-τ)), z) := by
  have h : halfLineCoord (halfLineMk (Real.exp (-τ))) = Real.exp (-τ) :=
    halfLineCoord_mk_of_nonneg (Real.exp_pos _).le
  rw [S.outCollar_pos _ (by rw [h]; exact Real.exp_pos _), h, Real.log_exp, neg_neg]

/-- A collar point of positive height is interior. -/
theorem isInteriorPoint_incl (u : U) : (𝓡∂ 4).IsInteriorPoint (ι u) :=
  S.range_incl.subset (mem_range_self u)

/-- The collars of a saddle flow. -/
def orbitCollarsOfFlow [T2Space U] : OrbitCollars W.carrier M.carrier N.carrier where
  low := C
  high := C'
  isLocalDiffeomorph_low := S.isLocalDiffeomorph_inCollar
  injective_low := S.injective_inCollar
  isLocalDiffeomorph_high := S.isLocalDiffeomorph_outCollar
  injective_high := S.injective_outCollar
  centre := ι p
  isInterior_centre := isInteriorPoint_incl S p
  centre_notMem := by
    obtain ⟨h1, h2⟩ := centre_notMem_orbit S
    constructor
    · rintro ⟨⟨s, y⟩, h⟩
      rcases (halfLineCoord_nonneg s).eq_or_lt with hs | hs
      · rw [show s = halfLineMk 0 from hs ▸ (halfLineMk_coord s).symm, S.inCollar_zero] at h
        exact S.inEnd_ne_incl y p h
      · rw [S.inCollar_pos _ hs] at h
        exact h1 ⟨_, S.isOpenEmbedding_incl.injective h⟩
    · rintro ⟨⟨s, y⟩, h⟩
      rcases (halfLineCoord_nonneg s).eq_or_lt with hs | hs
      · rw [show s = halfLineMk 0 from hs ▸ (halfLineMk_coord s).symm, S.outCollar_zero] at h
        exact S.outEnd_ne_incl y p h
      · rw [S.outCollar_pos _ hs] at h
        exact h2 ⟨_, S.isOpenEmbedding_incl.injective h⟩
  mem_or x hx := by
    by_cases hi : (𝓡∂ 4).IsInteriorPoint x
    · obtain ⟨u, rfl⟩ := S.range_incl.symm.subset hi
      have hu : u ∈ range (orbitPoint φ κ) ∨ u ∈ range (orbitPoint φ κ') := by
        by_contra h
        rw [not_or, S.mem_range_low, S.mem_range_high, not_not, not_not] at h
        exact hx (congrArg ι (eq_centre_of_tendsto S h.1 h.2))
      rcases hu with ⟨⟨τ, y⟩, rfl⟩ | ⟨⟨τ, z⟩, rfl⟩
      · exact .inl ⟨_, (incl_orbitPoint_low S τ y).symm⟩
      · exact .inr ⟨_, (incl_orbitPoint_high S τ z).symm⟩
    · have hb : x ∈ (𝓡∂ 4).boundary W.carrier :=
        not_not.1 fun h => hi (((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).2 h)
      rw [W.boundary_eq] at hb
      rcases hb with ⟨⟨s, y⟩, hs, rfl⟩ | ⟨⟨s, y⟩, hs, rfl⟩
      · obtain rfl : s = halfLineMk 0 := by rw [← hs]; exact (halfLineMk_coord s).symm
        exact .inl ⟨(halfLineMk 0, y), S.inCollar_zero y⟩
      · obtain rfl : s = halfLineMk 0 := by rw [← hs]; exact (halfLineMk_coord s).symm
        exact .inr ⟨(halfLineMk 0, y), S.outCollar_zero y⟩
  scale {s y s' z} h := by
    have hbot : ∀ t : EuclideanHalfSpace 1, ¬0 < halfLineCoord t → t = halfLineMk 0 := fun t ht =>
      (le_antisymm (not_lt.1 ht) (halfLineCoord_nonneg t)) ▸ (halfLineMk_coord t).symm
    by_cases hs : 0 < halfLineCoord s <;> by_cases hs' : 0 < halfLineCoord s'
    · refine ⟨hs, hs', fun r hr => ?_⟩
      rw [S.inCollar_pos _ hs, S.outCollar_pos _ hs'] at h
      have h' := congrArg (φ (Real.log r)) (S.isOpenEmbedding_incl.injective h)
      simp only [orbitPoint, ← S.isFlow.map_add] at h'
      have hsr : 0 < halfLineCoord s * r := mul_pos hs hr
      have hsr' : 0 < halfLineCoord s' / r := div_pos hs' hr
      rw [S.inCollar_pos (halfLineMk (halfLineCoord s * r), y)
          (by rwa [halfLineCoord_mk_of_nonneg hsr.le]),
        S.outCollar_pos (halfLineMk (halfLineCoord s' / r), z)
          (by rwa [halfLineCoord_mk_of_nonneg hsr'.le])]
      simp only [orbitPoint, halfLineCoord_mk_of_nonneg hsr.le, halfLineCoord_mk_of_nonneg hsr'.le,
        Real.log_mul hs.ne' hr.ne', Real.log_div hs'.ne' hr.ne', neg_sub,
        add_comm (Real.log (halfLineCoord s))]
      exact congrArg ι h'
    · refine absurd (hbot s' hs') fun e => ?_
      rw [e, S.outCollar_zero, S.inCollar_pos _ hs] at h
      exact S.outEnd_ne_incl z _ h.symm
    · refine absurd (hbot s hs) fun e => ?_
      rw [e, S.inCollar_zero, S.outCollar_pos _ hs'] at h
      exact S.inEnd_ne_incl y _ h
    · rw [hbot s hs, hbot s' hs', S.inCollar_zero, S.outCollar_zero] at h
      exact absurd h (W.inCollar_ne_outCollar _ _)

/-- **The orbits from end to end are dense.** -/
theorem dense_range_inter : Dense (range C ∩ range C') := by
  have hU : Dense (range (orbitPoint φ κ) ∩ range (orbitPoint φ κ')) := by
    intro x
    by_cases hx : Tendsto (fun t => φ t x) atBot (𝓝 p) ∨ Tendsto (fun t => φ t x) atTop (𝓝 p)
    · obtain ⟨T, q, hq, e⟩ : ∃ T, ∃ q ∈ boxDomain, φ T x = b q := by
        rcases hx with hx | hx
        · obtain ⟨T, q, hq, -, e⟩ := (S.isNarrowBox.tendsto_atBot_iff S.isFlow).1 hx
          exact ⟨T, q, hq, e⟩
        · obtain ⟨T, q, hq, -, e⟩ := (S.isNarrowBox.tendsto_atTop_iff S.isFlow).1 hx
          exact ⟨T, q, hq, e⟩
      have hG : Dense ({a : ℂ | a ≠ 0} ×ˢ {a : ℂ | a ≠ 0}) :=
        (dense_compl_singleton 0).prod (dense_compl_singleton 0)
      have hmem : q ∈ closure (boxDomain ∩ {a : ℂ | a ≠ 0} ×ˢ {a : ℂ | a ≠ 0}) :=
        hG.open_subset_closure_inter isOpen_boxDomain hq
      have hc : ContinuousAt (fun q' => φ (-T) (b q')) q :=
        (S.isFlow.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
          |>.comp
          (S.isNarrowBox.isFlowBox.isLocalDiffeomorphAt q hq).contMDiffAt.continuousAt
      have hx' : x = φ (-T) (b q) := by
        rw [← e, ← S.isFlow.map_add, neg_add_cancel, S.isFlow.map_zero]
      rw [hx']
      refine closure_mono ?_ (hc.continuousWithinAt.mem_closure_image hmem)
      rintro _ ⟨q', ⟨hq', h1, h2⟩, rfl⟩
      refine ⟨(S.mem_range_low _).2 fun h => ?_, (S.mem_range_high _).2 fun h => ?_⟩
      · obtain ⟨t, q₂, hq₂, hz, e₂⟩ := (S.isNarrowBox.tendsto_atBot_iff S.isFlow).1 h
        rw [← S.isFlow.map_add] at e₂
        rw [S.isNarrowBox.eq_boxFlow q' hq' q₂ hq₂ _ e₂, boxFlow_apply] at hz
        exact h1 ((smul_eq_zero.1 hz).resolve_left (Real.exp_ne_zero _))
      · obtain ⟨t, q₂, hq₂, hz, e₂⟩ := (S.isNarrowBox.tendsto_atTop_iff S.isFlow).1 h
        rw [← S.isFlow.map_add] at e₂
        rw [S.isNarrowBox.eq_boxFlow q' hq' q₂ hq₂ _ e₂, boxFlow_apply] at hz
        exact h2 ((smul_eq_zero.1 hz).resolve_left (Real.exp_ne_zero _))
    · rw [not_or] at hx
      exact subset_closure ⟨(S.mem_range_low x).2 hx.1, (S.mem_range_high x).2 hx.2⟩
  have hr : DenseRange ι := by
    show Dense (range ι)
    rw [S.range_incl]
    exact ModelWithCorners.dense_interior (𝓡∂ 4) (M := W.carrier)
  refine (hr.dense_image S.isOpenEmbedding_incl.continuous hU).mono ?_
  rintro _ ⟨u, ⟨⟨⟨τ, y⟩, rfl⟩, ⟨⟨τ', z⟩, h⟩⟩, rfl⟩
  refine ⟨⟨_, (incl_orbitPoint_low S τ y).symm⟩, ?_⟩
  rw [← h]
  exact ⟨_, (incl_orbitPoint_high S τ' z).symm⟩

omit S

/-- The coordinates of `ℝ × ℂ` as those of three-space. -/
def coordEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
  ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv coordBasis
    (Equiv.refl _)).toContinuousLinearEquiv

/-- The combinations of an oriented frame with given coordinates. -/
theorem frameMap_coordEquiv_symm {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} (F : InstantonFloer.Closed.OrientedFrame oY) (y : Y)
    (u : ℝ × ℂ) :
    FloerAnalysis.frameMap F y (coordEquiv.symm u) = frameVector F.toFun y u := by
  have h : ∀ i, coordEquiv.symm u i = ![u.1, u.2.re, u.2.im] i := fun i => by
    simp [coordEquiv, coordBasis]
    fin_cases i <;> rfl
  simp [FloerAnalysis.frameMap, frameVector, Fin.sum_univ_three, h]

section Ends

variable [T2Space U] [Nonempty M.carrier] [Nonempty N.carrier]
  (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')
  (FM : InstantonFloer.Closed.OrientedFrame M.orientation)
  (FN : InstantonFloer.Closed.OrientedFrame N.orientation)

/-- The trace model of a saddle flow in oriented frames of the ends. -/
def traceModelOfFlow : TraceModel W.carrier M.carrier N.carrier :=
  (orbitCollarsOfFlow S).traceModel FM.isFrame FN.isFrame

/-- **The trace model of a saddle flow is regular.** -/
theorem isRegular_traceModelOfFlow : (traceModelOfFlow S FM FN).IsRegular :=
  (orbitCollarsOfFlow S).isRegular_traceModel _ _ (dense_range_inter S)

/-- **The incoming end.**  The foot is the point, the time is zero, the field has negative height
and the frame is read as its coordinates. -/
theorem traceModelOfFlow_inEnd (y : M.carrier) :
    let D := traceModelOfFlow S FM FN
    W.inEnd y ∈ D.lower.domain ∧ D.lower.base (W.inEnd y) = y ∧
      D.lower.time (W.inEnd y) = 0 ∧
      ((collarFrame (-1) W.inCollar (FloerAnalysis.frameMap FM) (halfLineMk 0, y)).inverse
        (D.T (W.inEnd y))).2 < 0 ∧
      ∀ u, D.lower.read (W.inEnd y) (mfderiv (𝓡 3) (𝓡∂ 4) W.inEnd y
        (FloerAnalysis.frameMap FM y (coordEquiv.symm u))) = u := by
  set O := orbitCollarsOfFlow S
  obtain ⟨h1, h2, h3, h4, h5⟩ := O.lower_apply_bottom FM.isFrame FN.isFrame y
  have e : O.low (halfLineMk 0, y) = W.inEnd y := S.inCollar_zero y
  have ej : (fun z => O.low (halfLineMk 0, z)) = ⇑W.inEnd := funext S.inCollar_zero
  have hh := O.inverse_collarFrame_lowVector (σ := -1) W.isLocalDiffeomorph_inCollar
    (fun z => (S.inCollar_zero z).symm) (by norm_num) W.injective_inCollar
    (FloerAnalysis.isPositiveFrame_frameMap FM) y
  rw [← h4] at hh
  rw [ej] at h5
  rw [e] at h1 h2 h3 h5
  refine ⟨h1, h2, h3, ?_, fun u => by rw [frameMap_coordEquiv_symm]; exact h5 u⟩
  generalize hw : (O.traceModel FM.isFrame FN.isFrame).T (O.low (halfLineMk 0, y)) = w at hh
  rw [e] at hw
  show ((collarFrame (-1) W.inCollar (FloerAnalysis.frameMap FM) (halfLineMk 0, y)).inverse
    ((O.traceModel FM.isFrame FN.isFrame).T (W.inEnd y))).2 < 0
  rw [hw]
  linarith

/-- **The outgoing end.**  The foot is the point, the time is zero, the field has negative height
and the frame is read as its coordinates. -/
theorem traceModelOfFlow_outEnd (z : N.carrier) :
    let D := traceModelOfFlow S FM FN
    W.outEnd z ∈ D.upper.domain ∧ D.upper.base (W.outEnd z) = z ∧
      D.upper.time (W.outEnd z) = 0 ∧
      ((collarFrame 1 W.outCollar (FloerAnalysis.frameMap FN) (halfLineMk 0, z)).inverse
        (D.T (W.outEnd z))).2 < 0 ∧
      ∀ u, D.upper.read (W.outEnd z) (mfderiv (𝓡 3) (𝓡∂ 4) W.outEnd z
        (FloerAnalysis.frameMap FN z (coordEquiv.symm u))) = u := by
  set O := orbitCollarsOfFlow S
  obtain ⟨h1, h2, h3, h4, h5⟩ := O.upper_apply_bottom FM.isFrame FN.isFrame z
  have e : O.high (halfLineMk 0, z) = W.outEnd z := S.outCollar_zero z
  have ej : (fun z => O.high (halfLineMk 0, z)) = ⇑W.outEnd := funext S.outCollar_zero
  have hh := O.symm.inverse_collarFrame_lowVector (σ := 1) W.isLocalDiffeomorph_outCollar
    (fun z => (S.outCollar_zero z).symm) one_ne_zero W.injective_outCollar
    (FloerAnalysis.isPositiveFrame_frameMap FN) z
  rw [ej] at h5
  rw [e] at h1 h2 h3 h5
  refine ⟨h1, h2, h3, ?_, fun u => by rw [frameMap_coordEquiv_symm]; exact h5 u⟩
  generalize hw : (O.traceModel FM.isFrame FN.isFrame).T (O.high (halfLineMk 0, z)) = w at h4
  rw [e] at hw
  show ((collarFrame 1 W.outCollar (FloerAnalysis.frameMap FN) (halfLineMk 0, z)).inverse
    ((O.traceModel FM.isFrame FN.isFrame).T (W.outEnd z))).2 < 0
  rw [hw, h4]
  erw [map_neg]
  rw [Prod.snd_neg]
  linarith

end Ends

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
