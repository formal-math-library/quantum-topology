import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.HandleCylinder
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.PositiveEnd
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.Lines
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.TraceModelExists

/-!
# The orbits of the trace model of a saddle flow

The core of the trace model of a saddle flow is the core of the low feet, its crossing is that of
the flow, onto the complement of the core of the high feet, finitely many whole orbits lie with
an ascending one on a one-manifold, and both readings are positive.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.traceModelOfFlow_core`,
  `traceModelOfFlow_across`, `image_across_traceModelOfFlow`, `traceModelOfFlow_lines`,
  `isPositive_traceModelOfFlow`. -/

open Set Filter Function Topology Manifold Bundle Module

open Canon (coreCircle)

open FurtherProofs.DInvariant.BordismPresentation.Signature (orbitPoint)

open FurtherProofs.DInvariant.FloerAnalysis (collarFrame)
open FloerAnalysis (IsEmbeddedOneManifold)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

variable {M N : BordismB.ClosedOrientedManifold 3} {U : Type} [TopologicalSpace U] [T2Space U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {φ : ℝ → U → U} {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U}
  {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  [Nonempty M.carrier] [Nonempty N.carrier]
  (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')
  (FM : InstantonFloer.Closed.OrientedFrame M.orientation)
  (FN : InstantonFloer.Closed.OrientedFrame N.orientation)

/-- The core of the collars is the core of the low feet. -/
theorem core_orbitCollarsOfFlow : (orbitCollarsOfFlow S).core = coreCircle (lowFoot φ κ b) := by
  ext y
  show C (halfLineMk 1, y) ∉ range C' ↔ _
  refine ⟨fun h => by_contra fun hy => h ⟨_, (S.inCollar_eq_outCollar hy one_pos).symm⟩,
    fun hy => ?_⟩
  rintro ⟨⟨s, z⟩, h⟩
  rw [S.inCollar_mk one_pos] at h
  rcases (halfLineCoord_nonneg s).eq_or_lt with hs | hs
  · rw [show s = halfLineMk 0 from hs ▸ (halfLineMk_coord s).symm, S.outCollar_zero] at h
    exact S.outEnd_ne_incl _ _ h
  · rw [S.outCollar_pos _ hs] at h
    refine (notMem_coreCircle_iff S.isFlow S.isNarrowBox S.injective_low
      S.mem_range_low S.mem_range_high y).2 ⟨_, (S.isOpenEmbedding_incl.injective h).trans ?_⟩ hy
    simp [orbitPoint, S.isFlow.map_zero]

/-- **The core** of the trace model is the core of the low feet. -/
theorem traceModelOfFlow_core :
    (traceModelOfFlow S FM FN).core = coreCircle (lowFoot φ κ b) :=
  core_orbitCollarsOfFlow S

/-- **The crossing** of the trace model is that of the flow. -/
theorem traceModelOfFlow_across {y : M.carrier}
    (hy : y ∉ (traceModelOfFlow S FM FN).core) :
    (traceModelOfFlow S FM FN).across y = crossMap φ κ κ' y :=
  ((orbitCollarsOfFlow S).eq_of_low_eq_high
    (S.inCollar_eq_outCollar (traceModelOfFlow_core S FM FN ▸ hy) one_pos)).2.1

/-- The core of the other end is the core of the high feet. -/
theorem symm_core_orbitCollarsOfFlow :
    (orbitCollarsOfFlow S).symm.core = coreCircle (highFoot φ κ' b) := by
  ext z
  constructor
  · intro h
    by_contra hz
    obtain ⟨hy, e⟩ := S.crossMap_back' hz
    have h1 := (orbitCollarsOfFlow S).eq_of_low_eq_high (S.inCollar_eq_outCollar hy one_pos)
    rw [e] at h1
    exact h1.2.1 ▸ ((orbitCollarsOfFlow S).across_symm h1.1).1 <| h
  · intro hz
    by_contra h
    obtain ⟨h1, h2, -⟩ := (orbitCollarsOfFlow S).symm.across_symm h
    have hy : (orbitCollarsOfFlow S).symm.across z ∉ coreCircle (lowFoot φ κ b) := fun hm => by
      rw [← core_orbitCollarsOfFlow S] at hm
      exact h1 hm
    have h3 := (orbitCollarsOfFlow S).eq_of_low_eq_high (S.inCollar_eq_outCollar hy one_pos)
    have h4 : crossMap φ κ κ' ((orbitCollarsOfFlow S).symm.across z) = z := h3.2.1.symm.trans h2
    exact (S.crossMap_back hy).1 (h4.symm ▸ hz)

/-- **The crossing runs onto the complement of the core of the high feet.** -/
theorem image_across_traceModelOfFlow :
    (traceModelOfFlow S FM FN).across '' (traceModelOfFlow S FM FN).coreᶜ =
      (coreCircle (highFoot φ κ' b))ᶜ := by
  rw [← symm_core_orbitCollarsOfFlow S]
  refine subset_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact ((orbitCollarsOfFlow S).across_symm hy).1
  · obtain ⟨h1, h2, -⟩ := (orbitCollarsOfFlow S).symm.across_symm hz
    exact ⟨_, h1, h2⟩

/-- The core has no inner point. -/
theorem interior_core_traceModelOfFlow : interior (traceModelOfFlow S FM FN).core = ∅ := by
  set O := orbitCollarsOfFlow S
  refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
  have hopen : IsOpen (O.low '' (univ ×ˢ interior O.core)) :=
    O.isLocalDiffeomorph_low.isLocalHomeomorph.isOpenMap _ (isOpen_univ.prod isOpen_interior)
  obtain ⟨x, ⟨⟨s, y'⟩, ⟨-, hy'⟩, rfl⟩, -, hh⟩ := (dense_range_inter S).inter_open_nonempty _ hopen
    ⟨_, mem_image_of_mem O.low (mk_mem_prod (mem_univ (halfLineMk 0)) hy)⟩
  exact ((O.mem_range_high_iff).1 hh).2 (interior_subset hy')

/-- The lines of the collars are the orbits seen from the ends. -/
theorem traceModelOfFlow_collar :
    let D := traceModelOfFlow S FM FN
    (∀ q, C q ∈ D.lower.domain ∧ D.lower.base (C q) = q.2) ∧
      ∀ q, C' q ∈ D.upper.domain ∧ D.upper.base (C' q) = q.2 :=
  ⟨fun q => ⟨Or.inl ⟨q, rfl⟩, ((orbitCollarsOfFlow S).foot_low q.1 q.2).1⟩,
    fun q => ⟨Or.inl ⟨q, rfl⟩, ((orbitCollarsOfFlow S).symm.foot_low q.1 q.2).1⟩⟩

/-- **The lines of the cylinder are orbits:** a point over `y` has foot `y`. -/
theorem traceModelOfFlow_cylinder (z : M.carrier × unitInterval) :
    let D := traceModelOfFlow S FM FN
    cylinderMap W φ κ κ' b C z ∈ D.lower.domain ∧
      D.lower.base (cylinderMap W φ κ κ' b C z) = z.1 := by
  intro D
  obtain ⟨y, t⟩ := z
  by_cases h : cylDen (tubeHeight φ κ b y) t = 0
  · have hy := S.notMem_core_of_tubeHeight_nonpos (cylDen_eq_zero t.2.2 h).2
    obtain ⟨hz, hback, -⟩ :=
      (orbitCollarsOfFlow S).across_symm (core_orbitCollarsOfFlow S ▸ hy)
    rw [cylinderMap, if_pos h, ← traceModelOfFlow_across S FM FN
      (traceModelOfFlow_core S FM FN ▸ hy), ← S.outCollar_zero]
    exact ⟨Or.inr ⟨(halfLineMk 0, (orbitCollarsOfFlow S).across y), ⟨mem_univ _, hz⟩, rfl⟩,
      ((orbitCollarsOfFlow S).foot_high _ _).1.trans hback⟩
  · rw [cylinderMap, if_neg h]
    exact (traceModelOfFlow_collar S FM FN).1 (_, y)

/-- **The lines.**  Finitely many whole orbits, the centre and one ascending orbit lie on a
one-manifold. -/
theorem traceModelOfFlow_lines {z₀ : N.carrier} (hz₀ : z₀ ∈ coreCircle (highFoot φ κ' b))
    (E : Finset M.carrier) (hE : ∀ y ∈ E, y ∉ (traceModelOfFlow S FM FN).core) :
    let D := traceModelOfFlow S FM FN
    ∃ C₀ : Set W.carrier, IsEmbeddedOneManifold C₀ ∧ D.centre ∈ C₀ ∧
      (∀ x ∈ D.lower.domain, D.lower.base x ∈ E → x ∈ C₀) ∧
      ∀ x ∈ D.upper.domain, D.upper.base x = z₀ → x ∈ C₀ := by
  intro D
  set O := orbitCollarsOfFlow S
  have hz : z₀ ∈ O.symm.core := (symm_core_orbitCollarsOfFlow S).symm ▸ hz₀
  obtain ⟨C₀, h1, h2, h3, h4, h5⟩ := S.exists_isEmbeddedOneManifold_orbits E
    (fun y hy => (notMem_coreCircle_iff S.isFlow S.isNarrowBox S.injective_low
      S.mem_range_low S.mem_range_high y).1 (traceModelOfFlow_core S FM FN ▸ hE y hy))
    (z₀ := z₀) fun ⟨⟨t, y⟩, h⟩ => hz ⟨_, (incl_orbitPoint_low S t y).symm.trans
      ((congrArg ι (h.trans (S.isFlow.map_zero _).symm)).trans
        ((incl_orbitPoint_high S 0 z₀).trans (by simp [OrbitCollars.symm]; rfl)))⟩
  refine ⟨C₀, h1, h2, fun x hx hxE => ?_, fun x hx hxz => ?_⟩
  · by_cases hl : x ∈ range O.low
    · obtain ⟨⟨s, y⟩, rfl⟩ := hl
      have hb : O.foot (O.low (s, y)) = y := (O.foot_low s y).1
      replace hxE : y ∈ E := hb ▸ hxE
      rcases (halfLineCoord_nonneg s).eq_or_lt with hs | hs
      · rw [show O.low (s, y) = W.inEnd y by
          rw [show s = halfLineMk 0 from hs ▸ (halfLineMk_coord s).symm]
          exact S.inCollar_zero y]
        exact (h3 y hxE).1
      · rw [show O.low (s, y) = ι (orbitPoint φ κ (Real.log (halfLineCoord s), y)) from
          S.inCollar_pos _ hs]
        exact (h3 y hxE).2.2 _
    · obtain ⟨z, -, rfl, e⟩ := O.exists_high_eq hx hl
      have hy := hE _ hxE
      have e' : z = crossMap φ κ κ' (O.foot (O.high (halfLineMk 0, z))) :=
        e.symm.trans (traceModelOfFlow_across S FM FN hy)
      rw [show O.high (halfLineMk 0, z) = W.outEnd z from S.outCollar_zero z, e']
      exact (h3 _ hxE).2.1
  · by_cases hl : x ∈ range O.symm.low
    · obtain ⟨⟨s, z⟩, rfl⟩ := hl
      obtain rfl : z = z₀ := (O.symm.foot_low s z).1.symm.trans hxz
      rcases (halfLineCoord_nonneg s).eq_or_lt with hs | hs
      · rw [show O.symm.low (s, z) = W.outEnd z by
          rw [show s = halfLineMk 0 from hs ▸ (halfLineMk_coord s).symm]
          exact S.outCollar_zero z]
        exact h4
      · rw [show O.symm.low (s, z) = ι (orbitPoint φ κ' (-Real.log (halfLineCoord s), z)) from
          S.outCollar_pos _ hs]
        exact h5 _
    · obtain ⟨y, hy, rfl, e⟩ := O.symm.exists_high_eq hx hl
      refine absurd hz ?_
      rw [← hxz, show D.upper.base (O.symm.high (halfLineMk 0, y)) = O.across y from
        (O.symm.foot_high _ y).1]
      exact (O.across_symm hy).1

/-- **Both readings are positive.** -/
theorem isPositive_traceModelOfFlow :
    (traceModelOfFlow S FM FN).lower.IsPositive W.orientation ∧
      (traceModelOfFlow S FM FN).upper.IsPositive W.orientation := by
  set D := traceModelOfFlow S FM FN
  set O := orbitCollarsOfFlow S
  have hk : ∀ k, coordEquiv (EuclideanSpace.basisFun (Fin 3) ℝ k) = coordBasis k := fun k => by
    show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv coordBasis (Equiv.refl _) _ = _
    rw [← OrthonormalBasis.coe_toBasis, Basis.equiv_apply]
    rfl
  have hne : ∀ {x}, x ∈ D.lower.domain ∨ x ∈ D.upper.domain → x ≠ D.centre := fun {x} h e => by
    rcases h with h | h
    exacts [D.centre_notMem.1 (e ▸ h), D.centre_notMem.2 (e ▸ h)]
  constructor
  · refine D.lower.isPositive_of_isEndFrame
      (FloerAnalysis.isEndFrame_inEnd W (halfLineMk 0) (FloerAnalysis.isPositiveFrame_frameMap FM))
      coordEquiv hk (D.continuousOn_T.mono fun x hx => hne (.inl hx))
      (fun x hx => D.T_ne_zero x (hne (.inl hx))) (fun x hx h0 => ?_)
      (fun y => (traceModelOfFlow_inEnd S FM FN y).2.2.2.2)
      fun y => (traceModelOfFlow_inEnd S FM FN y).2.2.2.1
    have hb := (isRegular_traceModelOfFlow S FM FN).lower_end x hx h0
    refine ⟨O.foot x, ?_⟩
    show W.inEnd (O.foot x) = x
    by_cases hl : x ∈ range O.low
    · obtain ⟨⟨s, y⟩, rfl⟩ := hl
      rw [(O.foot_low s y).1, show s = halfLineMk 0 from le_antisymm (not_lt.1 fun h =>
        hb ((O.isInteriorPoint_low_iff s y).2 h)) (halfLineCoord_nonneg s) ▸
          (halfLineMk_coord s).symm]
      exact (S.inCollar_zero y).symm
    · obtain ⟨z, hz, rfl, -⟩ := O.exists_high_eq hx hl
      replace h0 : O.orbitTimeAt (O.high (halfLineMk 0, z)) = 0 := h0
      rw [(O.foot_high _ z).2, halfLineCoord_mk_of_nonneg le_rfl, orbitTime_zero, sub_zero] at h0
      exact absurd h0 (orbitLength_pos (O.symm.ratio_pos hz)).ne'
  · refine D.upper.isPositive_of_isEndFrame
      (FloerAnalysis.isEndFrame_outEnd W (halfLineMk 0) (FloerAnalysis.isPositiveFrame_frameMap FN))
      coordEquiv hk (D.continuousOn_T.mono fun x hx => hne (.inr hx))
      (fun x hx => D.T_ne_zero x (hne (.inr hx))) (fun x hx h0 => ?_)
      (fun z => (traceModelOfFlow_outEnd S FM FN z).2.2.2.2)
      fun z => (traceModelOfFlow_outEnd S FM FN z).2.2.2.1
    have hb := (isRegular_traceModelOfFlow S FM FN).upper_end x hx h0
    refine ⟨O.symm.foot x, ?_⟩
    show W.outEnd (O.symm.foot x) = x
    by_cases hl : x ∈ range O.symm.low
    · obtain ⟨⟨s, y⟩, rfl⟩ := hl
      rw [(O.symm.foot_low s y).1, show s = halfLineMk 0 from le_antisymm (not_lt.1 fun h =>
        hb ((O.symm.isInteriorPoint_low_iff s y).2 h)) (halfLineCoord_nonneg s) ▸
          (halfLineMk_coord s).symm]
      exact (S.outCollar_zero y).symm
    · obtain ⟨z, hz, rfl, -⟩ := O.symm.exists_high_eq hx hl
      replace h0 : O.symm.orbitTimeAt (O.symm.high (halfLineMk 0, z)) = 0 := h0
      rw [(O.symm.foot_high _ z).2, halfLineCoord_mk_of_nonneg le_rfl, orbitTime_zero,
        sub_zero] at h0
      exact absurd h0 (orbitLength_pos (O.symm.symm.ratio_pos hz)).ne'

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
