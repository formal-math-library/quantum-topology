import Canon.Bridge.Proofs.Export.Skein.VerticalLift
import Canon.Lemmas.Skein.MullerBasisProof.Smoothing.Vertical
import Canon.Lemmas.Skein.MullerBasisProof.Straighten.Transverse
import Canon.Lemmas.Skein.MullerShift.HalfDiscChart
import Canon.Other.Proofs.Lemmas.Skein.HalfPlanePoint
import Canon.Other.Proofs.Lemmas.Skein.TangleMap
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.VerticalPoint

/-!
# Tangles of bands over a simple diagram as diagrams of curves

A stated tangle over a surface is given by bands or by framed curves.  Bands that stand vertically
over a simple diagram are isotopic to the vertical bands over a diagram of curves without double
points.

## Main results

* `isTangleBand_vertPoint`: the vertically framed curves over a system of curves and arcs.
* `exists_isDiagramLift_isotopicB`: the diagram of curves of a tangle of bands.
-/

open Set Function Topology
open Skein Skein.MullerSmoothing Skein.KRel
open Canon.Skein (endTime endTime_mem vertPoint shadowVelocity)
open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.MullerDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {n m : ℕ}

/-- At a boundary point of an oriented half-disc exactly the directions along the boundary line go
to directions along the boundary. -/
theorem mfderiv_apply_zero_ne_zero {ψ : EuclideanHalfSpace 2 → F} (hψ : IsOrientedHalfDisc o ψ)
    {x : EuclideanHalfSpace 2} (hx : x.1 0 = 0) {w : EuclideanSpace ℝ (Fin 2)} (hw : w 0 ≠ 0) :
    (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x w) 0 ≠ 0 := by
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x
  have key : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 = 0 → (L v) 0 = 0 :=
    Canon.Skein.mfderiv_apply_zero_of_isBoundaryPoint
      (hψ.1.mdifferentiableAt (by simp)) ((Canon.Skein.isBoundaryPoint_halfPlane x).2 hx)
      ((hψ.2.2.2 x).2 hx)
  intro h
  have hL : Surjective L := (Surface.AnnulusExtension.bijective_mfderiv_of_preserves hψ.2.1 x).2
  obtain ⟨p, hp⟩ := hL (EuclideanSpace.single 0 1)
  have hsplit : p = (p 0 / w 0) • w + (p - (p 0 / w 0) • w) := by abel
  have h2 : (L (p - (p 0 / w 0) • w)) 0 = 0 := key _ (by simp [div_mul_cancel₀ _ hw])
  have h1 : (L p) 0 = 0 := by
    rw [hsplit, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, h2]
    simp [show (L w) 0 = 0 from h]
  rw [hp] at h1
  simp at h1

/-- An end that is transverse to the boundary in some chart is transverse to it. -/
theorem shadowVelocity_apply_zero_ne_zero {γ : Fin m → ℝ → F} {q : Fin m × Bool}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ q.1) (Icc 0 1)) (h : IsTransverseEnd o γ q) :
    shadowVelocity (γ q.1) (endTime q.2) 0 ≠ 0 := by
  obtain ⟨ψ, w, X, Y, hψ, hw, hX, hY, hX0, hX', hwin⟩ := h
  obtain ⟨k, e⟩ := q
  set D : Set ℝ := Icc 0 (min w 1)
  have hw1 : 0 < min w 1 := lt_min hw one_pos
  have h0 : (0 : ℝ) ∈ D := ⟨le_rfl, hw1.le⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) D 0 :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc hw1 0 h0)
  obtain ⟨s, hs, hder⟩ := exists_hasDerivAt_fromEnd e
  have hφ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fromEnd e) D 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) s) :=
    (hder 0).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have hmaps : D ⊆ fromEnd e ⁻¹' Icc (0 : ℝ) 1 := fun x hx =>
    fromEnd_mem_Icc e ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
  have hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ k) (Icc 0 1) (fromEnd e 0) :=
    (hγ _ (hmaps h0)).mdifferentiableWithinAt (by simp)
  have hcomp := HasMFDerivWithinAt.comp 0 hg.hasMFDerivWithinAt hφ hmaps
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasFDerivWithinAt f
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f 0)) D 0 := fun hf =>
    (hf.differentiable (by simp) 0).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
  have hwin' : ∀ x ∈ D, 0 ≤ X x ∧ γ k (fromEnd e x) = ψ (halfPlanePt (X x) (Y x)) :=
    fun x hx => hwin x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
  have hq := HalfPlaneBand.hasMFDerivWithinAt_pt h0 (hd hX) (hd hY) fun x hx => (hwin' x hx).1
  have hG := (hψ.1.mdifferentiableAt (by simp)
    (x := HalfPlaneBand.pt (X 0) (Y 0))).hasMFDerivAt.comp_hasMFDerivWithinAt 0 hq
  have heq : ∀ x ∈ D, (γ k ∘ fromEnd e) x = (ψ ∘ fun x => HalfPlaneBand.pt (X x) (Y x)) x := by
    intro x hx
    show γ k (fromEnd e x) = _
    rw [(hwin' x hx).2, halfPlanePt_eq_pt]
    rfl
  have e1 := DFunLike.congr_fun
    (hu.eq hcomp (hG.congr_of_eventuallyEq (Filter.mem_inf_of_right heq) (heq 0 h0))) (1 : ℝ)
  set D₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ k) (Icc 0 1) (fromEnd e 0) with hD₁
  set v : EuclideanSpace ℝ (Fin 2) := HalfPlaneBand.planeMap
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv X 0))
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv Y 0)) (1 : ℝ) with hv
  have hv0 : v 0 ≠ 0 := by simpa [hv, HalfPlaneBand.planeMap_apply_zero] using hX'
  have e2 : D₁ s = mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (HalfPlaneBand.pt (X 0) (Y 0)) v := by
    have h1 : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) s) 1 = s := by simp
    rw [← h1]
    exact e1
  have e3 : D₁ s = s • D₁ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have h := mfderiv_apply_zero_ne_zero hψ (x := HalfPlaneBand.pt (X 0) (Y 0)) (by
    simp [← halfPlanePt_eq_pt, halfPlanePt_val_zero, hX0]) hv0
  intro h0'
  refine h ?_
  have h4 : D₁ 1 0 = 0 := by
    rwa [show endTime (k, e).2 = fromEnd e 0 by cases e <;> simp [endTime]] at h0'
  show (show EuclideanSpace ℝ (Fin 2) from _) 0 = 0
  rw [← e2, e3]
  simp [h4]

/-- The vertically framed curves over a system of curves and arcs with transverse ends are a tangle,
when their heights are between `0` and `1` and differ at two ends over one boundary edge.  The pairs
`f i t` and `g j t` are the heights and the lengths of the framing vectors. -/
theorem isTangleBand_vertPoint {c : Fin n → ℝ → F} {γ : Fin m → ℝ → F} (h : IsLoopArcSystem c γ)
    (htr : ∀ j b, shadowVelocity (γ j) (endTime b) 0 ≠ 0) {f : Fin n → ℝ → ℝ × ℝ}
    {g : Fin m → ℝ → ℝ × ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hfp : ∀ i, Periodic (f i) 1)
    (hfI : ∀ i t, f i t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) (hg : ∀ j, ContDiffOn ℝ ∞ (g j) (Icc 0 1))
    (hgI : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, g j t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ))
    (hne : ∀ p q : Fin m × Bool, p ≠ q →
      Canon.Skein.SameBoundaryEdge (γ p.1 (endTime p.2)) (γ q.1 (endTime q.2)) →
      (g p.1 (endTime p.2)).1 ≠ (g q.1 (endTime q.2)).1) :
    Canon.Skein.IsTangleBand (fun i t => vertPoint (c i t) (f i t).1 (f i t).2)
      fun j t => vertPoint (γ j t) (g j t).1 (g j t).2 := by
  have hs := h.isCurveSystem
  have hv : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (Canon.Skein.arcVelocity (fun u => (γ j u, (g j u).1)) t).1 = shadowVelocity (γ j) t :=
    fun j t ht => Canon.Skein.arcVelocity_prodMk_fst ht
      ((h.contMDiffOn j t ht).mdifferentiableWithinAt (by simp))
      ((hg j).fst.contMDiffOn t ht |>.mdifferentiableWithinAt (by simp))
  have hb : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (γ j t) ↔ t = 0 ∨ t = 1 :=
    h.mem_boundary_iff
  refine
    { loops :=
        { smooth := fun i => Canon.Skein.contMDiff_vertPoint (hs.contMDiff i) (hf i).fst.contMDiff
            (hf i).snd.contMDiff
          periodic := fun i t => by
            simp only [hs.periodic i t, hfp i t]
          injective := fun i j s t e => hs.eq_imp i j s t (congrArg Prod.fst e)
          independent := fun i t => Canon.Skein.linearIndependent_vertical (fun e => ?_)
            (hfI i t).2.ne' }
      smooth := fun j => Canon.Skein.contMDiffOn_vertPoint (h.contMDiffOn j) (hg j).fst.contMDiffOn
        (hg j).snd.contMDiffOn
      injective := fun i j s hs t ht e => h.eq_imp i j s hs t ht (congrArg Prod.fst e)
      disjoint := fun i j s t ht e => h.ne_curve j i s t ht (congrArg Prod.fst e).symm
      loop_height := fun i t => (hfI i t).1
      arc_height := fun j t ht => (hgI j t ht).1
      loop_interior := hs.isInteriorPoint
      arc_interior := fun j t ht => ?_
      end_boundary := fun j b => (hb j _ (endTime_mem b)).2 (by cases b <;> simp [endTime])
      transverse := fun j b => by
        show (Canon.Skein.arcVelocity (fun u => (γ j u, (g j u).1)) (endTime b)).1 0 ≠ 0
        rw [hv j _ (endTime_mem b)]
        exact htr j b
      independent := fun j t ht => Canon.Skein.linearIndependent_vertical (fun e => ?_)
        (hgI j t ht).2.ne'
      vertical := fun j b => ⟨_, (hgI j _ (endTime_mem b)).2, rfl⟩
      heights_ne := hne }
  · refine hs.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring ?_)
    exact (Canon.Skein.curveVelocity_prodMk_fst ((hs.contMDiff i).mdifferentiableAt (by simp))
      ((hf i).fst.contMDiff.mdifferentiableAt (by simp))).symm.trans e
  · refine ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _ |>.2 fun hbd => ?_
    obtain rfl | rfl := (hb j t (Ioo_subset_Icc_self ht)).1 hbd
    exacts [ht.1.ne rfl, ht.2.ne rfl]
  · refine h.mfderivWithin_ne_zero j t ht (ContinuousLinearMap.ext_ring ?_)
    exact (hv j t ht).symm.trans e

/-- **Tangles over simple diagrams.**  A stated tangle of bands that stands vertically over a simple
diagram is isotopic to the vertical bands over a stated diagram `α` without double points.  The
closed curves of `α` are those of the simple diagram, the arcs of `α` are homotopic to its arcs `γ`
with fixed ends, and the states and the order of the ends are those of the tangle. -/
theorem exists_isDiagramLift_isotopicB [T2Space F] (o : Manifold.Orientation (𝓡∂ 2) F)
    {T : StatedSurfaceTangle (𝓡∂ 2) F} (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1))
    (hf : ∀ z : F, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) :
    ∃ (α : Canon.Skein.StatedTangle F) (γ : Fin α.numArcs → ℝ → F) (η : α.End → ℝ),
      α.IsEmbeddedDiagram ∧ (∃ T', Export.IsDiagramLift α T' ∧ T.IsotopicB T') ∧
      IsLoopArcSystem (Export.loopShadow α.toTangle) γ ∧
      (⋃ i, range (Export.loopShadow α.toTangle i)) ∪ (⋃ j, γ j '' Icc 0 1) =
        Prod.fst '' T.1.1 ∧
      (∀ j, HomotopicRelEnds (γ j) (Export.arcShadow α.toTangle j)) ∧
      (∀ e : α.End, ((α.endPoint e).proj.1, η e) ∈ T.1.2 (α.state e)) ∧
      ∀ e e' : α.End, η e < η e' → (α.endPoint e).height < (α.endPoint e').height := by
  obtain ⟨n, m, c, γ, ζ, η, ρ, σ, h, hρ, hc, hsm, hd, hbd, hinj, hne, hζ, hη, hU, hmk, hsub⟩ :=
    exists_vertical_of_ordConnected T hD hf
  have hγ : IsArcFamily (𝓡∂ 2) (⋃ i, range (c i)) γ := ⟨hsm, hd, hbd, hinj, fun k x hx hm => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
    exact hne k i t x hx ht.symm⟩
  have hC : IsClosed (⋃ i, range (c i)) := isClosed_iUnion_of_finite fun i =>
    (Function.Periodic.compact_of_continuous (hc.periodic i) one_ne_zero
      (hc.contMDiff i).continuous).isClosed
  obtain ⟨γ', h', hγ', htr, hends, hhom, hq⟩ := hγ.exists_mk_eq_transverse (o := o)
    (fun p hp => by
      obtain ⟨ψ, hψ, h0, -⟩ := exists_isOrientedHalfDisc_subset o hp Filter.univ_mem
      exact ⟨ψ, hψ, h0 ▸ congrArg ψ (halfPlane_ext
        ((halfPlanePt_val_zero 0 0).trans (max_self 0)) (halfPlanePt_val_one 0 0))⟩) hC
    (fun p hp => by
      obtain ⟨i, s, t, -, rfl⟩ := hp
      exact mem_iUnion.2 ⟨i, s, rfl⟩) hρ hη h
  have hS : IsLoopArcSystem c γ' := ⟨hc, hγ'.contMDiffOn, hγ'.mfderivWithin_ne_zero,
    hγ'.mem_boundary_iff, hγ'.eq_imp, fun j i s t ht e =>
      hγ'.notMem j t ht (mem_iUnion.2 ⟨i, s, e.symm⟩)⟩
  have hsig : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le (by simp)
  have hb := isTangleBand_vertPoint hS
    (fun j b => shadowVelocity_apply_zero_ne_zero (q := (j, b)) (hγ'.contMDiffOn j) (htr (j, b)))
    (f := fun i t => (Real.sigmoid (ζ i t), 1)) (g := fun j t => (Real.sigmoid (η j t), 1))
    (fun i => (hsig.comp (hζ i).1).prodMk contDiff_const)
    (fun i t => congrArg (fun x => (Real.sigmoid x, (1 : ℝ))) ((hζ i).2 t))
    (fun i t => ⟨⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, mem_Ioi.2 one_pos⟩)
    (fun j => (hsig.comp_contDiffOn (hη j)).prodMk contDiffOn_const)
    (fun j t _ => ⟨⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, mem_Ioi.2 one_pos⟩)
    fun p q hpq hcc e => by
      have hm : ∀ e : Fin m × Bool, ((endTime e.2, 0) : ℝ × ℝ) ∈ bandRect := fun e =>
        ⟨endTime_mem e.2, by norm_num⟩
      have hb : ∀ e : Fin m × Bool,
          verticalBand (γ' e.1) (η e.1) ρ (endTime e.2, 0) ∈
            bandSystemSet (fun i => verticalBand (c i) (ζ i) ρ)
              (fun k => verticalBand (γ' k) (η k) ρ) ∧
          verticalBand (γ' e.1) (η e.1) ρ (endTime e.2, 0) ∈
            ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) := fun e =>
        ⟨.inr (mem_iUnion.2 ⟨e.1, _, hm e, rfl⟩),
          (h'.1.2.2.2.2.1 e.1 _ (hm e)).2 (by cases e.2 <;> simp [endTime])⟩
      have he := h'.2.2.2 _ (hb p).1 _ (hb q).1 (hb p).2 (hb q).2 (connectedComponentIn_eq hcc)
        (by simpa [verticalBand] using Real.sigmoid_injective e)
      obtain ⟨h1, h2⟩ := h'.1.2.2.2.1 _ _ _ (hm p) _ (hm q) he
      refine hpq (Prod.ext h1 ?_)
      have h3 := congrArg Prod.fst h2
      revert h3
      rcases p.2 <;> rcases q.2 <;> simp [endTime]
  let α : Canon.Skein.StatedTangle F := ⟨⟨n, m, _, _, hb⟩, fun p => σ p.1 p.2⟩
  have hα : α.IsEmbeddedDiagram := ⟨fun i t => ⟨1, one_pos, rfl⟩, fun j t _ => ⟨1, one_pos, rfl⟩,
    hc.eq_imp, fun i j s t ht e => hS.ne_curve j i s t ht e.symm, hS.eq_imp⟩
  have hband : Export.IsBandLift α ζ η ρ (StatedTangle.ofParam h' σ) := ⟨h', rfl⟩
  obtain ⟨T', hT'⟩ := Export.exists_diagramLift hα
  have hiso : T.IsotopicB T' := by
    obtain ⟨ρ', hρ', hT'⟩ := hT'
    refine ((isotopicB_equivalence.quot_mk_eq_iff _ _).1 (hmk.trans (hq σ))).trans
      (hband.isotopicB hα hT' hρ hρ' (fun i => (hζ i).1) (fun i => (hζ i).2)
        (fun i => hsig.comp (hζ i).1) (fun i t => congrArg Real.sigmoid ((hζ i).2 t)) hη
        (fun j => hsig.comp_contDiffOn (hη j)) fun p q _ hpq => Real.sigmoid_lt hpq)
  have hend : ∀ j b, γ' j (endTime b) = γ j (endTime b) := fun j b => by
    cases b
    exacts [(hends j).1, (hends j).2]
  refine ⟨α, γ, fun e => η e.1 (endTime e.2), hα, ⟨T', hT', hiso⟩,
    ⟨hc, hsm, hd, hbd, hinj, fun j i s t ht => hne j i s t ht⟩, hU, hhom, fun e => hsub _ ?_,
    fun e e' hee => Real.sigmoid_lt hee⟩
  obtain ⟨j, b⟩ := e
  refine ⟨j, 0, by norm_num, ?_⟩
  cases b
  · exact .inl ⟨rfl, Prod.ext (hend j false).symm (by simp [verticalBand, endTime])⟩
  · exact .inr ⟨rfl, Prod.ext (hend j true).symm (by simp [verticalBand, endTime])⟩

end Published.Links.MullerDiagram

end
