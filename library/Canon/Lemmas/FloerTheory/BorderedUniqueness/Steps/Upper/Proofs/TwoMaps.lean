/-
Lemmas only: an upper step from its two maps.
-/
import Canon.Lemmas.BorderedFloer.Crossings
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.BandTopCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Map
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.SplitCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.StepData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.GoodPathExists

/-!
# An upper step

A step between two nodes through a middle node follows from the maps of its two halves, the units
of their counts on the capped pieces, split counts at both ends and the algebra of these counts.
The paths are chosen in the order of the definition of a step: the marks meet every region of all
diagrams in question, one right path at each node is good, and the split paths share their cut-off.

## Main results

* `FloerTheory.BorderedUniqueness.isStep_of_twoMaps`: the step.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Qw : Set (GluedSurface L H)}
  {a₀ a₁ a₂ : Fin H.genus → Circle → GluedSurface L H}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **An upper step from two maps.** -/
theorem isStep_of_twoMaps (h₀ : IsRightNode L H Qw a₀) (h₁ : IsRightNode L H Qw a₁)
    (h₂ : IsRightNode L H Qw a₂)
    (hxx₁ : CurveFamily.Crosses (S := (gluedBased L H).Surface) a₀ a₁)
    (h3₁ : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a₀ ∩ circleSet a₁ = ∅)
    (hxx₂ : CurveFamily.Crosses (S := (gluedBased L H).Surface) a₁ a₂)
    (h3₂ : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a₁ ∩ circleSet a₂ = ∅)
    {b₀ b₁ b₂ : Fin (gluedBased L H).d → Circle → GluedSurface L H}
    (hd₀ : IsDiagramFamily (gluedBased L H) b₀)
    (hx₀ : CurveFamily.Crosses (gluedBased L H).lower b₀)
    (hd₁ : IsDiagramFamily (gluedBased L H) b₁)
    (hx₁ : CurveFamily.Crosses (gluedBased L H).lower b₁)
    (hd₂ : IsDiagramFamily (gluedBased L H) b₂)
    (hx₂ : CurveFamily.Crosses (gluedBased L H).lower b₂)
    (hb₀ : ∀ k, range (b₀ k) = range (upperWith L H a₀ k))
    (hb₂ : ∀ k, range (b₂ k) = range (upperWith L H a₂ k))
    (θ₁ θ₂ : Fin H.genus → GluedSurface L H)
    {R₁ R₂ S₀ S₂ : Fin 2 → SymmetricProductSpace (GluedSurface L H) H.genus →
      SymmetricProductSpace (GluedSurface L H) H.genus → Prop}
    (htri₁ : HasTriangleUnits h₀ h₁ hxx₁ h3₁ θ₁ R₁)
    (htri₂ : HasTriangleUnits h₁ h₂ hxx₂ h3₂ θ₂ R₂)
    (hpair₀ : HasPairUnits h₀ S₀) (hpair₂ : HasPairUnits h₂ S₂)
    {A : Type} [Fintype A] [DecidableEq A] (eL : A → L.Generator) (dA : Matrix A A (ZMod 2))
    (hs₀ : HasSplitCounts L h₀.diagram eL dA) (hs₂ : HasSplitCounts L h₂.diagram eL dA)
    (eA₁ : {p : A × MatchedGenerator L h₁.diagram eL //
        chosenIdem L eL p.1 = matchedIdem L h₁.diagram p.2} →
        (withCircles (isDiagramFamily_lower (gluedBased L H)) hd₁ hx₁).Generator)
    (heA₁ : Injective eA₁)
    (hmap₁ : ∀ eA₀ : {p : A × MatchedGenerator L h₀.diagram eL //
        chosenIdem L eL p.1 = matchedIdem L h₀.diagram p.2} →
        (withCircles (isDiagramFamily_lower (gluedBased L H)) hd₀ hx₀).Generator,
      (∀ p t, SymmetricProductSpace.mk t = (eA₀ p).1 →
        range t = left L H '' (eL p.1.1).1 ∪ right L H '' p.1.2.1.1) →
      HasUpperMap h₀ h₁ hxx₁ h3₁ hd₀ hx₀ hd₁ hx₁ θ₁ eL eA₀ eA₁)
    (hmap₂ : ∀ eA₂ : {p : A × MatchedGenerator L h₂.diagram eL //
        chosenIdem L eL p.1 = matchedIdem L h₂.diagram p.2} →
        (withCircles (isDiagramFamily_lower (gluedBased L H)) hd₂ hx₂).Generator,
      (∀ p t, SymmetricProductSpace.mk t = (eA₂ p).1 →
        range t = left L H '' (eL p.1.1).1 ∪ right L H '' p.1.2.1.1) →
      HasUpperMap h₁ h₂ hxx₂ h3₂ hd₁ hx₁ hd₂ hx₂ θ₂ eL eA₁ eA₂)
    (hequiv : ∀ [Fintype (MatchedGenerator L h₀.diagram eL)]
      [DecidableEq (MatchedGenerator L h₀.diagram eL)]
      [Fintype (MatchedGenerator L h₁.diagram eL)]
      [Fintype (MatchedGenerator L h₂.diagram eL)]
      [DecidableEq (MatchedGenerator L h₂.diagram eL)]
      (G : Matrix (MatchedGenerator L h₀.diagram eL) (MatchedGenerator L h₁.diagram eL) (ZMod 2))
      (G' : Matrix (MatchedGenerator L h₁.diagram eL) (MatchedGenerator L h₂.diagram eL) (ZMod 2))
      (dR₀ : Matrix (MatchedGenerator L h₀.diagram eL) (MatchedGenerator L h₀.diagram eL)
        (ZMod 2))
      (dR₂ : Matrix (MatchedGenerator L h₂.diagram eL) (MatchedGenerator L h₂.diagram eL)
        (ZMod 2)),
      IsIdemCompatible (matchedIdem L h₀.diagram) (matchedIdem L h₁.diagram) G →
      IsIdemCompatible (matchedIdem L h₁.diagram) (matchedIdem L h₂.diagram) G' →
      IsIdemCompatible (matchedIdem L h₀.diagram) (matchedIdem L h₀.diagram) dR₀ →
      IsIdemCompatible (matchedIdem L h₂.diagram) (matchedIdem L h₂.diagram) dR₂ →
      IsTriangleCount h₀ h₁ θ₁ R₁ eL G → IsTriangleCount h₁ h₂ θ₂ R₂ eL G' →
      IsDiscCount h₀ S₀ eL dR₀ → IsDiscCount h₂ S₂ eL dR₂ →
      dR₀ * dR₀ = 0 → dR₂ * dR₂ = 0 → dR₀ * (G * G') = (G * G') * dR₂ →
      IsMatrixEquivalence (matchedIdem L h₀.diagram) dR₀ (matchedIdem L h₂.diagram) dR₂
        (G * G')) :
    IsStep L h₀.diagram h₂.diagram eL dA univ := by
  classical
  intro _ _ _ _ _ _ e he
  obtain ⟨e', he'⟩ := exists_gluedPairs L h₂.diagram eL
  refine ⟨e', he', fun X hX hXi => ?_⟩
  -- generators of the glued diagrams of the ends as generators of the families
  obtain ⟨γ₀, hγ₀, hhat₀⟩ := exists_gluedEquiv h₀ hd₀ hx₀ hb₀
  obtain ⟨γ₂, hγ₂, hhat₂⟩ := exists_gluedEquiv h₂ hd₂ hx₂ hb₂
  obtain ⟨Fs₀, hFs₀, hFs₀i, hwFs₀, hs₀⟩ := hs₀ e he
  obtain ⟨Fs₂, hFs₂, hFs₂i, hwFs₂, hs₂⟩ := hs₂ e' he'
  have hm₁ := hmap₁ (fun p => γ₀ (e p)) fun p t ht => he p t (ht.trans (hγ₀ _))
  have hm₂ := hmap₂ (fun p => γ₂ (e' p)) fun p t ht => he' p t (ht.trans (hγ₂ _))
  -- the curves
  obtain ⟨C₀, hC₀, hC₀i, hwC₀, hl₀, hbC₀, hlC₀, haC₀⟩ := exists_nodeCurves h₀ hd₀ hx₀
  obtain ⟨C₁, hC₁, hC₁i, hwC₁, -, hbC₁, -, haC₁⟩ := exists_nodeCurves h₁ hd₁ hx₁
  obtain ⟨C₂, hC₂, hC₂i, hwC₂, -, hbC₂, -, haC₂⟩ := exists_nodeCurves h₂ hd₂ hx₂
  have hlow : circleSet (gluedBased L H).lower = circleSet (lowerCircle L H) :=
    circleSet_comp (lowerCircle L H) (lowerIndex L H)
  have hCc : IsClosed (C₀ ∪ (C₁ ∪ C₂)) := hC₀.union (hC₁.union hC₂)
  have hCi : interior (C₀ ∪ (C₁ ∪ C₂)) = ∅ :=
    interior_union_eq_empty hC₀ hC₀i (interior_union_eq_empty hC₁ hC₁i hC₂i)
  have hwC : gluedBasepoint L H ∉ C₀ ∪ (C₁ ∪ C₂) := fun h =>
    h.elim hwC₀ fun h => h.elim hwC₁ hwC₂
  refine ⟨X ∪ ((C₀ ∪ (C₁ ∪ C₂)) ∪ (Fs₀ ∪ Fs₂)), hX.union (hCc.union (hFs₀.union hFs₂)),
    interior_union_eq_empty hX hXi (interior_union_eq_empty hCc hCi
      (interior_union_eq_empty hFs₀ hFs₀i hFs₂i)), fun Q₀ F₀ hQ₀ hF₀ hF₀i hw₀ hQF₀ hoff₀ => ?_⟩
  let F : Set (GluedSurface L H) := F₀ ∪ ((C₀ ∪ (C₁ ∪ C₂)) ∪ (Fs₀ ∪ Fs₂))
  have hFc : IsClosed F := hF₀.union (hCc.union (hFs₀.union hFs₂))
  have hFi : interior F = ∅ := interior_union_eq_empty hF₀ hF₀i
    (interior_union_eq_empty hCc hCi (interior_union_eq_empty hFs₀ hFs₀i hFs₂i))
  have hwF : gluedBasepoint L H ∉ F := fun h => h.elim hw₀ fun h => h.elim hwC fun h =>
    h.elim hwFs₀ hwFs₂
  let Y : Set (GluedSurface L H) := X ∪ F
  have hYc : IsClosed Y := hX.union hFc
  have hYi : interior Y = ∅ := interior_union_eq_empty hX hXi hFi
  -- the marks
  obtain ⟨Qa, hQa, hQaY, hm₁⟩ := hm₁ Y hYc hYi
  obtain ⟨Qb, hQb, hQbY, hm₂⟩ := hm₂ Y hYc hYi
  obtain ⟨Qc, hQc, hQcY, hQcoff, hs₀⟩ := hs₀ Y hYc hYi
  obtain ⟨Qd, hQd, hQdY, hQdoff, hs₂⟩ := hs₂ Y hYc hYi
  obtain ⟨M₀, hM₀, hM₀Y, -, hmeet₀⟩ := exists_diagramMarks (gluedBased L h₀.diagram) hYi
  obtain ⟨M₁, hM₁, hM₁Y, -, hmeet₁⟩ := exists_diagramMarks
    (withCircles (isDiagramFamily_lower (gluedBased L H)) hd₁ hx₁) hYi
  choose T₁ hT₁f hT₁Y hT₁off hT₁meet using fun i => exists_finite_marks
    (withTriple (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h₀ i).1
      (capped_of_node h₁ i).1 (capped_of_node h₀ i).2.1 hxx₁ (capped_of_node h₁ i).2.1 (h3₁ i)) hYi
  choose T₂ hT₂f hT₂Y hT₂off hT₂meet using fun i => exists_finite_marks
    (withTriple (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h₁ i).1
      (capped_of_node h₂ i).1 (capped_of_node h₁ i).2.1 hxx₂ (capped_of_node h₂ i).2.1 (h3₂ i)) hYi
  let Q : Set (GluedSurface L H) :=
    Q₀ ∪ Qa ∪ Qb ∪ Qc ∪ Qd ∪ M₀ ∪ M₁ ∪ (⋃ i, T₁ i) ∪ ⋃ i, T₂ i
  have hQY : Disjoint Q Y := disjoint_left.2 fun z hz hzY => by
    obtain (((((((((h | h) | h) | h) | h) | h) | h) | h) | h)) := hz
    · refine disjoint_left.1 hQF₀ h ?_
      obtain (hz | hz | hz) := hzY
      exacts [.inl (.inl hz), .inr hz, .inl (.inr hz)]
    · exact disjoint_left.1 hQaY h (.inl hzY)
    · exact disjoint_left.1 hQbY h (.inl hzY)
    · exact disjoint_left.1 hQcY h (.inl hzY)
    · exact disjoint_left.1 hQdY h (.inl hzY)
    · exact disjoint_left.1 hM₀Y h hzY
    · exact disjoint_left.1 hM₁Y h hzY
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hT₁Y i) hi hzY
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hT₂Y i) hi hzY
  refine ⟨Q, F, ?_, hFc, hFi, hwF, hQY, fun z hz => ?_, fun M D hQM hMF hD => ?_⟩
  · exact (((((((hQ₀.union hQa).union hQb).union hQc).union hQd).union hM₀).union hM₁).union
      (finite_iUnion hT₁f)).union (finite_iUnion hT₂f)
  · have hzF : z ∉ F := fun h => disjoint_left.1 hQY hz (.inr h)
    rintro (h | h)
    · exact hzF (.inr (.inl (.inl (hl₀ (hlow ▸ h)))))
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      replace hk : z ∈ range (b₂ k) := (range_upper_gluedDiagram h₂ hb₂ k).le hk
      exact hzF (.inr (.inl (.inr (.inr (hbC₂ (mem_iUnion.2 ⟨k, hk⟩))))))
  -- data
  have hMC : Disjoint M (C₀ ∪ (C₁ ∪ C₂)) :=
    hMF.mono_right (subset_union_left.trans subset_union_right)
  have hM0 : Disjoint M C₀ := hMC.mono_right subset_union_left
  have hM1 : Disjoint M C₁ := hMC.mono_right (subset_union_left.trans subset_union_right)
  have hM2 : Disjoint M C₂ := hMC.mono_right (subset_union_right.trans subset_union_right)
  have hMf : M.Finite := hD 0 ▸ (D 0).isData.1
  have hwM : gluedBasepoint L H ∈ M := hD 0 ▸ (D 0).w_mem (0 : Fin 1)
  obtain ⟨Δ₁, Δ₂, D₀, Dm, hD₀, hDm, hΔ₁, hΔ₂⟩ := exists_stepData (hxx₁ := hxx₁) (h3₁ := h3₁)
    (hxx₂ := hxx₂) (h3₂ := h3₂) D hD (fun i => hM0.mono_right (hlC₀ i))
    (hM0.mono_right haC₀) (hM1.mono_right haC₁) (hM2.mono_right haC₂)
    (fun i p hp => (hT₁meet i p hp).imp fun z hz =>
      ⟨hQM (.inl (.inr (mem_iUnion.2 ⟨i, hz.1⟩))), hz.2⟩)
    (fun i p hp => (hT₂meet i p hp).imp fun z hz => ⟨hQM (.inr (mem_iUnion.2 ⟨i, hz.1⟩)), hz.2⟩)
  have hM₀l : Disjoint M (circleSet (lowerCircle L H) ∪ circleSet b₀) :=
    (hM0.mono_right hl₀).union_right (hM0.mono_right hbC₀)
  have hM₁l : Disjoint M (circleSet (lowerCircle L H) ∪ circleSet b₁) :=
    (hM0.mono_right hl₀).union_right (hM1.mono_right hbC₁)
  obtain ⟨Ta, hTa, hm₁⟩ := hm₁ M D₀ Dm Δ₁ hMf (fun z hz => hQM (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hz)))))))))
    (hM₀l.union_right (hM1.mono_right hbC₁)) (fun i => (hD₀ i).1) (fun i => (hDm i).1) hΔ₁
  obtain ⟨Tb, hTb, hm₂⟩ := hm₂ M Dm D Δ₂ hMf (fun z hz => hQM (.inl (.inl (.inl (.inl (.inl (.inl (.inr hz))))))))
    (hM₁l.union_right (hM2.mono_right hbC₂)) (fun i => (hDm i).1) hD hΔ₂
  -- units near the complex structure
  obtain ⟨Oa, hOa, Na, hNa, hua⟩ := htri₁.exists_counts eL Δ₁ (fun i => (hΔ₁ i).1) hTa
  obtain ⟨Ob, hOb, Nb, hNb, hub⟩ := htri₂.exists_counts eL Δ₂ (fun i => (hΔ₂ i).1) hTb
  obtain ⟨Np₀, hNp₀, hu₀⟩ := hpair₀.exists_counts eL D₀
  obtain ⟨Np₂, hNp₂, hu₂⟩ := hpair₂.exists_counts eL D
  obtain ⟨Na', hNa', hm₁⟩ := hm₁ Oa hOa Na hNa
  obtain ⟨Nb', hNb', hm₂⟩ := hm₂ Ob hOb Nb hNb
  obtain ⟨Ns₀, hNs₀, hs₀⟩ := hs₀ M D₀ (fun z hz => hQM (.inl (.inl (.inl (.inl (.inl (.inr hz)))))))
    (hMF.mono_right ((subset_union_left.trans subset_union_right).trans subset_union_right))
    fun i => (hD₀ i).1
  obtain ⟨Ns₂, hNs₂, hs₂⟩ := hs₂ M D (fun z hz => hQM (.inl (.inl (.inl (.inl (.inr hz))))))
    (hMF.mono_right ((subset_union_right.trans subset_union_right).trans subset_union_right)) hD
  refine ⟨M, D₀, fun z hz => hQM (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (hz))))))))), hMF.mono_right subset_union_left,
    fun i => (hD₀ i).1, fun N₀ hN₀ => ⟨Nb' ∩ Nb ∩ Np₂ ∩ Ns₂,
      inter_mem (inter_mem (inter_mem hNb' hNb) hNp₂) hNs₂, fun J₁ hJ₁ hgood₂ => ?_⟩⟩
  obtain ⟨⟨⟨hJ₁b, hJ₁u⟩, hJ₁p⟩, hJ₁s⟩ := hJ₁
  obtain ⟨J₁₁, hJ₁₁, hgood₁⟩ := exists_isGoodRight (fun i => isAdmissible_cappedDiagram h₁ i) Dm
    (fun i => (hDm i).2.1) (fun i => (hDm i).2.2)
    (inter_mem (inter_mem (inter_mem hNa' hNb') hNa) hNb)
  obtain ⟨⟨⟨hJ₁₁a, hJ₁₁b⟩, hJ₁₁u⟩, hJ₁₁u'⟩ := hJ₁₁
  obtain ⟨J₁₀, hJ₁₀, hgood₀⟩ := exists_isGoodRight (fun i => isAdmissible_cappedDiagram h₀ i) D₀
    (fun i => (hD₀ i).2.1) (fun i => (hD₀ i).2.2)
    (inter_mem (inter_mem (inter_mem (inter_mem hN₀ hNa') hNa) hNp₀) hNs₀)
  obtain ⟨⟨⟨⟨hJ₁₀n, hJ₁₀a⟩, hJ₁₀u⟩, hJ₁₀p⟩, hJ₁₀s⟩ := hJ₁₀
  refine ⟨J₁₀, ⟨mem_univ _, hJ₁₀n⟩, hgood₀, fun V₀ hV₀ hswV₀ => ?_⟩
  obtain ⟨Ka, hKa, KRa, hKRa, hfa, Va, hVa, hswa, hm₁⟩ :=
    hm₁ J₁₀ J₁₁ hJ₁₀a hJ₁₁a hgood₀ hgood₁
  obtain ⟨Kb, hKb, KRb, hKRb, hfb, Vb, hVb, hswb, hm₂⟩ :=
    hm₂ J₁₁ J₁ hJ₁₁b hJ₁b hgood₁ hgood₂
  obtain ⟨Vc, hVc, hswc, hs₀⟩ := hs₀ J₁₀ hJ₁₀s hgood₀
  obtain ⟨Vd, hVd, hswd, hs₂⟩ := hs₂ J₁ hJ₁s hgood₂
  refine ⟨V₀ ∩ Va ∩ Vb ∩ Vc ∩ Vd, (((hV₀.inter hVa).inter hVb).inter hVc).inter hVd,
    subset_inter (subset_inter (subset_inter (subset_inter hswV₀ hswa) hswb) hswc) hswd,
    fun U P E hU hUM hUV hEM hEP hsplit => ?_⟩
  -- one cut-off
  obtain ⟨χ, V₁, hχ, hχI, hχ1, hV₁, hV₁d, hV₁C, hV₁M, hχ0, hP', hnhds⟩ :=
    exists_targetCutoff h₂ D hgood₂ hU hUM E hEM hEP hsplit
  obtain ⟨E₀, Ea, hE₀M, hE₀P, hsplit₀, hEaM, hpa⟩ := exists_sourceData h₀ hd₀ hx₀ hb₀ hMf hwM
    hM₀l D₀ (fun i => (hD₀ i).1) hgood₀ hχ hχI hV₁ hV₁d hV₁C hV₁M hχ0
    (fun p hp => (hmeet₀ p hp).imp fun z hz => ⟨hQM (.inl (.inl (.inl (.inr hz.1)))), hz.2⟩) hχ1
  refine ⟨U, _, E₀, hU, hUM, fun x hx => (hUV hx).1.1.1.1, hE₀M, hE₀P, hsplit₀,
    fun O₀ hO₀ hPO₀ => ?_⟩
  obtain ⟨E₁, hE₁M, hE₁P⟩ := exists_middleData h₁ hd₁ hx₁ hMf hwM hM₁l Dm (fun i => (hDm i).1)
    hgood₁ hχ hχI hV₁ hV₁d hV₁C hV₁M hχ0
    fun p hp => (hmeet₁ p hp).imp fun z hz => ⟨hQM (.inl (.inl (.inr hz.1))), hz.2⟩
  obtain ⟨Eb, hEbM, hpb⟩ := exists_gluedData_isPath h₂ hd₂ hx₂ hb₂ E
  obtain ⟨OPa, hOPa, hPa, OPm, hOPm, hPm, hma⟩ :=
    hm₁ χ V₁ hχ hχI hV₁ hV₁d hV₁C hV₁M hχ0 (fun x hx => hχ1 x fun h => hx (hUV h).1.1.1.2)
      Ea E₁ hEaM hE₁M (hpa _ hE₀P) hE₁P
  obtain ⟨OPm', hOPm', hPm', OPb, hOPb, hPb, hmb⟩ :=
    hm₂ χ V₁ hχ hχI hV₁ hV₁d hV₁C hV₁M hχ0 (fun x hx => hχ1 x fun h => hx (hUV h).1.1.2)
      E₁ Eb hE₁M (hEbM.trans hEM) hE₁P (hpb _ hP')
  obtain ⟨Osa, hOsa, hPsa, hsa⟩ := hs₀ U _ E₀ hU hUM (fun x hx => (hUV hx).1.2) hE₀M hE₀P
    hsplit₀
  obtain ⟨Osb, hOsb, hPsb, hsb⟩ := hs₂ U P E hU hUM (fun x hx => (hUV hx).2) hEM hEP hsplit
  have hPb' : P ∈ OPb := mem_of_mem_nhds (hnhds ▸ hOPb.mem_nhds hPb)
  obtain ⟨J₀, hJ₀, hJ₀p, hJ₀r⟩ := FarFloer.Based.Isotopy.exists_mem_of_holdsForGenericPath E₀
    (holdsForGenericPath_isRegularBothWays E₀) hE₀P
    (((hO₀.inter hOPa).inter hOsa).mem_nhds ⟨⟨hPO₀, hPa⟩, hPsa⟩)
  obtain ⟨Jm, hJm, hJmp, hJmr⟩ := FarFloer.Based.Isotopy.exists_mem_of_holdsForGenericPath E₁
    (holdsForGenericPath_isRegularBothWays E₁) hE₁P
    ((hOPm.inter hOPm').mem_nhds ⟨hPm, hPm'⟩)
  refine ⟨OPb ∩ Osb, hOPb.inter hOsb, ⟨hPb', hPsb⟩, fun J hJ hJp hJr =>
    ⟨J₀, hJ₀.1.1, hJ₀p, hJ₀r, ?_⟩⟩
  let _ := Fintype.ofEquiv _ γ₀
  let _ := Fintype.ofEquiv _ γ₂
  have := (withCircles (isDiagramFamily_lower (gluedBased L H)) hd₁ hx₁).finite_generator
  let _ := Fintype.ofFinite (withCircles (isDiagramFamily_lower (gluedBased L H)) hd₁ hx₁).Generator
  have := finite_generators (H := h₁.diagram)
  let _ := Fintype.ofFinite (MatchedGenerator L h₁.diagram eL)
  obtain ⟨F₁, G, hG, hGf, hF₁, hF₁out, hF₁b⟩ := hma J₀ hJ₀.1.2 Jm hJm.1 (hpa _ hJ₀p) hJmp
    (isRegularBothWays_gluedDiagram h₀ hd₀ hx₀ hb₀ hJ₀r) hJmr
  obtain ⟨F₂, G', hG', hG'f, hF₂, hF₂out, hF₂b⟩ := hmb Jm hJm.2 J hJ.1 hJmp (hpb _ hJp) hJmr
    (isRegularBothWays_gluedDiagram h₂ hd₂ hx₂ hb₂ hJr)
  obtain ⟨dR₀, hR₀, hq₀, hdR₀⟩ := hsa J₀ hJ₀.2 hJ₀p hJ₀r
  obtain ⟨dR₂, hR₂, hq₂, hdR₂⟩ := hsb J hJ.2 hJp hJr
  exact hasStepMap_of_halves γ₀ γ₂ heA₁ (hhat₀ J₀) (hhat₂ J)
    (hatMatrix_mul_self E₀ (isAdmissible_gluedDiagram h₀) hJ₀p hJ₀r)
    (hatMatrix_mul_self E (isAdmissible_gluedDiagram h₂) hJp hJr) hR₀ hR₂ hq₀ hq₂ (fun y => y.2)
    hG hG' hF₁ hF₂ hF₁out hF₁b hF₂out hF₂b
    (hequiv G G' dR₀ dR₂ hG hG' hR₀ hR₂
      (hua J₁₀ hJ₁₀u Ka hKa J₁₁ hJ₁₁u KRa hKRa hfa G hGf)
      (hub J₁₁ hJ₁₁u' Kb hKb J₁ hJ₁u KRb hKRb hfb G' hG'f)
      (hu₀ J₁₀ hJ₁₀p hgood₀ dR₀ hdR₀) (hu₂ J₁ hJ₁p hgood₂ dR₂ hdR₂))

end FloerTheory.BorderedUniqueness
