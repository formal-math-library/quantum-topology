/-
Lemmas only: data and counts at the nodes of a step, from good right paths and one cut-off.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.Paths
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.Setting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.StepCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.StepPaths

/-!
# Data and counts of a step

Data of the capped pieces of the target give data of the two capped triples and of the pieces of
the other nodes.  One cut-off serves the split paths at all nodes: it comes from a split path of
the target and gives data of the source and of the middle.  Near the complex structure the counts
on the pieces have the units.

## Main results

* `FloerTheory.BorderedUniqueness.exists_stepData`: the data on the pieces.
* `FloerTheory.BorderedUniqueness.exists_targetCutoff`, `exists_sourceData`, `exists_middleData`:
  split paths of data.
* `FloerTheory.BorderedUniqueness.exists_gluedEquiv`: the generators and their hat matrices.
* `FloerTheory.BorderedUniqueness.HasTriangleUnits.exists_counts`,
  `HasPairUnits.exists_counts`: the counts.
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

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

section Ends

variable {a : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Qw a)

/-- The glued diagram of a node is admissible. -/
theorem isAdmissible_gluedDiagram : (gluedBased L h.diagram).IsAdmissible :=
  FarFloer.Based.isAdmissible_of_isCircleWitness (D := gluedBased L h.diagram) (Q := Qw)
    (by rw [upper_gluedBased h.system h.crosses]; exact h.witness)

variable {b : Fin (gluedBased L H).d → Circle → GluedSurface L H}
  (hd : IsDiagramFamily (gluedBased L H) b)
  (hx : CurveFamily.Crosses (gluedBased L H).lower b)
  (hb : ∀ k, range (b k) = range (upperWith L H a k))

include hb

/-- **The generators** of the glued diagram are those of the family, with the same hat matrices. -/
theorem exists_gluedEquiv :
    ∃ γ : (gluedBased L h.diagram).Generator ≃
        (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator,
      (∀ x, (γ x).1 = x.1) ∧
      ∀ J : ℝ → ∀ x : SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d,
          TangentSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) x →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) x,
        hatMatrix (gluedBased L h.diagram) J =
          (hatMatrix (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx) J).submatrix
            γ γ := by
  have hT : torus (range ∘ (gluedBased L h.diagram).upper) = torus (range ∘ b) :=
    upperTorus_gluedDiagram h hd hx hb
  exact ⟨{ toFun := fun x => ⟨x.1, x.2.1, hT.le x.2.2⟩
           invFun := fun x => ⟨x.1, x.2.1, hT.ge x.2.2⟩
           left_inv := fun _ => Subtype.ext rfl
           right_inv := fun _ => Subtype.ext rfl }, fun _ => rfl,
    fun J => Matrix.ext fun x y => (hatMatrix_gluedDiagram h hd hx hb J x y _ _ rfl rfl).symm⟩

/-- **Data with the family** from data of the glued diagram, with the same paths. -/
theorem exists_gluedData_isPath (E : AnalyticData (gluedBased L h.diagram)) :
    ∃ E' : AnalyticData (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx),
      E'.marked = E.marked ∧ ∀ J, E.IsPath J → E'.IsPath J := by
  obtain ⟨E', hm, hV, hg⟩ := exists_gluedData h hd hx hb E
  refine ⟨E', hm, fun J hJ => ?_⟩
  unfold FarFloer.Based.NearlySymmetricData.IsPath at hJ ⊢
  rw [hV, hg]
  exact hJ

omit hb in
/-- **The cut-off at the target.** -/
theorem exists_targetCutoff (D : (i : Fin 2) → AnalyticData (cappedBased L h.diagram i))
    {J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hgood : IsGoodRight L h.diagram D J) {M : Set (GluedSurface L H)}
    {U : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)} (hU : IsOpen U)
    (hUM : switchSet L h.diagram M ⊆ U)
    {P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (E : AnalyticData (gluedBased L h.diagram)) (hEM : E.marked = M) (hP : E.IsPath P)
    (hsplit : IsScaledSplit (S := (gluedBased L H).Surface) (leftCore L H) (rightCore L H) J U P) :
    ∃ (χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ)
      (V₁ : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)),
      ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∉ U, χ x = 1) ∧ IsOpen V₁ ∧
      SymmetricProductSpace.mk ''
        {p : Fin L.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ V₁ ∧
      (∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → x ∈ V₁) ∧
      (∀ x, (∃ p ∈ points x, p ∈ M) → x ∈ V₁) ∧ (∀ x ∈ V₁, χ x = 0) ∧
      E.IsPath (blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ J) ∧
      𝓝 (blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ J) = 𝓝 P := by
  have hsp := isSplitPiece_cappedBased L H 0
  obtain ⟨hCU, hKW⟩ := cores_subset_parts (L := L) (H := H)
  let E' : AnalyticData ((gluedBased L h.diagram).recount (n := L.genus + H.genus) rfl) :=
    { marked := E.marked
      nearDiagonal := E.nearDiagonal
      metric := E.metric
      isData := E.isData
      meetsEveryRegion := E.meetsEveryRegion
      disjoint_closure := E.disjoint_closure
      w_mem := E.w_mem }
  obtain ⟨-, -, -, hd, -, -, hg⟩ := (D 0).isData
  obtain ⟨χ, V₁, hχ, hχI, hχ1, hV₁, hV₁d, hV₁C, hV₁M, hχ0, hP', hn⟩ :=
    exists_cutoff_of_isPath (D := gluedBased L h.diagram) rfl E' (isOpen_leftPart L H)
      (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) hCU hKW hsp.isCompact_left.isClosed
      hd hg (hgood.2 0).1 hgood.1 hU hP hsplit fun x hx => hUM <| by
        rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, hpM⟩
        · refine Or.inr fun hn => hp ?_
          rw [SymmetricProductSpace.points_mk, Multiset.coe_nodup, List.nodup_ofFn] at hn
          exact hn
        · exact Or.inl ⟨p, hp, hpM.imp (fun h => hEM ▸ h) id⟩
  exact ⟨χ, V₁, hχ, hχI, hχ1, hV₁, hV₁d, hV₁C, fun x ⟨p, hp, hpM⟩ => hV₁M x ⟨p, hp, hEM ▸ hpM⟩,
    hχ0, hP', hn⟩

section Paths

variable {M : Set (GluedSurface L H)} (hM : M.Finite) (hwM : gluedBasepoint L H ∈ M)
  (hoff : Disjoint M (circleSet (lowerCircle L H) ∪ circleSet b))
  {J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
    (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
  (D : (i : Fin 2) → AnalyticData (cappedBased L h.diagram i)) (hD : ∀ i, (D i).marked = M)
  (hgood : IsGoodRight L h.diagram D J)
  {χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ}
  (hχ : ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
  {V₁ : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)} (hV₁ : IsOpen V₁)
  (hV₁d : SymmetricProductSpace.mk ''
    {p : Fin L.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ V₁)
  (hV₁C : ∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → x ∈ V₁)
  (hV₁M : ∀ x, (∃ p ∈ points x, p ∈ M) → x ∈ V₁) (hχ0 : ∀ x ∈ V₁, χ x = 0)

include hM hwM hoff hD hgood hχ hχI hV₁ hV₁d hV₁C hV₁M hχ0

/-- **Data of the source** with the split path, and the same for the family. -/
theorem exists_sourceData
    (hmeet : MeetsEveryRegion (range ∘ (gluedBased L h.diagram).lower)
      (range ∘ (gluedBased L h.diagram).upper) M)
    {U : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)}
    (hχ1 : ∀ x ∉ U, χ x = 1) :
    ∃ (E₀ : AnalyticData (gluedBased L h.diagram))
      (E : AnalyticData (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx)),
      E₀.marked = M ∧
      E₀.IsPath (blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ J) ∧
      (let P := blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
          (disjoint_leftPart_rightPart L H) χ J;
        IsScaledSplit (S := (gluedBased L H).Surface) (leftCore L H) (rightCore L H) J U P) ∧
      E.marked = M ∧ ∀ K, E₀.IsPath K → E.IsPath K := by
  have hoff₀ : M ⊆ offCurves (range ∘ (gluedBased L h.diagram).lower)
      (range ∘ (gluedBased L h.diagram).upper) := fun z hz => by
    rintro (h' | h')
    · exact disjoint_left.1 hoff hz
        (.inl ((circleSet_comp (lowerCircle L H) (lowerIndex L H)) ▸ h'))
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h'
      exact disjoint_left.1 hoff hz
        (.inr (mem_iUnion.2 ⟨k, (range_upper_gluedDiagram h hb k).le hk⟩))
  obtain ⟨B, hB⟩ := exists_data_marked (gluedBased L h.diagram) hM hoff₀ (fun _ => hwM) hmeet
  let B' : AnalyticData ((gluedBased L h.diagram).recount (n := L.genus + H.genus) rfl) :=
    { marked := B.marked
      nearDiagonal := B.nearDiagonal
      metric := B.metric
      isData := B.isData
      meetsEveryRegion := B.meetsEveryRegion
      disjoint_closure := B.disjoint_closure
      w_mem := B.w_mem }
  have hsp := isSplitPiece_cappedBased L H 0
  obtain ⟨hCU, hKW⟩ := cores_subset_parts (L := L) (H := H)
  obtain ⟨-, -, hWo, hWd, hWM, -, hg⟩ := (D 0).isData
  rw [hD 0] at hWM
  obtain ⟨E', P, rfl, hm, hP, hs⟩ := exists_splitData (D := gluedBased L h.diagram) rfl B'
    (isOpen_leftPart L H) (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H)
    hsp.isCompact_left hCU hsp.isCompact hKW hg hWo hWd
    (fun y ⟨p, hp, hpM⟩ => by
      obtain ⟨r, rfl⟩ := SymmetricProductSpace.mk_surjective y
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
      exact hWM ⟨r, ⟨k, hB ▸ hpM⟩, rfl⟩)
    (hgood.2 0).1 hgood.1 hχ hχI (fun x hx => hχ0 x (hV₁C x hx)) hχ1 hV₁ hV₁d
    (fun x ⟨p, hp, hpM⟩ => hV₁M x ⟨p, hp, hB ▸ hpM⟩) hχ0
  let E₀ : AnalyticData (gluedBased L h.diagram) :=
    { marked := E'.marked
      nearDiagonal := E'.nearDiagonal
      metric := E'.metric
      isData := E'.isData
      meetsEveryRegion := E'.meetsEveryRegion
      disjoint_closure := E'.disjoint_closure
      w_mem := E'.w_mem }
  obtain ⟨E, hEm, hEP⟩ := exists_gluedData_isPath h hd hx hb E₀
  exact ⟨E₀, E, hm.trans hB, hP, hs, hEm.trans (hm.trans hB), hEP⟩

omit hb in
/-- **Data of the middle** with the scaled product as a path. -/
theorem exists_middleData
    (hmeet : MeetsEveryRegion
      (range ∘ (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).lower)
      (range ∘ (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).upper) M) :
    ∃ E : AnalyticData (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx),
      E.marked = M ∧ E.IsPath (blockPath (S := GluedSurface L H) (isOpen_leftPart L H)
        (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) χ J) := by
  have hoff₁ : M ⊆ offCurves
      (range ∘ (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).lower)
      (range ∘ (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).upper) := fun z hz h' =>
    disjoint_left.1 hoff hz (h'.imp
      (fun h' => (circleSet_comp (lowerCircle L H) (lowerIndex L H)) ▸ h') fun h' => h')
  obtain ⟨B, hB⟩ := exists_data_marked
    (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx) hM hoff₁ (fun _ => hwM) hmeet
  obtain ⟨-, -, hWo, hWd, hWM, -, hg⟩ := (D 0).isData
  rw [hD 0] at hWM
  exact exists_blockData B hB hWo hWd hWM hg (hgood.2 0).1 hgood.1 hχ hχI hV₁ hV₁d hV₁C hV₁M hχ0

end Paths

end Ends

section Pieces

variable {a₀ a₁ a₂ : Fin H.genus → Circle → GluedSurface L H}
  {h₀ : IsRightNode L H Qw a₀} {h₁ : IsRightNode L H Qw a₁} {h₂ : IsRightNode L H Qw a₂}
  {hxx₁ : CurveFamily.Crosses (S := (gluedBased L H).Surface) a₀ a₁}
  {h3₁ : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a₀ ∩ circleSet a₁ = ∅}
  {hxx₂ : CurveFamily.Crosses (S := (gluedBased L H).Surface) a₁ a₂}
  {h3₂ : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a₁ ∩ circleSet a₂ = ∅}

/-- **Data on the pieces** from data at the target: of both triples, the source and the middle,
with decreasing open sets. -/
theorem exists_stepData {M : Set (GluedSurface L H)}
    (D : (i : Fin 2) → AnalyticData (cappedBased L h₂.diagram i)) (hD : ∀ i, (D i).marked = M)
    (hl : ∀ i, Disjoint M (circleSet (cappedBased L H i).lower)) (ha₀ : Disjoint M (circleSet a₀))
    (ha₁ : Disjoint M (circleSet a₁)) (ha₂ : Disjoint M (circleSet a₂))
    (hmeet₁ : ∀ i, ∀ p ∉ ⋃ j, ⋃ c, range ((withTriple
        (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h₀ i).1 (capped_of_node h₁ i).1
        (capped_of_node h₀ i).2.1 hxx₁ (capped_of_node h₁ i).2.1 (h3₁ i)).curve j c),
      ∃ z ∈ M, z ∈ connectedComponentIn (⋃ j, ⋃ c, range ((withTriple
        (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h₀ i).1 (capped_of_node h₁ i).1
        (capped_of_node h₀ i).2.1 hxx₁ (capped_of_node h₁ i).2.1 (h3₁ i)).curve j c))ᶜ p)
    (hmeet₂ : ∀ i, ∀ p ∉ ⋃ j, ⋃ c, range ((withTriple
        (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h₁ i).1 (capped_of_node h₂ i).1
        (capped_of_node h₁ i).2.1 hxx₂ (capped_of_node h₂ i).2.1 (h3₂ i)).curve j c),
      ∃ z ∈ M, z ∈ connectedComponentIn (⋃ j, ⋃ c, range ((withTriple
        (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h₁ i).1 (capped_of_node h₂ i).1
        (capped_of_node h₁ i).2.1 hxx₂ (capped_of_node h₂ i).2.1 (h3₂ i)).curve j c))ᶜ p) :
    ∃ (Δ₁ : (i : Fin 2) → MultiAnalyticData (withTriple (isDiagramFamily_lower (cappedBased L H i))
        (capped_of_node h₀ i).1 (capped_of_node h₁ i).1 (capped_of_node h₀ i).2.1 hxx₁
        (capped_of_node h₁ i).2.1 (h3₁ i)))
      (Δ₂ : (i : Fin 2) → MultiAnalyticData (withTriple (isDiagramFamily_lower (cappedBased L H i))
        (capped_of_node h₁ i).1 (capped_of_node h₂ i).1 (capped_of_node h₁ i).2.1 hxx₂
        (capped_of_node h₂ i).2.1 (h3₂ i)))
      (D₀ : (i : Fin 2) → AnalyticData (cappedBased L h₀.diagram i))
      (Dm : (i : Fin 2) → AnalyticData (cappedBased L h₁.diagram i)),
      (∀ i, (D₀ i).marked = M ∧ (D₀ i).nearDiagonal = (D₀ 0).nearDiagonal ∧
        (D₀ i).metric = (D₀ 0).metric) ∧
      (∀ i, (Dm i).marked = M ∧ (Dm i).nearDiagonal = (Dm 0).nearDiagonal ∧
        (Dm i).metric = (Dm 0).metric) ∧
      (∀ i, (Δ₁ i).marked = M ∧ (Δ₁ i).nearDiagonal = (Δ₁ 0).nearDiagonal ∧
        (Δ₁ i).metric = (Δ₁ 0).metric ∧
        (Δ₁ i).nearDiagonal ⊆ (D₀ i).nearDiagonal ∩ (Dm i).nearDiagonal) ∧
      ∀ i, (Δ₂ i).marked = M ∧ (Δ₂ i).nearDiagonal = (Δ₂ 0).nearDiagonal ∧
        (Δ₂ i).metric = (Δ₂ 0).metric ∧
        (Δ₂ i).nearDiagonal ⊆ (Dm i).nearDiagonal ∩ (D i).nearDiagonal := by
  obtain ⟨hMf, -, hVo, hVd, hVM, -, hg⟩ := (D 0).isData
  obtain ⟨-, -, hV'o, hV'd, hV'M, -, -⟩ := (D 1).isData
  rw [hD 0] at hMf hVM
  rw [hD 1] at hV'M
  have hwM : gluedBasepoint L H ∈ M := hD 0 ▸ (D 0).w_mem (0 : Fin 1)
  obtain ⟨Δ₂, hΔ₂⟩ := exists_tripleData h₁ h₂ hxx₂ h3₂ hMf hwM
    (disjoint_tripleCurves h₁ h₂ hxx₂ h3₂ hl ha₁ ha₂) hmeet₂ (D 0).metric hg (hVo.inter hV'o)
    (subset_inter hVd hV'd) (subset_inter hVM hV'M)
  obtain ⟨-, -, hWo, hWd, hWM, -, -⟩ := ((Δ₂ 0).pairData 0 1 (by decide)).isData
  have hWM' : SymmetricProductSpace.mk ''
      {p : Fin H.genus → (gluedBased L H).Surface | ∃ k, p k ∈ M} ⊆ (Δ₂ 0).nearDiagonal :=
    (hΔ₂ 0).1 ▸ hWM
  obtain ⟨Δ₁, hΔ₁⟩ := exists_tripleData h₀ h₁ hxx₁ h3₁ hMf hwM
    (disjoint_tripleCurves h₀ h₁ hxx₁ h3₁ hl ha₀ ha₁) hmeet₁ (D 0).metric hg hWo hWd hWM'
  choose D₀ hD₀m hD₀V hD₀g using fun i =>
    exists_cappedData_symm h₀ i ((Δ₁ i).pairData 0 1 (by decide))
  choose Dm hDmm hDmV hDmg using fun i =>
    exists_cappedData_symm h₁ i ((Δ₂ i).pairData 0 1 (by decide))
  refine ⟨Δ₁, Δ₂, D₀, Dm, fun i => ⟨(hD₀m i).trans (hΔ₁ i).1,
      ((hD₀V i).trans (hΔ₁ i).2.1).trans (hD₀V 0).symm,
      ((hD₀g i).trans (hΔ₁ i).2.2.2.1).trans ((hD₀g 0).trans (hΔ₁ 0).2.2.2.1).symm⟩,
    fun i => ⟨(hDmm i).trans (hΔ₂ i).1, ((hDmV i).trans (hΔ₂ i).2.1).trans (hDmV 0).symm,
      ((hDmg i).trans (hΔ₂ i).2.2.2.1).trans ((hDmg 0).trans (hΔ₂ 0).2.2.2.1).symm⟩,
    fun i => ⟨(hΔ₁ i).1, (hΔ₁ i).2.1, (hΔ₁ i).2.2.1, subset_inter (hD₀V i).ge
      ((hΔ₁ i).2.2.2.2.trans ((hDmV i).trans (hΔ₂ i).2.1).ge)⟩,
    fun i => ⟨(hΔ₂ i).1, (hΔ₂ i).2.1, (hΔ₂ i).2.2.1, subset_inter (hDmV i).ge ?_⟩⟩
  fin_cases i
  · exact (hΔ₂ 0).2.2.2.2.trans inter_subset_left
  · exact (hΔ₂ 1).2.2.2.2.trans inter_subset_right

variable {θ : Fin H.genus → GluedSurface L H}
  {R : Fin 2 → SymmetricProductSpace (GluedSurface L H) H.genus →
    SymmetricProductSpace (GluedSurface L H) H.genus → Prop}

/-- **Counts of triangles near the complex structure.** -/
theorem HasTriangleUnits.exists_counts {A : Type} (eL : A → L.Generator)
    (htri : HasTriangleUnits h₀ h₁ hxx₁ h3₁ θ R) {M : Set (GluedSurface L H)}
    (Δ : (i : Fin 2) → MultiAnalyticData (withTriple (isDiagramFamily_lower (cappedBased L H i))
      (capped_of_node h₀ i).1 (capped_of_node h₁ i).1 (capped_of_node h₀ i).2.1 hxx₁
      (capped_of_node h₁ i).2.1 (h3₁ i)))
    (hM : ∀ i, (Δ i).marked = M) {T : ℝ} (hT : 1 ≤ T) :
    ∃ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus))
        (fun _ => complexStructure (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      ∃ N ∈ nhds (X := EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
          (SymmetricProductSpace (gluedBased L H).Surface H.genus))
          (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      ∀ J ∈ N, ∀ J' ∈ N, ∀ J'' ∈ N, ∀ K ∈ O,
        (∀ i, (∀ k, ((Δ i).pairData 0 1 (by decide)).IsPath (![J, J', J''] k)) ∧
          IsTriangleFamily (S := (cappedBased L H i).Surface)
            (range ∘ (cappedBased L H i).lower) (range ∘ a₀) (range ∘ a₁) M (Δ i).nearDiagonal
            (Δ i).metric J J' J'' T K) →
        ∀ G : Matrix (MatchedGenerator L h₀.diagram eL) (MatchedGenerator L h₁.diagram eL)
            (ZMod 2),
          (∀ (i : Fin 2) y y' (t t' : Fin H.genus → GluedSurface L H),
            i ∈ h₀.diagram.occupied y.1 → i ∈ h₁.diagram.occupied y'.1 →
            range t = right L H '' y.1.1 → range t' = right L H '' y'.1.1 →
            G y y' = ((rigidTriangles (S := (gluedBased L H).Surface)
              (range ∘ (cappedBased L H i).lower) (range ∘ a₀) (range ∘ a₁)
              (cappedBased L H i).w K (SymmetricProductSpace.mk t) (SymmetricProductSpace.mk θ)
              (SymmetricProductSpace.mk t')).ncard : ZMod 2)) →
          IsTriangleCount h₀ h₁ θ R eL G := by
  choose O hO N hN hu using fun i => htri.exists_nhds i (Δ i) hT
  refine ⟨⋂ i, O i, iInter_mem.2 hO, ⋂ i, N i, iInter_mem.2 hN,
    fun J hJ J' hJ' J'' hJ'' K hK hf G hG => isTriangleCount_of_ncard Δ hM (fun i => (hf i).2) hG
      fun i => hu i J (mem_iInter.1 hJ i) J' (mem_iInter.1 hJ' i) J'' (mem_iInter.1 hJ'' i)
        ((hf i).1 0) ((hf i).1 1) ((hf i).1 2) K (mem_iInter.1 hK i) ?_⟩
  rw [hM i]
  exact (hf i).2

/-- **Counts of discs near the complex structure.** -/
theorem HasPairUnits.exists_counts {A : Type} (eL : A → L.Generator) (hpair : HasPairUnits h₀ R)
    (D : (i : Fin 2) → AnalyticData (cappedBased L h₀.diagram i)) :
    ∃ N ∈ nhds (X := EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus))
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      ∀ J ∈ N, IsGoodRight L h₀.diagram D J →
        ∀ dR : Matrix (MatchedGenerator L h₀.diagram eL) (MatchedGenerator L h₀.diagram eL)
            (ZMod 2),
          (∀ (i : Fin 2) y y' (z z' : (cappedBased L h₀.diagram i).Generator),
            i ∈ h₀.diagram.occupied y.1 → i ∈ h₀.diagram.occupied y'.1 →
            (∀ t, SymmetricProductSpace.mk t = z.1 → range t = right L H '' y.1.1) →
            (∀ t, SymmetricProductSpace.mk t = z'.1 → range t = right L H '' y'.1.1) →
            dR y y' = hatMatrix (cappedBased L h₀.diagram i) J z z') →
          IsDiscCount h₀ R eL dR := by
  choose A₀ _ hV hg using fun i => exists_cappedData h₀ i (D i)
  choose N hN hu using fun i => mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hpair i (A₀ i))
  refine ⟨⋂ i, N i, iInter_mem.2 hN, fun J hJ hgood dR hdR => ?_⟩
  have hp : ∀ i, (A₀ i).IsPath J := fun i => by
    unfold FarFloer.Based.NearlySymmetricData.IsPath
    rw [hV, hg]
    exact (hgood.2 i).1
  exact isDiscCount_of_hatMatrix A₀ hp hdR fun i => hu i ⟨mem_iInter.1 hJ i, hp i⟩

end Pieces

end FloerTheory.BorderedUniqueness
