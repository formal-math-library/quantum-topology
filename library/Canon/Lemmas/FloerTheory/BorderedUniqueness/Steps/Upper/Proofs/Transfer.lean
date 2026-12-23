/-
Lemmas only: the diagrams of a node read as families on the glued surface of the first piece.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerApplications.Based.Isotopy.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.RangeInvariant
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.HatSquare
import Canon.Lemmas.FloerApplications.Based.CONT.Proofs.HatRegularComplex.Compactification

/-!
# Families with the circles of a node

A family of the glued surface with the circles of the upper family of a node is, with the lower
circles, the glued diagram of the node: it has the same data, regular paths and hat matrix, and
the hat matrix at a regular path squares to zero.  The same holds for the two capped pieces.

## Main results

* `FloerTheory.BorderedUniqueness.exists_gluedData`, `isRegularBothWays_gluedDiagram`,
  `hatMatrix_gluedDiagram`: the glued diagram.
* `FloerTheory.BorderedUniqueness.exists_cappedData`, `hatMatrix_cappedDiagram`: the pieces.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
  {a : Fin H.genus → Circle → GluedSurface L H}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

section Glued

variable (h : IsRightNode L H Q a) {b : Fin (gluedBased L H).d → Circle → GluedSurface L H}
  (hd : IsDiagramFamily (gluedBased L H) b)
  (hx : CurveFamily.Crosses (gluedBased L H).lower b)
  (hb : ∀ k, range (b k) = range (upperWith L H a k))

include hb

/-- The circles of the glued diagram of the node. -/
theorem range_upper_gluedDiagram (k : Fin (gluedBased L H).d) :
    (range ∘ (gluedBased L h.diagram).upper) k = (range ∘ b) k := by
  show range ((gluedBased L (rightDiagram h.system h.crosses)).upper k) = range (b k)
  rw [upper_gluedBased h.system h.crosses, hb]
  rfl

/-- **Data.**  Data with the family are data of the glued diagram of the node, and conversely. -/
theorem exists_gluedData (E : AnalyticData (gluedBased L h.diagram)) :
    ∃ E' : AnalyticData (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx),
      E'.marked = E.marked ∧ E'.nearDiagonal = E.nearDiagonal ∧ E'.metric = E.metric := by
  have hb' : ∀ k, (range ∘ b) k = (range ∘ (gluedBased L h.diagram).upper) (Equiv.refl _ k) :=
    fun k => (range_upper_gluedDiagram h hb k).symm
  have hT := torus_eq_of_perm (S := GluedSurface L H) hb'
  exact ⟨{ marked := E.marked
           nearDiagonal := E.nearDiagonal
           metric := E.metric
           isData := nearlySymmetricData_of_perm (S := GluedSurface L H) hb' E.isData
           meetsEveryRegion :=
             meetsEveryRegion_of_perm (S := GluedSurface L H) hb' E.meetsEveryRegion
           disjoint_closure :=
             E.disjoint_closure.mono_right (union_subset_union_right _ hT.subset)
           w_mem := E.w_mem }, rfl, rfl, rfl⟩

/-- The upper tori agree. -/
theorem upperTorus_gluedDiagram :
    TR.upperTorus (gluedBased L h.diagram) =
      TR.upperTorus (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx) :=
  torus_eq_of_perm (S := GluedSurface L H) (π := Equiv.refl _)
    fun k => range_upper_gluedDiagram h hb k

/-- **Regular paths.** -/
theorem isRegularBothWays_gluedDiagram
    {J : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hJ : IsRegularBothWays (gluedBased L h.diagram) J) :
    IsRegularBothWays (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx) J := by
  have hT := upperTorus_gluedDiagram h hd hx hb
  unfold IsRegularBothWays at hJ ⊢
  simp only [hT] at hJ
  exact hJ

/-- **The hat matrix.** -/
theorem hatMatrix_gluedDiagram
    (J : ℝ → ∀ x : SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d,
      TangentSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) x)
    (x y : (gluedBased L h.diagram).Generator)
    (x' y' : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator)
    (ex : x'.1 = x.1) (ey : y'.1 = y.1) :
    hatMatrix (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx) J x' y' =
      hatMatrix (gluedBased L h.diagram) J x y :=
  hatFloerDifferential_of_perm (S := (gluedBased L H).Surface) (π := Equiv.refl _) (ρ := Equiv.refl _)
    (fun _ => rfl) (fun k => (range_upper_gluedDiagram h hb k).symm) _ J x y x' y' ex ey

end Glued

section Capped

variable (h : IsRightNode L H Q a) (i : Fin 2)

/-- The circles of a capped piece of the node. -/
theorem range_upper_cappedDiagram (k : Fin H.genus) :
    (range ∘ (cappedBased L h.diagram i).upper) k = (range ∘ a) k := by
  show range ((cappedBased L (rightDiagram h.system h.crosses) i).upper k) = range (a k)
  rw [upper_cappedBased_rightDiagram h.system h.crosses]
  rfl

/-- **Data of the pieces.** -/
theorem exists_cappedData (D : AnalyticData (cappedBased L h.diagram i)) :
    ∃ D' : AnalyticData (withCircles (isDiagramFamily_lower (cappedBased L H i))
        (capped_of_node h i).1 (capped_of_node h i).2.1),
      D'.marked = D.marked ∧ D'.nearDiagonal = D.nearDiagonal ∧ D'.metric = D.metric := by
  have hb' : ∀ k, (range ∘ a) k = (range ∘ (cappedBased L h.diagram i).upper) (Equiv.refl _ k) :=
    fun k => (range_upper_cappedDiagram h i k).symm
  have hT := torus_eq_of_perm (S := GluedSurface L H) hb'
  exact ⟨{ marked := D.marked
           nearDiagonal := D.nearDiagonal
           metric := D.metric
           isData := nearlySymmetricData_of_perm (S := GluedSurface L H) hb' D.isData
           meetsEveryRegion :=
             meetsEveryRegion_of_perm (S := GluedSurface L H) hb' D.meetsEveryRegion
           disjoint_closure :=
             D.disjoint_closure.mono_right (union_subset_union_right _ hT.subset)
           w_mem := D.w_mem }, rfl, rfl, rfl⟩

/-- Data with the family are data of the piece of the node. -/
theorem exists_cappedData_symm (D : AnalyticData (withCircles
      (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h i).1
      (capped_of_node h i).2.1)) :
    ∃ D' : AnalyticData (cappedBased L h.diagram i),
      D'.marked = D.marked ∧ D'.nearDiagonal = D.nearDiagonal ∧ D'.metric = D.metric := by
  have hb' : ∀ k, (range ∘ (cappedBased L h.diagram i).upper) k = (range ∘ a) (Equiv.refl _ k) :=
    fun k => range_upper_cappedDiagram h i k
  have hT := torus_eq_of_perm (S := GluedSurface L H) hb'
  exact ⟨{ marked := D.marked
           nearDiagonal := D.nearDiagonal
           metric := D.metric
           isData := nearlySymmetricData_of_perm (S := GluedSurface L H) hb' D.isData
           meetsEveryRegion :=
             meetsEveryRegion_of_perm (S := GluedSurface L H) hb' D.meetsEveryRegion
           disjoint_closure :=
             D.disjoint_closure.mono_right (union_subset_union_right _ hT.subset)
           w_mem := D.w_mem }, rfl, rfl, rfl⟩

/-- **The hat matrix of the pieces.** -/
theorem hatMatrix_cappedDiagram
    (J : ℝ → ∀ x : SymmetricProductSpace (gluedBased L H).Surface H.genus,
      TangentSpace 𝓘(ℝ, Fin H.genus → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin H.genus → ℂ) x)
    (x y : (cappedBased L h.diagram i).Generator)
    (x' y' : (withCircles (isDiagramFamily_lower (cappedBased L H i))
      (capped_of_node h i).1 (capped_of_node h i).2.1).Generator)
    (ex : x'.1 = x.1) (ey : y'.1 = y.1) :
    hatMatrix (withCircles (isDiagramFamily_lower (cappedBased L H i))
        (capped_of_node h i).1 (capped_of_node h i).2.1) J x' y' =
      hatMatrix (cappedBased L h.diagram i) J x y :=
  hatFloerDifferential_of_perm (S := (gluedBased L H).Surface) (π := Equiv.refl _) (ρ := Equiv.refl _)
    (fun _ => rfl) (fun k => (range_upper_cappedDiagram h i k).symm) _ J x y x' y' ex ey

/-- The pieces of a node are admissible. -/
theorem isAdmissible_cappedDiagram :
    (cappedBased L h.diagram i).IsAdmissible := by
  refine FarFloer.Based.isAdmissible_of_isCircleWitness (D := cappedBased L h.diagram i)
    (Q := Q) ?_
  rw [upper_cappedBased_rightDiagram h.system h.crosses]
  exact (capped_of_node h i).2.2

end Capped

end FloerTheory.BorderedUniqueness
