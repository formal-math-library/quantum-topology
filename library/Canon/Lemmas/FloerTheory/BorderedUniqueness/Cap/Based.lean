/-
The right piece of a glued diagram, capped by the left piece, as a based diagram.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.SplitPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.UnitCycle
import Canon.Lemmas.FloerAnalysis.HS.PairData

/-!
# Capped pieces

For an arc `i` the capped piece lies on the glued surface: its lower circles are the α-circles of
the right piece with the glued arc of `i`, its upper circles the β-circles of the right piece, and
its basepoint the one in the neck.  The left piece serves as the cap.  It is connected off the
glued arc, so one basepoint is enough, whereas a cap without handles would be cut by the arc.  The
two capped pieces share their surface.

## Main definitions

* `FloerTheory.BorderedUniqueness.Cap.cappedBased`: the capped piece of an arc.
* `FloerTheory.BorderedUniqueness.Cap.pieceLower`, `FloerTheory.BorderedUniqueness.Cap.pieceUpper`:
  the numberings of the glued circles by the left piece and a capped piece.
* `FloerTheory.BorderedUniqueness.Cap.inclusion`: the open part of the glued surface with the right
  core.
* `FloerTheory.BorderedUniqueness.Cap.rightCore`, `FloerTheory.BorderedUniqueness.Cap.leftCore`,
  `FloerTheory.BorderedUniqueness.Cap.neckMarks`: the cores and the points of the neck.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.isPreconnected_of_subset_lower`: fewer lower circles leave the
  complement connected.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric HeegaardFloer FloerAnalysis Manifold3 BorderedFloer BorderedFloer.Gluing
open FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W) (i : Fin 2)

/-- The glued lower circle with a given number on the capped piece. -/
def cappedIndex : Fin H.genus → (Fin L.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin 2 :=
  fun k => Sum.elim (fun _ : Fin 1 => Sum.inr i) (fun a => Sum.inl (Sum.inr a))
    (finSumFinEquiv.symm k)

/-- Different numbers give different circles. -/
theorem cappedIndex_injective : Function.Injective (cappedIndex L H i) := by
  intro a b h
  apply finSumFinEquiv.symm.injective
  revert h
  simp only [cappedIndex]
  rcases finSumFinEquiv.symm a with x | x <;> rcases finSumFinEquiv.symm b with y | y <;>
    simp
  exact Subsingleton.elim x y

/-- The glued lower circles are thin. -/
theorem dense_compl_lower : Dense (circleSet (lowerCircle L H))ᶜ := by
  rw [← circleSet_comp _ (lowerIndex L H)]
  exact dense_compl_iUnion_range (S := (gluedBased L H).Surface)
    (gluedBased L H).isCurveFamily_lower

/-- The glued upper circles are thin. -/
theorem dense_compl_upper : Dense (circleSet (upperCircle L H))ᶜ := by
  rw [← circleSet_comp _ (upperIndex L H)]
  exact dense_compl_iUnion_range (S := (gluedBased L H).Surface)
    (gluedBased L H).isCurveFamily_upper

/-- Where some of the glued lower circles are omitted the complement stays connected. -/
theorem isPreconnected_of_subset_lower {A : Set (GluedSurface L H)}
    (hsub : A ⊆ circleSet (lowerCircle L H)) : IsPreconnected Aᶜ := by
  exact (isPreconnected_compl_lowerCircle L H).1.subset_closure (compl_subset_compl.2 hsub)
    (by rw [(dense_compl_lower L H).closure_eq]; exact subset_univ _)

/-- Likewise for the upper circles. -/
theorem isPreconnected_of_subset_upper {A : Set (GluedSurface L H)}
    (hsub : A ⊆ circleSet (upperCircle L H)) : IsPreconnected Aᶜ := by
  exact (isPreconnected_compl_upperCircle L H).1.subset_closure (compl_subset_compl.2 hsub)
    (by rw [(dense_compl_upper L H).closure_eq]; exact subset_univ _)

/-- **The capped piece** of the arc `i`: on the glued surface, the α-circles of the right piece
with the glued arc of `i`, and the β-circles of the right piece. -/
@[reducible] def cappedBased : BasedDiagram where
  genus := L.genus + H.genus
  k := 1
  d := H.genus
  d_pos := by simp only [AnalyticBorderedDiagram.genus]; omega
  Surface := GluedSurface L H
  nonemptySurface := ⟨gluedBasepoint L H⟩
  isOfType := isOfType_gluedSurface L H
  lower := lowerCircle L H ∘ cappedIndex L H i
  upper j := upperCircle L H (Sum.inr j)
  w _ := gluedBasepoint L H
  lower_isSmoothEmbedding k := (lowerCircle_spec L H).1 _
  upper_isSmoothEmbedding j := (upperCircle_spec L H).1 _
  lower_disjoint _ _ h := (lowerCircle_spec L H).2 ((cappedIndex_injective L H i).ne h)
  upper_disjoint _ _ h := (upperCircle_spec L H).2 (Sum.inr_injective.ne h)
  transverse _ _ := crosses L H _ _
  w_injective _ _ _ := Subsingleton.elim _ _
  w_notMem _ := by
    rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    · exact (isPreconnected_compl_lowerCircle L H).2 (mem_iUnion.2 ⟨_, hk⟩)
    · exact (isPreconnected_compl_upperCircle L H).2 (mem_iUnion.2 ⟨_, hk⟩)
  lower_component p hp := by
    refine existsUnique_basepoint (isPreconnected_of_subset_lower L H ?_) ?_ p hp
    · exact iUnion_subset fun k => subset_iUnion (fun a => range (lowerCircle L H a)) _
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact (isPreconnected_compl_lowerCircle L H).2 (mem_iUnion.2 ⟨_, hk⟩)
  upper_component p hp := by
    refine existsUnique_basepoint (isPreconnected_of_subset_upper L H ?_) ?_ p hp
    · exact iUnion_subset fun k => subset_iUnion (fun a => range (upperCircle L H a)) _
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact (isPreconnected_compl_upperCircle L H).2 (mem_iUnion.2 ⟨_, hk⟩)

/-- The glued lower circles of the left piece less the arc `i`, and those of the capped piece. -/
def lowerPlace : Fin L.genus ⊕ Fin H.genus →
    (Fin L.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin 2 :=
  Sum.elim (fun k => Sum.elim (fun _ : Fin 1 => Sum.inr (Fin.rev i))
    (fun a => Sum.inl (Sum.inl a)) (finSumFinEquiv.symm k)) (cappedIndex L H i)

/-- Every glued lower circle has one place. -/
theorem lowerPlace_bijective : Function.Bijective (lowerPlace L H i) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, by
    simp only [Fintype.card_sum, Fintype.card_fin, AnalyticBorderedDiagram.genus]; omega⟩
  rintro ((a | a) | j)
  · exact ⟨.inl (finSumFinEquiv (.inr a)), by simp [lowerPlace]⟩
  · exact ⟨.inr (finSumFinEquiv (.inr a)), by simp [lowerPlace, cappedIndex]⟩
  · rcases eq_or_ne j i with rfl | h
    · exact ⟨.inr (finSumFinEquiv (.inl 0)), by simp [lowerPlace, cappedIndex]⟩
    · refine ⟨.inl (finSumFinEquiv (.inl 0)), ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all [lowerPlace, Fin.rev]

/-- The numbering of the glued lower circles by the left piece and the capped piece. -/
def pieceLower : Fin L.genus ⊕ Fin H.genus ≃ Fin (L.genus + H.genus) :=
  (Equiv.ofBijective _ (lowerPlace_bijective L H i)).trans (lowerIndex L H).symm

/-- The numbering of the glued upper circles by the two pieces. -/
def pieceUpper : Fin L.genus ⊕ Fin H.genus ≃ Fin (L.genus + H.genus) :=
  (upperIndex L H).symm

/-- The lower circles of the capped piece are their places in the glued diagram. -/
theorem lower_pieceLower (k : Fin H.genus) :
    (gluedBased L H).lower (pieceLower L H i (Sum.inr k)) = (cappedBased L H i).lower k :=
  congrArg (lowerCircle L H) (Equiv.apply_symm_apply (lowerIndex L H) _)

/-- The upper circles of the two pieces are their places in the glued diagram. -/
theorem upper_pieceUpper (a : Fin L.genus ⊕ Fin H.genus) :
    (gluedBased L H).upper (pieceUpper L H a) = upperCircle L H a :=
  congrArg (upperCircle L H) (Equiv.apply_symm_apply (upperIndex L H) _)

/-- The open part of the glued surface in which a capped piece is compared: the right piece
outside the disc of radius `1/4`. -/
def rightPart : Set (GluedSurface L H) :=
  right L H '' (H.endChart.symm '' closedBall 0 (1 / 4))ᶜ

/-- A closed disc in the chart at the puncture is compact. -/
theorem isCompact_disc {m : ℕ} {Z : PointedMatchedCircle m} (G : AnalyticBorderedDiagram Z)
    {ρ : ℝ} (hρ : ρ < 1) : IsCompact (G.endChart.symm '' closedBall 0 ρ) :=
  (isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn (G.endChart.continuousOn_symm.mono
    (G.endChart_spec.2.2.1 ▸ closedBall_subset_ball hρ))

/-- The part is open. -/
theorem isOpen_rightPart : IsOpen (rightPart L H) :=
  (right L H).isOpen_image_of_subset_source
    (isCompact_disc H (by norm_num)).isClosed.isOpen_compl fun y hy => by
      rw [right_source]
      exact fun h => hy (image_mono (closedBall_subset_closedBall (by norm_num)) h)

/-- The inclusion of the part in the glued surface. -/
def inclusion : OpenPartialHomeomorph (GluedSurface L H) (GluedSurface L H) :=
  OpenPartialHomeomorph.ofSet (rightPart L H) (isOpen_rightPart L H)

/-- The core of a capped piece: the right piece outside the disc of radius `1/3`. -/
def rightCore : Set (GluedSurface L H) :=
  right L H '' (H.endChart.symm '' ball 0 (1 / 3))ᶜ

/-- The left core: the left piece outside the disc of radius `1/3`. -/
def leftCore : Set (GluedSurface L H) :=
  left L H '' (L.endChart.symm '' ball 0 (1 / 3))ᶜ

/-- The points in the neck: the basepoint and one point between any two following curves. -/
def neckMarks : Set (GluedSurface L H) :=
  insert (gluedBasepoint L H) (range fun q : Fin 3 => neckAt L H (1 / 4)
    ((neckAngle L H q.castSucc (1 / 4) + neckAngle L H q.succ (1 / 4)) / 2))

end FloerTheory.BorderedUniqueness.Cap

end
