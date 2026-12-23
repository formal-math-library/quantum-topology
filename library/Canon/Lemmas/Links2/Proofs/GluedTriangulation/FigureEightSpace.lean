/-
The exterior of the figure-eight knot glued in the proofs and the official gluing.
-/
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.FigureEight
import Canon.Lemmas.ThreeDIndex.BipyramidHomeo
import Canon.Topology.Triangulation.Ideal

/-!
# The space of the two tetrahedra of the figure-eight knot

`TuraevViro.GluedTetrahedra.IndexExamples.Bipyramid.TwoSpace` is glued from two tetrahedra with all
corners cut off.  It is homeomorphic to the space that the official `FigureEightKnot.gluing` gives
when all corners are cut off.

## Main definitions

* `Published2.Links.FigureEight.truncatedGluing`: the official gluing, with all corners cut off.
* `Published2.Links.FigureEight.twoSpaceHomeomorph`: the homeomorphism.
-/

noncomputable section

open TuraevViro.IdealExamples TuraevViro.GluedTetrahedra.IndexExamples.Bipyramid

namespace Published2.Links.FigureEight

/-- The official gluing of the two tetrahedra of the figure-eight knot, with all corners cut off. -/
def truncatedGluing : TruncatedTetrahedralGluing where
  ι := Fin 2
  finite := inferInstance
  toTetrahedralGluing := FigureEightKnot.gluing
  truncated _ _ := True
  truncated_glue _ _ _ := Iff.rfl

/-- A tetrahedron with all corners cut off, with its vertices renumbered. -/
def relabelPiece (π : Equiv.Perm (Fin 4)) : Piece ≃ₜ truncatedTetrahedron fun _ => True where
  toFun x := ⟨fun c => x.1 (π c), ⟨fun c => x.2.1.1 (π c), (Equiv.sum_comp π x.1).trans x.2.1.2⟩,
    fun c h => x.2.2 (π c) h⟩
  invFun x := ⟨fun c => x.1 (π.symm c), ⟨fun c => x.2.1.1 (π.symm c),
    (Equiv.sum_comp π.symm x.1).trans x.2.1.2⟩, fun c h => x.2.2 (π.symm c) h⟩
  left_inv x := Subtype.ext (funext fun c => congrArg x.1 (π.apply_symm_apply c))
  right_inv x := Subtype.ext (funext fun c => congrArg x.1 (π.symm_apply_apply c))
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun c =>
    (continuous_apply (A := fun _ => ℝ) (π c)).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun c =>
    (continuous_apply (A := fun _ => ℝ) (π.symm c)).comp continuous_subtype_val) _

/-- The numbering of the vertices of the two tetrahedra in the proofs, by the official one. -/
@[reducible] def label : Bool → Equiv.Perm (Fin 4)
  | false => firstLabel
  | true => secondLabel

/-- A point of the two tetrahedra of the proofs as a point of the official ones. -/
def forth (p : Σ _ : Bool, Piece) : truncatedGluing.Pieces :=
  ⟨(finTwoEquiv.symm p.1 : Fin 2), relabelPiece (label p.1) p.2⟩

/-- A point of the two official tetrahedra as a point of those of the proofs. -/
def back (q : truncatedGluing.Pieces) : Σ _ : Bool, Piece :=
  ⟨finTwoEquiv q.1, (relabelPiece (label (finTwoEquiv q.1))).symm q.2⟩

/-- Going to the official tetrahedra and back gives the same point. -/
theorem back_forth (p : Σ _ : Bool, Piece) : back (forth p) = p := by
  obtain ⟨t | t, x⟩ := p
  · exact congrArg (Sigma.mk (β := fun _ : Bool => Piece) false)
      ((relabelPiece (label false)).symm_apply_apply x)
  · exact congrArg (Sigma.mk (β := fun _ : Bool => Piece) true)
      ((relabelPiece (label true)).symm_apply_apply x)

/-- Going from the official tetrahedra and back gives the same point. -/
theorem forth_back (q : truncatedGluing.Pieces) : forth (back q) = q := by
  obtain ⟨t, x⟩ := q
  obtain ⟨t, rfl⟩ := finTwoEquiv.symm.surjective t
  cases t
  · exact congrArg (Sigma.mk (β := fun a => truncatedTetrahedron (truncatedGluing.truncated a))
      (0 : Fin 2)) ((relabelPiece (label false)).apply_symm_apply x)
  · exact congrArg (Sigma.mk (β := fun a => truncatedTetrahedron (truncatedGluing.truncated a))
      (1 : Fin 2)) ((relabelPiece (label true)).apply_symm_apply x)

/-- The gluing maps of the proofs, in the official numbering of the vertices. -/
theorem symm_figureEightPerm (f k : Fin 4) : (figureEightPerm (firstLabel f)).symm
    (secondLabel (FigureEightKnot.gluingPerm f k)) = firstLabel k := by
  rw [Equiv.symm_apply_eq, figureEightPerm_relabel]
  simp

/-- Points that the proofs glue are glued in the official gluing. -/
theorem rel_forth {p q : Σ _ : Bool, Piece}
    (h : TuraevViro.GlueStep figureEightSide figureEightPerm (fun _ _ => True) p q) :
    truncatedGluing.rel (forth p) (forth q) := by
  obtain ⟨f, hp, hf, hq, hc⟩ := h
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  obtain rfl : t = false := hp
  obtain rfl : t' = true := hq
  obtain ⟨f, rfl⟩ := firstLabel.surjective f
  exact ⟨f, hf, rfl, fun k => (congrFun hc _).trans (congrArg x.1 (symm_figureEightPerm f k))⟩

/-- Points of the two tetrahedra that the official gluing glues along the face `j` of the first are
glued in the proofs. -/
theorem glueStep_of_forall {x y : truncatedTetrahedron fun _ => True} {j : Fin 4} (hj : x.1 j = 0)
    (h : ∀ k, y.1 (FigureEightKnot.gluingPerm j k) = x.1 k) :
    TuraevViro.GlueStep figureEightSide figureEightPerm (fun _ _ => True)
      (back ⟨(0 : Fin 2), x⟩) (back ⟨(1 : Fin 2), y⟩) := by
  refine ⟨firstLabel j, rfl, (congrArg x.1 (firstLabel.symm_apply_apply j)).trans hj, rfl,
    funext fun c => ?_⟩
  obtain ⟨k, rfl⟩ := ((FigureEightKnot.gluingPerm j).trans secondLabel).surjective c
  refine (congrArg y.1 (secondLabel.symm_apply_apply _)).trans ((h k).trans (congrArg x.1 ?_))
  exact (firstLabel.symm_apply_eq.2 (symm_figureEightPerm j k)).symm

/-- Points that the official gluing glues are glued in the proofs, in one of the two orders. -/
theorem glueStep_back {p q : truncatedGluing.Pieces} (h : truncatedGluing.rel p q) :
    TuraevViro.GlueStep figureEightSide figureEightPerm (fun _ _ => True) (back p) (back q) ∨
      TuraevViro.GlueStep figureEightSide figureEightPerm (fun _ _ => True) (back q) (back p) := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  obtain ⟨j, hj, rfl, hc⟩ := h
  obtain ⟨t, rfl⟩ := finTwoEquiv.symm.surjective t
  cases t
  · exact .inl (glueStep_of_forall hj hc)
  · refine .inr (glueStep_of_forall (j := ![0, 1, 3, 2] j) ?_ fun k => ?_)
    · exact (congrArg y.1 (FigureEightKnot.gluing.vertexMap_self ((1 : Fin 2), j))).symm.trans
        ((hc j).trans hj)
    · refine (hc _).symm.trans (congrArg y.1 ?_)
      exact (FigureEightKnot.gluingPerm _).symm_apply_apply k

/-- The space that the proofs glue from two tetrahedra is that of the official gluing, with all
corners cut off. -/
def twoSpaceHomeomorph : TwoSpace ≃ₜ truncatedGluing.Glued where
  toFun := Quot.map forth fun _ _ h => rel_forth h
  invFun := Quot.lift (fun q => Quot.mk _ (back q)) fun _ _ h => (glueStep_back h).elim
    (fun h => Quot.sound h) fun h => (Quot.sound h).symm
  left_inv x := by
    induction x using Quot.ind with
    | mk p => exact congrArg (Quot.mk _) (back_forth p)
  right_inv x := by
    induction x using Quot.ind with
    | mk q => exact congrArg (Quot.mk _) (forth_back q)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun t =>
    (continuous_sigmaMk (σ := fun a => truncatedTetrahedron (truncatedGluing.truncated a))
      (i := (finTwoEquiv.symm t : Fin 2))).comp (relabelPiece (label t)).continuous))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun t =>
    (continuous_sigmaMk (σ := fun _ : Bool => Piece) (i := finTwoEquiv t)).comp
      (relabelPiece (label (finTwoEquiv t))).symm.continuous))

end Published2.Links.FigureEight

end
