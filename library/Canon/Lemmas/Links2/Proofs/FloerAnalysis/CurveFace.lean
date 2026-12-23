import Canon.Lemmas.FloerAnalysis.NICE.CellsFace
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.FaceStep
import Canon.Published2.FatGraph.Face

/-!
# The faces of two families of curves

Two crossing families of curves on a surface form a graph with four edges at each crossing.
The proofs call the orbit of a corner under the walk around its region the face of the corner.  With
the edges that leave the crossings as links, these are the official faces of a fat graph.

## Main definitions

* `Published2.Links.CurvePair.fatGraph`: the fat graph of two families of curves.

## Main results

* `Published2.Links.CurvePair.mem_face_iff`: the faces agree.
-/

open FloerAnalysis FloerAnalysis.Cells Equiv.Perm

noncomputable section

namespace Published2.Links.CurvePair

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (P : CurvePair S d)

/-- The darts at one crossing are turned to each other. -/
theorem sameCycle_rot {e e' : P.Dart} (h : e.1 = e'.1) : P.dartMap.rot.SameCycle e e' := by
  have key : ∀ n : ℕ, (P.dartMap.rot ^ n) e = (e.1, e.2 + n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply, ih, P.dartMap_rot, Nat.cast_succ, add_assoc]
  refine ⟨(e'.2 - e.2).val, ?_⟩
  rw [zpow_natCast, key, ZMod.natCast_zmod_val, add_sub_cancel, h]

/-- The fat graph of two crossing families of curves: its vertices are the crossings, and a dart is
the link that leaves its crossing along its edge. -/
def fatGraph : FatGraph P.Crossing P.Dart where
  reverse := P.dartMap.flip
  reverse_reverse := P.dartMap.flip_flip
  reverse_ne := P.dartMap.flip_ne
  target e := (P.dartMap.flip⁻¹ e).1
  next := P.dartMap.flip * P.dartMap.rot⁻¹ * P.dartMap.flip⁻¹
  target_next e := (congrArg Prod.fst (P.dartMap.flip.symm_apply_apply
    (P.dartMap.rot⁻¹ (P.dartMap.flip⁻¹ e)))).trans rfl
  sameCycle _ _ h := sameCycle_conj.2 (sameCycle_rot P h).inv
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ h := h.elim

/-- The walk around the faces is that of the proofs. -/
theorem facePerm_fatGraph : (fatGraph P).facePerm = P.dartMap.next := by
  rw [DartMap.next_eq_symm_mul]
  refine Equiv.ext fun e => (P.dartMap.flip_flip _).trans (congrArg P.dartMap.rot.symm ?_)
  exact (P.dartMap.flip.symm_apply_eq).2 (P.dartMap.flip_flip e).symm

/-- **The faces agree**: a corner lies in the face of another one exactly when the official faces to
the left of their edges are the same. -/
theorem mem_face_iff (e e' : P.Dart) : e' ∈ P.face e ↔
    Published2.FatGraph.faceOf (fatGraph P) e = Published2.FatGraph.faceOf (fatGraph P) e' := by
  refine Iff.trans ?_ (Sum.inl_injective.eq_iff.trans Quotient.eq).symm
  change P.dartMap.next.SameCycle e e' ↔ (fatGraph P).facePerm.SameCycle e e'
  rw [facePerm_fatGraph]

end Published2.Links.CurvePair
