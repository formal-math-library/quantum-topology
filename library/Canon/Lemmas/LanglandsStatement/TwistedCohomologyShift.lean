import Canon.Lemmas.DerivedGeometry.SheafSuspensions
import Canon.Lemmas.FurtherTheory.TStructure.Suspension
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects

/-!
# Shifts of functors, value by value

In the infinity-category of functors to a stable infinity-category the values of a shift are the
shifts of the values.  The shifts by one and by minus one of the structure sheaf of a point differ.

## Main results

* `LanglandsStatement.TwistedValues.isShift_app`: the values of a shift.
* `LanglandsStatement.TwistedValues.not_isShift_one_of_isShift_neg_one`: the two shifts differ.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  FurtherTheory

noncomputable section

namespace LanglandsStatement.TwistedValues

variable {K C : SSet.{u}}

/-- The values of a zero functor are zero. -/
theorem isZeroVertex_evalAt (hC : IsStableCategory C) {v : ((ihom K).obj C) _⦋0⦌}
    (hv : IsZeroVertex ((ihom K).obj C) v) (a : K _⦋0⦌) :
    IsZeroVertex C ((SSet.evalAt C a).app _ v) := by
  have := hC.quasicategory
  have := (isStableCategory_ihom K hC).quasicategory
  obtain ⟨o, ho⟩ := hC.exists_zero
  have hc : ∀ b : K _⦋0⦌, (SSet.evalAt C b).app _ (diagramVertex (SSet.const o)) = o := fun b => by
    rw [evalAt_app_diagramVertex, SSet.const_app_vertex]
  obtain ⟨i⟩ := nonempty_iso_of_isZeroVertex (isZeroVertex_of_evalAt fun b => by rwa [hc]) hv
  exact isZeroVertex_of_iso (eqToIso (congrArg hoObj (hc a).symm) ≪≫
    (hoFunctor.map (SSet.evalAt C a)).toFunctor.mapIso i) ho

/-- The values of a suspension of functors are suspensions. -/
theorem isSuspension_evalAt (hC : IsStableCategory C) {x y : ((ihom K).obj C) _⦋0⦌}
    (h : InfinityCat.IsSuspension ((ihom K).obj C) x y) (a : K _⦋0⦌) :
    InfinityCat.IsSuspension C ((SSet.evalAt C a).app _ x) ((SSet.evalAt C a).app _ y) := by
  have := hC.quasicategory
  have := (isStableCategory_ihom K hC).quasicategory
  obtain ⟨G, hG, rfl, rfl⟩ := h
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := (vertex_mem_fullSubcomplex_iff_pred _ _).1 hG
  have hsq := isSuspension_of_square (homOfVertex G ≫ SSet.evalAt C a)
    (by rw [NatTrans.comp_app_apply]; exact isZeroVertex_evalAt hC h₀₁ a)
    (by rw [NatTrans.comp_app_apply]; exact isZeroVertex_evalAt hC h₁₀ a)
    ((isPushoutSquare_iff_evalAt hC _ (isZeroVertex_evalAt hC h₀₁)).1 hpo a)
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at hsq
  exact hsq

/-- **The values of a shift of functors are shifts of the values.** -/
theorem isShift_app (hC : IsStableCategory C) {n : ℤ} {f g : K ⟶ C}
    (h : IsShift ((ihom K).obj C) n (homVertexEquiv _ _ f) (homVertexEquiv _ _ g)) (a : K _⦋0⦌) :
    IsShift C n (f.app _ a) (g.app _ a) := by
  have h' := h.map (F := SSet.evalAt C a) fun _ _ h => isSuspension_evalAt hC h a
  rwa [show (SSet.evalAt C a).app _ (homVertexEquiv _ _ f) = f.app _ a from
      evalAt_app_diagramVertex f a,
    show (SSet.evalAt C a).app _ (homVertexEquiv _ _ g) = g.app _ a from
      evalAt_app_diagramVertex g a] at h'

section Point

open DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The sheaves on a point form a stable infinity-category. -/
theorem isStableCategory_point : IsStableCategory (QCoh (point k) : SSet.{u + 1}) :=
  (SheafSuspensions.qcoh_stable_colimits _).1

/-- Over a ring that is not zero the structure sheaf of a point is not its second suspension. -/
theorem not_isSuspension_of_isSuspension [Nontrivial k] {w : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (h : InfinityCat.IsSuspension (QCoh (point k) : SSet.{u + 1}) (structureSheaf (point k)) w) :
    ¬ InfinityCat.IsSuspension (QCoh (point k) : SSet.{u + 1}) w (structureSheaf (point k)) := by
  intro h'
  have h₁ := (SheafSuspensions.homologyVanishes_iff_of_isSuspension
    (SheafSuspensions.isSuspension_underlyingEvaluation (groundPoint k) h) (-2)).2
      (homologyVanishes_structureSheaf_of_neg _ _ (by norm_num))
  rw [show (-2 : ℤ) + 1 = -1 by norm_num] at h₁
  have h₂ := (SheafSuspensions.homologyVanishes_iff_of_isSuspension
    (SheafSuspensions.isSuspension_underlyingEvaluation (groundPoint k) h') (-1)).2 h₁
  change ∀ i, ((tupleOf ((evaluation (point k) (groundPoint k)).app _
    (structureSheaf (point k)).1).1).obj i).toDGModule.HomologyVanishes 0 at h₂
  rw [tupleOf_structureSheaf, show (dgPoints.algebra (point k)).app _ (groundPoint k) =
    algebraVertex (groundSemifree k) from rfl] at h₂
  obtain ⟨b, hb, hb1⟩ := (SemifreeModule.homologyVanishes_unit_iff 0).1 (h₂ (0 : Fin 1)) 1
    (SetLike.one_mem_graded _) (DGAlgCat.d_unit _)
  have hb0 : b = 0 := eq_zero_of_mem_groundDeg k (n := 1) (by norm_num) hb
  subst hb0
  exact one_ne_zero (α := k) (hb1.symm.trans (map_zero _))

/-- **The shifts by one and by minus one** of the structure sheaf of a point differ. -/
theorem not_isShift_one_of_isShift_neg_one [Nontrivial k]
    {w : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (h : IsShift (QCoh (point k) : SSet.{u + 1}) (-1) (structureSheaf (point k)) w) :
    ¬ IsShift (QCoh (point k) : SSet.{u + 1}) 1 (structureSheaf (point k)) w := by
  have := (isStableCategory_point (k := k)).quasicategory
  exact fun h' => not_isSuspension_of_isSuspension (isShift_one_iff.1 h') (isShift_one_iff.1 h)

end Point

end LanglandsStatement.TwistedValues

end
