/-
Cobordisms of singular instanton homology between empty manifolds.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.CobordismNorms

/-!
# Cobordisms without ends

A cobordism between empty manifolds is a closed bifold.

## Main definition

* `FarTopology.Excision.CobordismData.noEnds`: the closed bifold as a bifold without ends.
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (E : CobordismData a b left right S₄ w₄ φ₄) [IsEmpty X.Y] [IsEmpty X'.Y]

private theorem image_eq_empty {M W : Type*} [IsEmpty M] (c : ℝ × M → W) (s : Set (ℝ × M)) :
    c '' s = ∅ := by
  rw [eq_empty_of_isEmpty s, image_empty]

include E in
theorem isCompact_univ_of_isEmpty : IsCompact (univ : Set W) := by
  have h := E.isEndPair.2.1
  rwa [image_eq_empty, image_eq_empty, union_empty, compl_empty] at h

/-- A cobordism between empty manifolds is a bifold without ends. -/
def noEnds (P : BifoldBundle E.atlas) :
    BifoldEnds E.metric P (fun e : Empty => e.elim) (fun e => e.elim) (fun e => e.elim) where
  collar e := e.elim
  index e := e.elim
  isPiece e := e.elim
  isPullBack e := e.elim
  sign_mul_self e := e.elim
  disjoint e := e.elim
  isClosed e := e.elim
  isCompact _ := by simpa using E.isCompact_univ_of_isEmpty

theorem areEnds_noEnds (P : BifoldBundle E.atlas) : AreEnds (E.noEnds P) where
  lt_two e := e.elim
  forall_iff {Q} hQ := by
    have h1 {M : Type} [IsEmpty M] [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Set M} (A : BifoldAtlas 3 (𝓡 3) M K)
        (i : A.Index) {C : Set (Coord 3)} (hC : C ⊆ A.domain i) (p : Coord 4 → Prop) :
        {z : Coord 4 | p z ∧ spacePart z ∈ C} = ∅ :=
      eq_empty_of_forall_notMem fun z hz => isEmptyElim (A.chart i (spacePart z))
    refine iff_of_true ⟨fun i C hC _ => ?_, fun i C hC _ => ?_⟩ fun e => e.elim
    · rw [h1 a.atlas i hC]
      exact hQ _
    · rw [h1 b.atlas i hC]
      exact hQ _

omit [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W]
  [IsManifold (𝓡 4) ∞ W] in
/-- The time on a cobordism without ends. -/
theorem time_eq_zero : time left right = 0 := funext fun w => by
  have h1 : w ∉ left '' (Iio (-1) ×ˢ univ) := image_eq_empty left _ ▸ notMem_empty w
  have h2 : w ∉ right '' (Ioi 1 ×ˢ univ) := image_eq_empty right _ ▸ notMem_empty w
  rw [time, endTime_of_notMem h1, endTime_of_notMem h2, add_zero, Pi.zero_apply]

end FarTopology.Excision.CobordismData
