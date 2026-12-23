import Canon.Lemmas.LieSuper.ClosedEnveloping
import Canon.Lemmas.LieSuper.ChordTensor
import Canon.Lemmas.Jacobi.ChordSpan

/-!
# The universal weight system on a closed diagram without trivalent vertices

A word in which every letter occurs twice is a closed diagram without trivalent vertices, the
chord diagram with that Gauss code. On it the universal weight system of a metrized Lie
superalgebra on closed diagrams takes the value of the universal weight system on chord diagrams:
the signed sum, over the labellings of the chords by a homogeneous basis, of the products of the
basis vectors at the first and of the dual vectors at the last end points of the chords.

## Main statements

* `Jacobi.legIndex_chordTangle`: the legs of the closed diagram of a word are numbered by their
  places in the word.
* `LieSuperalgebraB.closedUniversalWeightSystem_chordTangle`: the value on the closed diagram of
  a word is the weight of the word.
-/

namespace Jacobi

/-- The legs of the closed diagram of a word are numbered by their places in the word. -/
theorem legIndex_chordTangle (w : List ℕ) (hw : ∀ a ∈ w, w.count a = 2) (i : Fin w.length) :
    (((chordTangle w hw).legIndex i : Fin _) : ℕ) = i := by
  have h : (List.finRange w.length).get ((chordTangle w hw).legIndex i) = i :=
    Equiv.symm_apply_apply (chordTangle w hw).legIndex i
  have h2 : (((List.finRange w.length).get ((chordTangle w hw).legIndex i) : Fin w.length) : ℕ) =
      ((chordTangle w hw).legIndex i : Fin _) :=
    congrArg Fin.val (List.getElem_finRange ((chordTangle w hw).legIndex i).2)
  exact h2.symm.trans (congrArg Fin.val h)

end Jacobi

namespace LieSuperalgebraB

open LieSuper Jacobi

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- **The universal weight system on closed diagrams restricts to the one on chord diagrams.**
On the closed diagram of a word in which every letter occurs twice, which has no trivalent
vertices, the universal weight system of a metrized Lie superalgebra takes the weight of the
word: the signed state sum over a homogeneous basis and its dual basis. -/
theorem closedUniversalWeightSystem_chordTangle (h : g.IsMetrized B) (w : List ℕ)
    (hw : ∀ a ∈ w, w.count a = 2) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ (chordTangle w hw)) =
      universalWeightSystem.codeWeight g B h.nondegenerate w := by
  have e : (chordTangle w hw).V ≃ Fin 0 := Equiv.refl (Fin 0)
  rw [closedUniversalWeightSystem_eq_envelopingValue h g.finiteHomogeneousBasis (chordTangle w hw)
    e]
  refine sum_tensorCoeff_smul_prod_eq_codeWeight_of_length h g.finiteHomogeneousBasis w hw
    (List.length_finRange).symm _ fun i j hij => ?_
  obtain ⟨l, rfl⟩ := (chordTangle w hw).legIndex.surjective i
  have hl : (chordTangle w hw).graph.pair (Sum.inr l) = Sum.inr (chordPartner w l) := rfl
  have hij' := (Diagram.map_pair_apply ((e.prodCongr (Equiv.refl (Fin 3))).sumCongr
    (chordTangle w hw).legIndex) (chordTangle w hw).graph (Sum.inr l)).symm.trans hij
  rw [hl] at hij'
  have hj : (chordTangle w hw).legIndex (chordPartner w l) = j := Sum.inr_injective hij'
  subst hj
  have key : ∀ (a b : ℕ) (ha : a < w.length) (hb : b < w.length), a = b → w[a] = w[b] := by
    intro a b ha hb hab
    subst hab
    rfl
  exact (key _ _ _ (chordPartner w l).2 (legIndex_chordTangle w hw _)).trans
    (((chordPartner_spec hw l _).mp rfl).2.trans
      (key _ _ l.2 _ (legIndex_chordTangle w hw l).symm))

/-- On the closed diagram of a chord diagram the universal weight system takes the weight of the
word of any Gauss code of the chord diagram. -/
theorem closedUniversalWeightSystem_ofChordDiagram_mk (h : g.IsMetrized B) {w : Fin 1 → List ℕ}
    (hw : ChordDiagram.IsCode w) :
    g.closedUniversalWeightSystem B
        (TangleSpace.of _ _ (ofChordDiagram (ChordDiagram.OnCircles.mk w hw))) =
      universalWeightSystem.codeWeight g B h.nondegenerate (w 0) :=
  (congrArg (g.closedUniversalWeightSystem B) (ofChordDiagram_eq_of_chordTangle K hw)).trans
    (closedUniversalWeightSystem_chordTangle h (w 0) (count_eq_two_of_isCode hw))

/-- **The universal weight system on closed diagrams takes its values in the supercentre** of the
universal enveloping superalgebra. -/
theorem closedUniversalWeightSystem_mem_superCenter (g : LieSuperalgebraB K L)
    (B : LinearMap.BilinForm K L) (D : TangleDiagram Unit) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) ∈
        superCenter (UniversalEnveloping.part g) := by
  by_cases h : g.IsMetrized B
  · have hle : (⊤ : Submodule K (ClosedSpace K)) ≤
        (superCenter (UniversalEnveloping.part g)).comap (g.closedUniversalWeightSystem B) := by
      rw [← span_range_ofChordDiagram K, Submodule.span_le]
      rintro _ ⟨C, rfl⟩
      obtain ⟨w, hw, rfl, -⟩ := exists_mk_leastCode C
      change g.closedUniversalWeightSystem B _ ∈ superCenter (UniversalEnveloping.part g)
      rw [closedUniversalWeightSystem_ofChordDiagram_mk h hw]
      exact universalWeightSystem.codeWeight_mem_superCenter g h _ (count_eq_two_of_isCode hw)
    exact hle (Submodule.mem_top (x := TangleSpace.of K _ D))
  · rw [closedUniversalWeightSystem_of_not_isMetrized h]
    exact Submodule.zero_mem _

end LieSuperalgebraB
