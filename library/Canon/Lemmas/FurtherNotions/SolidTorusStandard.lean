/-
A type D structure with one generator that represents the standard solid torus.
-/
import Canon.Lemmas.BorderedFloer.ModuleCategory.CancelPair
import Canon.Lemmas.FloerTheory.BorderedTwist.ChordProducts
import Canon.Lemmas.FurtherNotions.SolidTorusFinger.Counts
import Canon.Lemmas.FurtherNotions.SolidTorusFinger.Represents
import Canon.Lemmas.FurtherNotions.SolidTorusTypeD

/-!
# The type D structure of the standard solid torus

The diagram with a finger has three generators and the same three counts for every structure split
near the puncture.  In its type D structure the first and the third generator cancel, and the second
remains with the chord across the arc of the meridian as its coefficient in itself.

## Main results

* `BorderedFloer.FingerTorus.isTypeDStructure`: the type D structure of the diagram.
* `BorderedFloer.SolidModel.exists_isTypeDRepresentative_standard`: the structure that is left.
-/

open Set HeegaardFloer BorderedFloer.MatchedAlgebra
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedExamples (typeDCoefficient_eq_sum idempotent_mul_reversedChord_eq_zero
  reversedChordProduct_cons)
open scoped Manifold Topology

noncomputable section

namespace BorderedFloer

namespace FingerTorus

section Coefficients

variable {J : fingerTorus.StructureFamily} {V : Set fingerTorus.Surface}
  (hV : V ∈ 𝓝 fingerTorus.puncture)
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) fingerTorus.Surface) ∈ fingerTorus.structuresSplitOver V)
include hV hJ

/-- The coefficient of a cell. -/
theorem typeDCoefficient_cell (k : Fin 3) :
    fingerTorus.typeDCoefficient J (generator (bottom k)) (generator (top k)) =
      idempotent torusCircle.reverse (fingerTorus.occupied (generator (bottom k)))ᶜ *
        AnalyticBorderedDiagram.reversedChordProduct torusCircle (chords k) *
        idempotent torusCircle.reverse (fingerTorus.occupied (generator (top k)))ᶜ := by
  rw [typeDCoefficient_eq_sum ⟨V, hV, hJ⟩, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_eq_single (chords k), curveCount_cell hV hJ, one_smul]
  · intro l _ hl
    by_contra hne
    rw [mul_smul_comm, smul_mul_assoc] at hne
    rcases eq_of_curveCount_ne_zero hV hJ (left_ne_zero_of_smul hne) with
      ⟨m, h, h', rfl⟩ | ⟨h, -, rfl⟩
    · have : ∀ k m : Fin 3, bottom k = bottom m → top k = top m → m = k := by decide
      exact hl (congrArg chords (this k m h h'))
    · refine left_ne_zero_of_mul (right_ne_zero_of_smul hne) ?_
      rw [reversedChordProduct_cons, ← mul_assoc, idempotent_mul_reversedChord_eq_zero, zero_mul]
      rw [h, occupied_generator]
      decide
  · have : ∀ k, (chords k).length ≤ 4 * 1 * (4 * 1) := by decide
    refine fun h => absurd ((Set.Finite.mem_toFinset _).2 ?_) h
    exact this k

/-- The other coefficients vanish. -/
theorem typeDCoefficient_eq_zero {c d : Fin 3} (h : ∀ k, ¬ (c = bottom k ∧ d = top k)) :
    fingerTorus.typeDCoefficient J (generator c) (generator d) = 0 := by
  rw [AnalyticBorderedDiagram.typeDCoefficient, finsum_eq_zero_of_forall_eq_zero fun l => ?_,
    mul_zero, zero_mul]
  by_contra hne
  rcases eq_of_curveCount_ne_zero hV hJ (left_ne_zero_of_smul hne) with ⟨k, h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩
  exacts [h k ⟨h₁, h₂⟩, h 2 ⟨h₁, h₂⟩]

end Coefficients

/-- The short chords lead from one idempotent to the other. -/
theorem idempotent_mul_short :
    idempotent torusCircle.reverse ({1} : Finset (Fin 2)) *
        chordElement torusCircle.reverse {((2 : Fin 4), (3 : Fin 4))} *
        idempotent torusCircle.reverse ({0} : Finset (Fin 2)) =
      idempotent torusCircle.reverse ({1} : Finset (Fin 2)) *
        chordElement torusCircle.reverse {((2 : Fin 4), (3 : Fin 4))} ∧
    idempotent torusCircle.reverse ({0} : Finset (Fin 2)) *
        chordElement torusCircle.reverse {((1 : Fin 4), (2 : Fin 4))} *
        idempotent torusCircle.reverse ({1} : Finset (Fin 2)) =
      idempotent torusCircle.reverse ({0} : Finset (Fin 2)) *
        chordElement torusCircle.reverse {((1 : Fin 4), (2 : Fin 4))} := by
  constructor <;> rw [idempotent_mul_chordElement_mul_idempotent, if_pos (by decide)]

/-- The elements of the two short chords. -/
theorem isCyclePair : TypeDStructure.IsCyclePair (borderedDGA torusCircle.reverse)
    ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    (idempotent torusCircle.reverse ({1} : Finset (Fin 2)) *
      chordElement torusCircle.reverse {((2 : Fin 4), (3 : Fin 4))} *
      idempotent torusCircle.reverse ({0} : Finset (Fin 2)))
    (idempotent torusCircle.reverse ({0} : Finset (Fin 2)) *
      chordElement torusCircle.reverse {((1 : Fin 4), (2 : Fin 4))} *
      idempotent torusCircle.reverse ({1} : Finset (Fin 2))) where
  ι_mul_left := by
    show idempotent _ _ * _ = _
    rw [← mul_assoc, ← mul_assoc, idempotent_mul_idempotent, if_pos rfl]
  left_mul_ι := by
    show _ * idempotent _ _ = _
    rw [mul_assoc, idempotent_mul_idempotent, if_pos rfl]
  ι_mul_right := by
    show idempotent _ _ * _ = _
    rw [← mul_assoc, ← mul_assoc, idempotent_mul_idempotent, if_pos rfl]
  right_mul_ι := by
    show _ * idempotent _ _ = _
    rw [mul_assoc, idempotent_mul_idempotent, if_pos rfl]
  d_left := by
    show differential _ = 0
    rw [differential_mul, differential_mul, differential_idempotent, differential_idempotent,
      differential_chordElement_of_succ _ rfl]
    simp
  d_right := by
    show differential _ = 0
    rw [differential_mul, differential_mul, differential_idempotent, differential_idempotent,
      differential_chordElement_of_succ _ rfl]
    simp
  mul_eq_zero := by
    rw [← mul_assoc, ← mul_assoc, idempotent_mul_short.1, idempotent_mul_short.1, mul_assoc _ _
      (chordElement _ _), chordElement_mul_eq_zero (by decide) (Or.inl (by decide)), mul_zero,
      zero_mul]

/-- **The type D structure of the diagram with a finger**, for every structure. -/
theorem isTypeDStructure {J : fingerTorus.StructureFamily} {V : Set fingerTorus.Surface}
    (hV : V ∈ 𝓝 fingerTorus.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) fingerTorus.Surface) ∈
      fingerTorus.structuresSplitOver V) :
    fingerTorus.IsTypeDStructure J isCyclePair.triangle := by
  have hi : ∀ a : Fin 3, (fingerTorus.occupied (generator a))ᶜ =
      (![{1}, {0}, {1}] : Fin 3 → Finset (Fin 2)) a := fun a => by
    rw [occupied_generator]
    revert a
    decide
  refine ⟨⟨V, hV, hJ⟩, Equiv.ofBijective generator generator_bijective, fun a => (hi a).symm,
    fun a b => Eq.symm ?_⟩
  have h := typeDCoefficient_cell hV hJ
  simp only [hi] at h
  have h₀ := fun a b => typeDCoefficient_eq_zero hV hJ (c := a) (d := b)
  change fingerTorus.typeDCoefficient J (generator a) (generator b) = _
  fin_cases a <;> fin_cases b
  · exact h₀ _ _ (by decide)
  · exact (h 0).trans (congrArg (_ * · * _) (List.prod_singleton ..))
  · refine (h 2).trans ?_
    show idempotent _ _ * 1 * idempotent _ _ = idempotent _ _
    rw [mul_one, idempotent_mul_idempotent, if_pos (by decide)]
    rfl
  · exact h₀ _ _ (by decide)
  · exact h₀ _ _ (by decide)
  · exact (h 1).trans (congrArg (_ * · * _) (List.prod_singleton ..))
  · exact h₀ _ _ (by decide)
  · exact h₀ _ _ (by decide)
  · exact h₀ _ _ (by decide)

end FingerTorus

open FingerTorus in
/-- **A type D structure that represents the standard solid torus.**  It has one generator, whose
coefficient in itself is the element of a chord. -/
theorem SolidModel.exists_isTypeDRepresentative_standard :
    ∃ N : TypeDStructure (borderedDGA torusCircle.reverse),
      IsTypeDRepresentative SolidModel.orientation SolidModel.boundaryMap N ∧
      ∃ a : N.Gen, (∀ c, c = a) ∧ N.idem a = ({0} : Finset (Fin 2)) ∧
        N.δ a a = idempotent torusCircle.reverse ({0} : Finset (Fin 2)) *
          chordElement torusCircle.reverse {((1 : Fin 4), (3 : Fin 4))} *
          idempotent torusCircle.reverse ({0} : Finset (Fin 2)) := by
  refine ⟨isCyclePair.loop, ⟨fingerTorus, fingerTorus_represents, isProvinciallyAdmissible,
    fun V hV hp _ => ⟨univ, IsGδ.univ, dense_univ, fun J _ => ⟨isCyclePair.triangle,
      isTypeDStructure (hV.mem_nhds hp) J.2, isCyclePair.loop_isHomotopyEquivalent_triangle⟩⟩⟩,
    (0 : Fin 1), fun c => Subsingleton.elim (α := Fin 1) c 0, rfl, ?_⟩
  refine isCyclePair.loop_δ.trans ?_
  rw [← mul_assoc, ← mul_assoc, idempotent_mul_short.2, idempotent_mul_short.2,
    mul_assoc _ _ (chordElement _ _),
    FloerTheory.BorderedTwist.idempotent_mul_abutting (by decide) (by decide) (by decide)]

end BorderedFloer
