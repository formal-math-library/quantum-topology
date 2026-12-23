import Canon.Lemmas.Links2.Proofs.StrandChord.Associator
import Canon.Lemmas.Links2.Proofs.StrandChord.Cosimplicial
import Canon.Other.Proofs.Lemmas.FiniteType.Strand.Weights
import Canon.Published2.LinkingWeights

/-!
# The weight systems of the linking numbers

The proofs use two small weight systems on chord diagrams on strands.  `joinWeight i j` sees the
chord between the strands `i` and `j`.  It is the official weight system of their linking number.
`triangleWeight` sees two chords on three strands that share one strand, with the sign of their
arrangement.  It is the difference of two of the official weight systems of the triple linking
numbers `μ(ij;k)`, which belong to different orders of the strands.

## Main statements

* `Published2.Links.StrandWords.joinWeight_eq`: the weight system of the linking number.
* `Published2.Links.StrandWords.triangleWeight_eq`: the weight system of the triple linking number.
-/

noncomputable section

namespace Published2.Links.StrandWords

open StrandChord StrandChord.Diagram LinkingWeights
open Canon.FiniteType (Skeleton FramedChordSpace ChordWord joinWeight triangleWeight)
open Canon.FiniteType.ThreeStrands (signOf)

variable (R : Type*) [CommRing R] {m : ℕ}

/-- A diagram with one chord is the chord between the strands `i` and `j` if and only if it has the
right number of chord ends on every strand. -/
theorem ofWords_eq_chord_iff {w : Fin m → List (Fin 1)} (hw : ∀ a, ∑ s, (w s).count a = 2)
    (i j : Fin m) : ofWords w = chord i j ↔
      ∀ s, (w s).length = (if s = i then 1 else 0) + if s = j then 1 else 0 := by
  have hl : ∀ s, ((ChordWord.singleChord i j).word (.inr s)).length =
      (if s = i then 1 else 0) + if s = j then 1 else 0 := fun s => by
    simp [ChordWord.singleChord, apply_ite List.length]
  rw [← ofOther_singleChord, ofOther_mk]
  constructor
  · intro h s
    rw [← hl, ← count_ofWords hw, h, count_ofWords (count_strandWord _)]
  · intro h
    congr 1
    funext s
    exact List.ext_getElem ((h s).trans (hl s).symm) fun _ _ _ => Subsingleton.elim _ _

/-- **The weight system of the linking number.**  The number of chords between the strands `i` and
`j` of the proofs is the official weight system of the linking number of these strands. -/
theorem joinWeight_eq (i j : Fin m) (x : FramedChordSpace R (Skeleton.strands m) 1) :
    joinWeight i j x = linkingWeight R i j (strandEquiv R m 1 x) := by
  refine LinearMap.congr_fun (g := linkingWeight R i j ∘ₗ (strandEquiv R m 1).toLinearMap)
    (FramedChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  have h : linkingWeight R i j (strandEquiv R m 1 (FramedChordSpace.ofDiagram R (.mk w))) =
      if ofOther (.mk w) = chord i j then 1 else 0 := by
    rw [linkingWeight, LinearMap.comp_apply, Submodule.subtype_apply]
    exact (congrArg _ (ofFramed_ofDiagram R _)).trans (ChordAlgebra.liftLinear_of ..)
  refine (FramedChordSpace.lift_ofDiagram _ _ _).trans (Eq.trans ?_ h.symm)
  exact if_congr (ofWords_eq_chord_iff (count_strandWord w) i j).symm rfl rfl

/-- The weight of the proofs on three words cut out of one word with two chords. -/
private theorem signOf_cut : ∀ p ∈ ([[0, 0, 1, 1], [0, 1, 0, 1], [0, 1, 1, 0], [1, 0, 0, 1],
      [1, 0, 1, 0], [1, 1, 0, 0]] : List (List (Fin 2))), ∀ i < 5, ∀ j < 5 - i,
    signOf ![p.take i, (p.drop i).take j, (p.drop i).drop j] =
      braidWeight (ofWords ![(p.drop i).drop j, p.take i, (p.drop i).take j]) -
        braidWeight (ofWords ![p.take i, (p.drop i).drop j, (p.drop i).take j]) := by
  decide +kernel

/-- The words with two letters that occur twice. -/
private theorem mem_of_count : ∀ p : List (Fin 2), p.count 0 = 2 → p.count 1 = 2 →
    p ∈ ([[0, 0, 1, 1], [0, 1, 0, 1], [0, 1, 1, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 1, 0, 0]] :
      List (List (Fin 2))) := by
  intro p h0 h1
  have hl : p.length = 4 := by
    have := Multiset.sum_count_eq_card (s := Finset.univ) (m := (p : Multiset (Fin 2))) (by simp)
    simpa [Fin.sum_univ_two, h0, h1] using this.symm
  match p, hl with
  | [a, b, c, d], _ => revert a b c d; decide

/-- The sign of three words is the difference of two values of the official weight. -/
theorem signOf_eq_sub {v : Fin 3 → List (Fin 2)} (hv : ∀ a, ∑ s, (v s).count a = 2) :
    signOf v = braidWeight (ofWords ![v 2, v 0, v 1]) - braidWeight (ofWords ![v 0, v 2, v 1]) := by
  have hp := mem_of_count (v 0 ++ (v 1 ++ v 2))
    (by simpa [Fin.sum_univ_three, add_assoc] using hv 0)
    (by simpa [Fin.sum_univ_three, add_assoc] using hv 1)
  have hl : (v 0).length + ((v 1).length + (v 2).length) = 4 := by
    rw [← List.length_append, ← List.length_append]
    revert hp
    generalize v 0 ++ (v 1 ++ v 2) = p
    revert p
    decide
  have h := signOf_cut _ hp (v 0).length (by omega) (v 1).length (by omega)
  simp only [List.take_left, List.drop_left] at h
  rw [← h]
  congr 1
  funext s
  fin_cases s <;> rfl

/-- The official weight system of the triple linking number of three strands in any order, on a
diagram given by words. -/
theorem tripleLinkingWeight_ofDiagram (σ : Equiv.Perm (Fin 3))
    (w : ChordWord (Skeleton.strands 3) (Fin 2)) :
    tripleLinkingWeight R (σ 1) (σ 2) (σ 0)
        (strandEquiv R 3 2 (FramedChordSpace.ofDiagram R (.mk w))) =
      (braidWeight (ofWords fun s => w.word (.inr (σ s))) : R) := by
  have hg : ![some (σ 0), some (σ 1), some (σ 2)] = fun s => some (σ s) := by
    funext s
    fin_cases s <;> rfl
  have h := ofFramed_extendStrands R σ.symm.toEmbedding (g := fun s => some (σ s))
    (fun s => by simp) (fun j s h => by simp [← Option.some_injective _ h])
    (FramedChordSpace.ofDiagram R (.mk w))
  have hw : ofOther ((Canon.FiniteType.ChordDiagram.mk w).extendStrands σ.symm.toEmbedding) =
      ofWords fun s => w.word (.inr (σ s)) := by
    refine congrArg ofWords (funext fun s => ?_)
    show Function.extend σ.symm (fun s => w.word (.inr s)) (fun _ => []) s = _
    conv_lhs => rw [← σ.symm_apply_apply s]
    exact σ.symm.injective.extend_apply _ _ _
  rw [FramedChordSpace.extendStrands_ofDiagram, ofFramed_ofDiagram, hw] at h
  rw [tripleLinkingWeight, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply, hg]
  refine (congrArg _ h.symm).trans ((ChordAlgebra.liftLinear_of ..).trans ?_)
  simp only [braidWeight, apply_ite (Int.cast : ℤ → R), Int.cast_one, Int.cast_neg, Int.cast_zero]

/-- **The weight system of the triple linking number.**  The weight of the proofs on three strands
is the difference of the official weight systems of the triple linking numbers `μ(01;2)` and
`μ(21;0)`. -/
theorem triangleWeight_eq (x : FramedChordSpace R (Skeleton.strands 3) 2) :
    triangleWeight x = tripleLinkingWeight R 0 1 2 (strandEquiv R 3 2 x) -
      tripleLinkingWeight R 2 1 0 (strandEquiv R 3 2 x) := by
  refine LinearMap.congr_fun (g := (tripleLinkingWeight R 0 1 2 - tripleLinkingWeight R 2 1 0) ∘ₗ
    (strandEquiv R 3 2).toLinearMap) (FramedChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  have h1 := tripleLinkingWeight_ofDiagram R (finRotate 3).symm w
  have h2 := tripleLinkingWeight_ofDiagram R (Equiv.swap 1 2) w
  refine (FramedChordSpace.lift_ofDiagram _ _ _).trans (Eq.trans ?_ (congrArg₂ _ h1 h2).symm)
  rw [Canon.FiniteType.ThreeStrands.weight_mk, signOf_eq_sub (count_strandWord w), Int.cast_sub]
  congr 4
  · funext s
    fin_cases s <;> rfl
  · funext s
    fin_cases s <;> rfl

end Published2.Links.StrandWords
