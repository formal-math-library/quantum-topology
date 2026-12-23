/-
The deframing sum of a word of chords is the official deframing projector on its diagram.
-/
import Canon.Bridge.Proofs.ChordDiagram.Deframe
import Canon.Lemmas.Checks.ChordDiagram.Spaces
import Canon.Lemmas.ChordDiagram.DeframingProjector
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Circle
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Mul

/-!
# The deframing of a chord diagram on a circle

`Canon.FiniteType.deframeSum R l` is the sum `∑ (-Θ) ^ (n - |J|) · D_J` over the sets `J` of chords
of the chord diagram `D` with the word `l`, in the direct sum of the spaces of diagrams with a
given number of chords.  The official `ChordDiagram.deframingProjector R` is a linear operator on
the space of all chord diagrams on a circle.  The two spaces are isomorphic, and the sum is the
value of the operator at the diagram `D`.

## Main results

* `Published3.Links.chordSumEquiv`: the isomorphism of the spaces of chord diagrams.
* `Published3.Links.chordSumEquiv_deframeSum`: the agreement, for every word in which each letter
  occurs twice.
-/

noncomputable section

open ChordDiagram
open Canon.FiniteType (Skeleton ChordWord FramedChordSpace ChordSpace CircleChordSum)

namespace Published3.Links

variable (R : Type*) [CommRing R]

/-- The direct sum of the spaces of framed chord diagrams with a given number of chords is the
space of chord diagrams on a circle. -/
def chordSumEquiv : CircleChordSum R ≃ₗ[R] Space R 1 :=
  (DFinsupp.mapRange.linearEquiv fun n => (Space.degreeEquiv 1 n R).symm).trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (Space.degree R 1))
      (Checks.Chords.isInternal_space R 1))

/-- The isomorphism on the diagrams with `n` chords. -/
theorem chordSumEquiv_lof (n : ℕ) (x : FramedChordSpace R Skeleton.circle n) :
    chordSumEquiv R (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n x) =
      Space.ofFramed 1 n R x := by
  have h : (DFinsupp.mapRange.linearEquiv fun n => (Space.degreeEquiv 1 n R).symm)
      (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n x) =
        DirectSum.lof R ℕ (fun n => Space.degree R 1 n) n ((Space.degreeEquiv 1 n R).symm x) :=
    DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  exact (congrArg (DirectSum.coeLinearMap (Space.degree R 1)) h).trans
    (DirectSum.coeLinearMap_of _ n _)

variable {R} {α : Type*} [DecidableEq α] {l : List α} {f : α → ℕ}

/-- A word in which every letter occurs twice is a Gauss code of one circle, for every naming of
its letters by different numbers. -/
theorem isCode_map_of_count (hf : Function.Injective f) (hl : ∀ a, l.count a = 2) :
    IsCode fun _ : Fin 1 => l.map f := fun _ a ha => by
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  rw [Fin.sum_univ_one, List.count_map_of_injective _ _ hf, hl]

/-- **The deframing sum is the official deframing projector.**  Let `l` be a word on the circle in
which every letter occurs twice, and let `f` name its letters by different numbers.  The deframing
sum of `l` is the value of the official projector at the chord diagram with this word. -/
theorem chordSumEquiv_deframeSum [Fintype α] (hf : Function.Injective f)
    (hl : ∀ a, l.count a = 2) :
    chordSumEquiv R (Canon.FiniteType.deframeSum R l) =
      deframingProjector R (Space.of R (OnCircles.mk _ (isCode_map_of_count hf hl))) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let v : ChordWord Skeleton.circle (Fin (Fintype.card α)) :=
    ⟨fun _ => l.map e, fun a => by
      rw [sum_circles, Fin.sum_univ_one, ← e.apply_symm_apply a,
        List.count_map_of_injective _ _ e.injective, hl]⟩
  have h1 : Canon.FiniteType.deframeSum R l = Canon.FiniteType.deframeSum R (v.word (.inl 0)) :=
    Canon.FiniteType.deframeSum_congr e (List.IsRotated.refl _)
  have h2 : OnCircles.ofOther (.mk v) = OnCircles.mk _ (isCode_map_of_count hf hl) :=
    OnCircles.ofOther_mk_eq _ v (f ∘ e.symm) (hf.comp e.symm.injective) fun c => by
      simp [v, List.map_map, Function.comp_def]
  rw [h1, ← ChordSpace.deframe_ofDiagram_eq, chordSumEquiv_lof,
    ← ChordSpace.deframeOnComponents_eq_deframe, ← h2, deframingProjector_eq_deframe,
    ← unframedSection_toReduced, Space.toReduced_of, ← Space.ofUnframed_ofDiagram]
  exact (Space.unframedSection_ofUnframed (k := 1) R _).symm

end Published3.Links
