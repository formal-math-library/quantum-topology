/-
The series of a zigzag: the terms of the open zigzag picture as a series of chord diagrams.
-/
import Canon.Lemmas.Kontsevich.Invariance.ZigzagPicture
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Endpoints

/-!
# The series of a zigzag

The term of degree `m` of a picture is a combination of classes of chord diagrams with `m`
chords, so the terms of a picture form a series in the completed space of chord diagrams on a
circle.  For the open zigzag picture of a profile this is the series by which the birth of two
critical points multiplies the Kontsevich integral; it begins with the diagram without chords.

## Main definitions

* `Kontsevich.Invariance.ZigzagProfile.series`: the series of the zigzag of a profile.

## Main results

* `Kontsevich.Invariance.Picture.term_mem_degree`: the term of degree `m` of a picture is
  homogeneous of degree `m`.
* `Kontsevich.Invariance.ZigzagProfile.series_apply_zero`: the series of a zigzag begins with the
  unit.
-/

open scoped ContDiff
open Set ChordDiagram MeasureTheory

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The term of degree `m` of a picture is homogeneous of degree `m`: it is a combination of
classes of chord diagrams of words of `m` chords, and such a diagram has `m` chords. -/
theorem Picture.term_mem_degree (M : Picture) (m : ℕ) :
    M.term m ∈ ReducedSpace.degree ℂ 1 m := by
  unfold Picture.term
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun w _ => ?_)
  split_ifs with hw
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, order_ofEndpoints _, rfl⟩)
  · exact Submodule.zero_mem _

/-- The term of degree `0` of a picture is the class of the diagram without chords: the only
word without chords has the empty product as integrand, the sequences of no heights are one
point of volume one, and the sign of the empty word is one. -/
theorem Picture.term_zero (M : Picture) : M.term 0 = 1 := by
  have hd : ∀ w : Fin 0 → Fin M.c × Fin M.c,
      wordDiagram M.up w = OnCircles.mk (fun _ => []) isCode_empty := by
    intro w
    unfold wordDiagram ofEndpoints
    congr 1
  have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => i.elim0) := by
    rw [volume_pi]
    exact Measure.pi_of_empty _ _
  have hI : ∀ w : Fin 0 → Fin M.c × Fin M.c, M.wordIntegral w = 1 := by
    intro w
    have hset : {τ : Fin 0 → ℝ | StrictAnti τ} = Set.univ := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun i => i.elim0
    unfold Picture.wordIntegral Picture.wordIntegrand
    rw [hset, Measure.restrict_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [integral_const, hv]
    simp
  unfold Picture.term
  rw [pow_zero, one_smul, Fintype.sum_unique, if_pos fun j => j.elim0, hI, hd,
    ReducedSpace.one_eq_of]
  have hs : wordSign M.up (default : Fin 0 → Fin M.c × Fin M.c) = 1 := by
    unfold wordSign
    simp
  rw [hs, Int.cast_one, mul_one, one_smul]

/-- The series of the zigzag of a profile, ascending if `b` is true: the series whose term of
degree `m` is the term of degree `m` of the open zigzag picture. -/
def ZigzagProfile.series (Z : ZigzagProfile) (b : Bool) : Completed ℂ 1 :=
  fun m => ⟨(Z.picture b).term m, (Z.picture b).term_mem_degree m⟩

/-- The series of a zigzag begins with the diagram without chords. -/
theorem ZigzagProfile.series_apply_zero (Z : ZigzagProfile) (b : Bool) :
    (Z.series b 0 : ReducedSpace ℂ 1) = 1 :=
  (Z.picture b).term_zero

end Invariance

end Kontsevich

end
