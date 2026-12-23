/-
Two strands of which only the first has a maximum of the height.
-/
import Canon.Lemmas.Kontsevich.HumpStrand
import Canon.Lemmas.Tangle.StrandExamples
import Canon.Tangle.Morse

/-!
# An S-shaped strand beside a straight one

`FurtherTheory.humpBeside h hh` has two strands that descend from the top face to the bottom one:
the first is S-shaped, with one maximum and one minimum of the height, and the second is straight.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FurtherTheory

open TangleB

/-- An S-shaped strand above `x = 1/4` beside a straight strand at `x = 3/4`, both directed
downwards. -/
def humpBeside (h : ℝ) (hh : 0 < h) : TangleB 2 0 :=
  TangleB.ofStrands 1 h one_pos hh
    (fun i : Fin 2 => if i = 0 then humpStrand (1 / 4) (1 / 8) h else Curve.strand (3 / 4) h true)
    (fun i => by
      fin_cases i
      exacts [humpStrand_contDiff _ _ h, Curve.contDiff_strand _ _ _])
    (fun i t _ => by
      fin_cases i
      exacts [deriv_humpStrand_ne_zero _ t (by norm_num) hh.ne',
        Curve.deriv_strand_ne_zero _ hh.ne' _ t])
    (fun i i' t _ t' _ hst => by
      have hne : ∀ a b : ℝ, humpStrand (1 / 4) (1 / 8) h a ≠ Curve.strand (3 / 4) h true b := by
        intro a b e
        have e1 : 1 / 4 + 1 / 8 * Real.sin (2 * Real.pi * a) = 3 / 4 :=
          congrArg (fun p : ℝ × ℝ × ℝ => p.1) e
        linarith [Real.sin_le_one (2 * Real.pi * a)]
      fin_cases i <;> fin_cases i'
      · exact ⟨rfl, humpStrand_injective _ (by norm_num) hh.ne' hst⟩
      · exact absurd hst (hne t t')
      · exact absurd hst.symm (hne t' t)
      · exact ⟨rfl, ((Curve.strand_eq_iff hh.ne' true).1 hst).2⟩)
    (fun i t ht => by
      fin_cases i
      · exact humpStrand_mem_openBox hh (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]) ht
      · have hz := Curve.strand_snd_snd_mem_Ioo (3 / 4) hh true ht
        exact ⟨by norm_num [Curve.strand], by norm_num [Curve.strand], by norm_num [Curve.strand],
          by norm_num [Curve.strand], hz.1, hz.2⟩)
    (fun i => by
      fin_cases i <;> simp [humpStrand_zero, Curve.strand, endLines] <;> norm_num)
    (fun i => by
      fin_cases i <;> simp [humpStrand_one, Curve.strand, endLines] <;> norm_num)

/-- The S-shaped strand has one maximum of the height and the straight strand none. -/
theorem ncard_isLocalMax_humpBeside (h : ℝ) (hh : 0 < h) :
    Set.ncard {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax ((humpBeside h hh).arcHeight 0) s} = 1 ∧
      {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax ((humpBeside h hh).arcHeight 1) s} = ∅ := by
  refine ⟨TangleB.ncard_isLocalMax_humpStrand (1 / 4) (1 / 8) hh, ?_⟩
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hmax
  have hd : HasDerivAt ((humpBeside h hh).arcHeight 1) (h * -1) s :=
    ((hasDerivAt_id' s).const_sub 1).const_mul h
  have h0 := hmax.hasDerivAt_eq_zero hd
  rw [mul_neg_one, neg_eq_zero] at h0
  exact hh.ne' h0

end FurtherTheory

end
