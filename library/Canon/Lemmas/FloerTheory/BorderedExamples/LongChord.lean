/-
The type D structure of the standard solid torus is the long chord.
-/
import Canon.Lemmas.FloerTheory.BorderedExamples.RectangleCount
import Canon.Lemmas.FloerTheory.BorderedExamples.TypeDCoefficient

/-!
# The long chord

On the standard diagram of the solid torus only one sequence of chords has a non-zero product of
the reversed chords between the idempotents of the generator: the chord from the second point to
the third and then that from the first to the second.  The count of its curves is one for the
complex structure, so `δ¹` of the generator is the long chord of the reversed circle.  In the
opposite order the same reversed chords multiply to zero.

## Main results

* `FloerTheory.BorderedExamples.eq_of_summand_ne_zero`: the only sequence that can contribute.
* `FloerTheory.BorderedExamples.typeDCoefficient_solidTorus`: the long chord.
* `FloerTheory.BorderedExamples.reversed_order_eq_zero`: the opposite order gives zero.
-/

noncomputable section

open scoped Manifold ContDiff
open BorderedFloer BorderedFloer.MatchedAlgebra BorderedFloer.AnalyticBorderedDiagram
open BorderedFloer.AnalyticDiagramTest
open BorderedFloer.RectangleCurve (structureFamily)
open BorderedFloer.SolidTorusCrossing (gen)

namespace FloerTheory.BorderedExamples

/-- Neighbouring chords whose starting point and final point are different points of one pair,
in this order, make the reversed product zero. -/
theorem reversedChordProduct_eq_zero_of_matched {k : ℕ} {Z : PointedMatchedCircle k}
    {c d : Fin (4 * k) × Fin (4 * k)} (hne : c.1 ≠ d.2) (h : Z.matching c.1 = Z.matching d.2)
    (pre post : List (Fin (4 * k) × Fin (4 * k))) :
    reversedChordProduct Z (pre ++ c :: d :: post) = 0 := by
  rw [reversedChordProduct_append, reversedChordProduct_cons, reversedChordProduct_cons,
    ← mul_assoc (chordElement Z.reverse _),
    chordElement_mul_eq_zero (by simpa using hne) (Or.inl (by simpa [matching_reverse_rev] using h)),
    zero_mul, mul_zero]

/-- For an admissible structure only the sequence of the rectangle can contribute to `δ¹`. -/
theorem eq_of_summand_ne_zero {J : solidTorus.StructureFamily}
    (hJ : J ∈ solidTorus.admissibleStructures) {cs : List (Fin 4 × Fin 4)}
    (hc : solidTorus.curveCount J gen gen (cs.map fun c => {c}) ≠ 0)
    (hP : idempotent torusCircle.reverse ({1} : Finset (Fin 2))ᶜ *
      reversedChordProduct torusCircle cs ≠ 0) :
    cs = [((1 : Fin 4), 2), ((0 : Fin 4), 1)] := by
  obtain ⟨hch, hocc⟩ := chain_and_endsOccupied hJ hc
  rw [occupied_gen] at hch hocc
  have hdist := matching_ne_of_isChordChain hch hP
  have h1 : ∀ c : Fin 4 × Fin 4, c.1 < c.2 → torusCircle.matching c.1 ∈ ({1} : Finset (Fin 2)) →
      torusCircle.matching c.1 ≠ torusCircle.matching c.2 → c = (1, 2) := by decide +kernel
  have h2 : ∀ c : Fin 4 × Fin 4, c.1 < c.2 → torusCircle.matching c.1 ∈ ({0} : Finset (Fin 2)) →
      torusCircle.matching c.1 ≠ torusCircle.matching c.2 →
      c = (0, 1) ∨ (1 : Fin 4) ≠ c.2 ∧ torusCircle.matching 1 = torusCircle.matching c.2 := by
    decide +kernel
  rcases cs with _ | ⟨c, rest⟩
  · exact absurd (curveCount_nil hJ gen gen) hc
  obtain ⟨hf, hrest⟩ := hch
  obtain ⟨hlt, hmem, -⟩ := chain_step hf
  obtain rfl := h1 c hlt hmem (hdist c List.mem_cons_self)
  rcases rest with _ | ⟨d, rest⟩
  · exact absurd hocc (by decide)
  obtain ⟨hf', hrest'⟩ := hrest
  obtain ⟨hlt', hmem', -⟩ := chain_step hf'
  rw [show MatchedAlgebra.pairsAfter torusCircle ({1} : Finset (Fin 2))
    {((1 : Fin 4), (2 : Fin 4))} = {0} by decide] at hmem'
  rcases h2 d hlt' hmem' (hdist d (List.mem_cons_of_mem _ List.mem_cons_self)) with rfl | hz
  swap
  · refine absurd ?_ hP
    have e := reversedChordProduct_eq_zero_of_matched (Z := torusCircle)
      (c := ((1 : Fin 4), (2 : Fin 4))) hz.1 hz.2 [] rest
    rw [List.nil_append] at e
    rw [e, mul_zero]
  rcases rest with _ | ⟨e, rest⟩
  · rfl
  obtain ⟨hf'', -⟩ := hrest'
  obtain ⟨hlt'', hmem'', -⟩ := chain_step hf''
  rw [show MatchedAlgebra.pairsAfter torusCircle
    (MatchedAlgebra.pairsAfter torusCircle ({1} : Finset (Fin 2))
      {((1 : Fin 4), (2 : Fin 4))}) {((0 : Fin 4), (1 : Fin 4))} = {1} by decide] at hmem''
  obtain rfl := h1 e hlt'' hmem'' (hdist e (by simp))
  refine absurd ?_ hP
  have e := reversedChordProduct_eq_zero_of_matched (Z := torusCircle)
    (c := ((0 : Fin 4), (1 : Fin 4))) (d := ((1 : Fin 4), (2 : Fin 4))) (by decide) (by decide)
    [((1 : Fin 4), (2 : Fin 4))] rest
  rw [List.singleton_append] at e
  rw [e, mul_zero]

/-- **The coefficient of the rectangle.**  For the complex structure `δ¹` of the generator has at
the generator the chord of the reversed circle from the second point to the fourth. -/
theorem typeDCoefficient_solidTorus :
    solidTorus.typeDCoefficient structureFamily gen gen =
      idempotent torusCircle.reverse ({0} : Finset (Fin 2)) *
        chordElement torusCircle.reverse {((1 : Fin 4), (3 : Fin 4))} *
        idempotent torusCircle.reverse ({0} : Finset (Fin 2)) := by
  have hJ : (structureFamily : solidTorus.StructureFamily) ∈ solidTorus.admissibleStructures :=
    ⟨Set.univ, Filter.univ_mem, structureFamily_mem Set.univ⟩
  have hone : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  let _ : ∀ f : Strand (4 * 1), Decidable (torusCircle.reverse.IsSection f) := fun f =>
    decidable_of_iff ((∀ a ∈ f.source, ∀ b ∈ f.source,
        torusCircle.reverse.matching a = torusCircle.reverse.matching b → a = b) ∧
      ∀ a ∈ f.target, ∀ b ∈ f.target,
        torusCircle.reverse.matching a = torusCircle.reverse.matching b → a = b) Iff.rfl
  have hcoeff : ∀ (ρ : Finset (Fin (4 * 1) × Fin (4 * 1))) (f : Strand (4 * 1)),
      (chordElement torusCircle.reverse ρ).toStrands f =
        if torusCircle.reverse.IsSection f ∧ f.moving = ρ then 1 else 0 := fun ρ f => by
    rw [chordElement_coeff]
    by_cases h : torusCircle.reverse.IsSection f ∧ f.moving = ρ
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  let f₀ : Strand (4 * 1) := ⟨![none, some 3, none, none], by decide⟩
  set l₀ : List (Fin (4 * 1) × Fin (4 * 1)) := [((1 : Fin 4), (2 : Fin 4)), ((0 : Fin 4), (1 : Fin 4))]
    with hl₀
  have heq : solidTorus.typeDCoefficient structureFamily gen gen =
      idempotent torusCircle.reverse ({0} : Finset (Fin 2)) * reversedChordProduct torusCircle l₀ *
        idempotent torusCircle.reverse ({0} : Finset (Fin 2)) := by
    rw [typeDCoefficient_eq_sum hJ, occupied_gen, hone, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_eq_single l₀]
    · rw [show solidTorus.curveCount structureFamily gen gen (l₀.map fun c => {c}) = 1 from
        curveCount_rectangle, one_smul]
    · intro cs _ hcs
      by_contra hne
      rw [mul_smul_comm, smul_mul_assoc] at hne
      exact hcs (eq_of_summand_ne_zero hJ (left_ne_zero_of_smul hne)
        (hone.symm ▸ left_ne_zero_of_mul (right_ne_zero_of_smul hne)))
    · intro hl
      refine absurd ((Set.Finite.mem_toFinset _).2 ?_) hl
      show l₀.length ≤ 4 * 1 * (4 * 1)
      simp [hl₀]
  have hval : (solidTorus.typeDCoefficient structureFamily gen gen).toStrands f₀ = 1 := by
    rw [heq, mul_idempotent_apply, idempotent_mul_apply, if_pos (by decide), if_pos (by decide),
      hl₀, reversedChordProduct, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_singleton]
    refine (StrandsAlgebra.mul_apply _ _ _).trans ?_
    have hc := hcoeff
    simp only [MatchedAlgebra.toStrands] at hc
    simp only [hc]
    decide +kernel
  have hsec : torusCircle.reverse.IsSection f₀ :=
    show (∀ a ∈ f₀.source, ∀ b ∈ f₀.source,
        torusCircle.reverse.matching a = torusCircle.reverse.matching b → a = b) ∧
      ∀ a ∈ f₀.target, ∀ b ∈ f₀.target,
        torusCircle.reverse.matching a = torusCircle.reverse.matching b → a = b by decide
  refine toStrands_injective (funext fun f => ?_)
  by_cases hf : f = f₀
  · subst hf
    rw [hval, mul_idempotent_apply, idempotent_mul_apply, if_pos (by decide), if_pos (by decide),
      hcoeff, if_pos ⟨hsec, by decide⟩]
  · rw [show (solidTorus.typeDCoefficient structureFamily gen gen).toStrands f = 0 from
      by_contra fun hne => hf ?_, mul_idempotent_apply, idempotent_mul_apply, hcoeff]
    · split_ifs with ht hs hsec <;> try rfl
      refine absurd ?_ hf
      obtain ⟨hm, hs', -⟩ := section_eq f hsec.1 hs ht fun hh => by
        have := hsec.2
        rw [(Strand.moving_eq_empty f).2 hh] at this
        exact Finset.singleton_ne_empty _ this.symm
      exact Strand.ext_of_source_moving (hs'.trans (by decide)) (hm.trans (by decide))
    · obtain ⟨hm, hs', -⟩ := typeDCoefficient_support hJ hne
      exact Strand.ext_of_source_moving (hs'.trans (by decide)) (hm.trans (by decide))

/-- The coefficient of the rectangle is not zero. -/
theorem typeDCoefficient_solidTorus_ne_zero :
    solidTorus.typeDCoefficient structureFamily gen gen ≠ 0 := by
  intro h
  let f₀ : Strand (4 * 1) := ⟨![none, some 3, none, none], by decide⟩
  have hsec : torusCircle.reverse.IsSection f₀ :=
    show (∀ a ∈ f₀.source, ∀ b ∈ f₀.source,
        torusCircle.reverse.matching a = torusCircle.reverse.matching b → a = b) ∧
      ∀ a ∈ f₀.target, ∀ b ∈ f₀.target,
        torusCircle.reverse.matching a = torusCircle.reverse.matching b → a = b by decide
  have e := congrArg (fun a => a.toStrands f₀) (typeDCoefficient_solidTorus.symm.trans h)
  simp only [mul_idempotent_apply, idempotent_mul_apply, chordElement_coeff] at e
  rw [if_pos (by decide), if_pos (by decide), if_pos ⟨hsec, by decide⟩] at e
  exact one_ne_zero e

/-- **The opposite order.**  Multiplied in the opposite order the two reversed chords of the
rectangle give zero. -/
theorem reversed_order_eq_zero :
    reversedChordProduct torusCircle [((0 : Fin 4), (1 : Fin 4)), ((1 : Fin 4), (2 : Fin 4))] = 0 :=
  reversedChordProduct_eq_zero_of_matched (by decide) (by decide) [] []

end FloerTheory.BorderedExamples
