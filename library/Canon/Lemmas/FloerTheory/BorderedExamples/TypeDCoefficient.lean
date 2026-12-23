/-
The coefficients of the type D structure: finiteness, products and differential.
-/
import Canon.BorderedFloer.Invariants
import Canon.Lemmas.BorderedFloer.ChordAlgebra.SingleChords
import Canon.Lemmas.BorderedFloer.CountModule.EndChords
import Canon.Lemmas.BorderedFloer.CountModule.Levels
import Canon.Lemmas.BorderedFloer.CountModule.Occupied
import Mathlib.Data.Set.Finite.List

/-!
# The coefficients of the type D structure

For an admissible structure a sequence of single chords that contributes to `δ¹` moves at each
step an occupied pair to another one, and only finitely many sequences contribute.  The product of
two coefficients is the sum over the sequences split in two, and the differential of a coefficient
is the sum over the sequences with two neighbouring composable chords, counted after joining them.
In both formulas the reversed chords are multiplied in the order of their heights.

## Main results

* `FloerTheory.BorderedExamples.matching_fst_ne_snd`: contributing chords join different pairs.
* `FloerTheory.BorderedExamples.finite_support_typeDCoefficient`: finitely many terms.
* `FloerTheory.BorderedExamples.typeDCoefficient_mul`: the product of two coefficients.
* `FloerTheory.BorderedExamples.differential_typeDCoefficient`: the differential of a coefficient.

## See more

* [R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology: Invariance and
  pairing*, §6.1]
-/

open Finset BorderedFloer BorderedFloer.MatchedAlgebra
open BorderedFloer.AnalyticBorderedDiagram

namespace FloerTheory.BorderedExamples

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-! ### Sequences of chords -/

/-- The reversed orientation keeps the pairs of points. -/
theorem matching_reverse_rev (Z : PointedMatchedCircle k) (p : Fin (4 * k)) :
    Z.reverse.matching p.rev = Z.matching p := by
  simp [PointedMatchedCircle.reverse]

/-- The product of the reversed chords is read at a first chord. -/
theorem reversedChordProduct_cons (c : Fin (4 * k) × Fin (4 * k))
    (cs : List (Fin (4 * k) × Fin (4 * k))) :
    reversedChordProduct Z (c :: cs) =
      chordElement Z.reverse {(c.2.rev, c.1.rev)} * reversedChordProduct Z cs := by
  rw [reversedChordProduct, List.map_cons, List.prod_cons]
  rfl

/-- The product of the reversed chords of a concatenation. -/
theorem reversedChordProduct_append (cs ds : List (Fin (4 * k) × Fin (4 * k))) :
    reversedChordProduct Z (cs ++ ds) = reversedChordProduct Z cs * reversedChordProduct Z ds := by
  simp [reversedChordProduct]

/-- A reversed chord after the idempotent of the complement of pairs containing the end of the
chord is zero. -/
theorem idempotent_mul_reversedChord_eq_zero {s : Finset (Fin (2 * k))}
    {c : Fin (4 * k) × Fin (4 * k)} (h : Z.matching c.2 ∈ s) :
    idempotent Z.reverse sᶜ * chordElement Z.reverse {(c.2.rev, c.1.rev)} = 0 := by
  classical
  refine toStrands_injective (funext fun f => ?_)
  rw [idempotent_mul_apply, chordElement_coeff]
  show _ = (0 : ZMod 2)
  split_ifs with h₁ h₂ <;> try rfl
  have hm : c.2.rev ∈ f.source :=
    Strand.fst_mem_source (p := (c.2.rev, c.1.rev)) (h₂.2.symm ▸ mem_singleton_self _)
  have := h₁ ▸ mem_image_of_mem Z.reverse.matching hm
  rw [matching_reverse_rev, mem_compl] at this
  exact absurd h this

/-- One step of a chain of single chords. -/
theorem chain_step {s : Finset (Fin (2 * k))} {c : Fin (4 * k) × Fin (4 * k)}
    (h : ∃ f : Strand (4 * k), Z.IsSection f ∧ f.moving = {c} ∧ f.source.image Z.matching = s) :
    c.1 < c.2 ∧ Z.matching c.1 ∈ s ∧ (Z.matching c.2 ∈ s → Z.matching c.1 = Z.matching c.2) := by
  obtain ⟨h₀, -, -, h₁, h₂⟩ := levelSpec_of_hasSection (t := s) (ρ := {c}) h
  simp only [mem_singleton, forall_eq, exists_eq_left] at h₀ h₁ h₂
  exact ⟨h₀, h₁, h₂⟩

/-- The chords of a chain go up. -/
theorem fst_lt_snd_of_isChordChain : ∀ {s : Finset (Fin (2 * k))}
    {cs : List (Fin (4 * k) × Fin (4 * k))}, IsChordChain Z s (cs.map fun c => {c}) →
      ∀ c ∈ cs, c.1 < c.2
  | _, _ :: _, ⟨hf, h⟩, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact (chain_step hf).1
    · exact fst_lt_snd_of_isChordChain h d hd

/-- A reversed chord after the idempotent of the complement ends at the complement of the pairs
after the chord. -/
theorem idempotent_mul_reversedChord_mul_idempotent {s : Finset (Fin (2 * k))}
    {c : Fin (4 * k) × Fin (4 * k)} (h₁ : Z.matching c.1 ∈ s) :
    idempotent Z.reverse sᶜ * chordElement Z.reverse {(c.2.rev, c.1.rev)} *
        idempotent Z.reverse (MatchedAlgebra.pairsAfter Z s {c})ᶜ =
      idempotent Z.reverse sᶜ * chordElement Z.reverse {(c.2.rev, c.1.rev)} := by
  by_cases h₂ : Z.matching c.2 ∈ s
  · rw [idempotent_mul_reversedChord_eq_zero h₂, zero_mul]
  · rw [idempotent_mul_chordElement_mul_idempotent, if_pos]
    ext i
    simp only [pairsAfter, Finset.image_singleton, matching_reverse_rev, mem_union, mem_sdiff,
      mem_compl, mem_singleton]
    rcases eq_or_ne i (Z.matching c.1) with rfl | hi
    · simp [show Z.matching c.1 ≠ Z.matching c.2 from fun e => h₂ (e ▸ h₁)]
    · simp [hi, not_or, and_comm]

/-- If the product along a chain is non-zero after the idempotent, the chain moves between
different pairs. -/
theorem matching_ne_of_isChordChain : ∀ {s : Finset (Fin (2 * k))}
    {cs : List (Fin (4 * k) × Fin (4 * k))}, IsChordChain Z s (cs.map fun c => {c}) →
      idempotent Z.reverse sᶜ * reversedChordProduct Z cs ≠ 0 →
        ∀ c ∈ cs, Z.matching c.1 ≠ Z.matching c.2
  | s, c :: cs, ⟨hf, h⟩, hne, d, hd => by
    obtain ⟨-, h₁, -⟩ := chain_step hf
    rw [reversedChordProduct_cons, ← mul_assoc,
      ← idempotent_mul_reversedChord_mul_idempotent h₁, mul_assoc] at hne
    rcases List.mem_cons.1 hd with rfl | hd
    · exact fun e => left_ne_zero_of_mul hne (idempotent_mul_reversedChord_eq_zero (e ▸ h₁))
    · exact matching_ne_of_isChordChain h (right_ne_zero_of_mul hne) d hd

/-- A strongly boundary monotone sequence of single chords is a chain. -/
theorem isChordChain_of_isStronglyBoundaryMonotone :
    ∀ {s : Finset (Fin (2 * k))} {cs : List (Fin (4 * k) × Fin (4 * k))},
      (∀ ρ ∈ cs.map fun c => ({c} : Finset (Fin (4 * k) × Fin (4 * k))), ∀ c ∈ ρ, c.1 < c.2) →
      (∀ i : Fin (cs.map fun c => ({c} : Finset (Fin (4 * k) × Fin (4 * k)))).length,
        let t := occupiedAfter Z s ((cs.map fun c => {c}).take i)
        (∀ c ∈ (cs.map fun c => ({c} : Finset (Fin (4 * k) × Fin (4 * k))))[(i : ℕ)],
          Z.matching c.1 ∈ t) ∧
        ∀ c ∈ (cs.map fun c => ({c} : Finset (Fin (4 * k) × Fin (4 * k))))[(i : ℕ)],
          Z.matching c.2 ∈ t → ∃ d ∈ (cs.map fun c => ({c} : Finset (Fin (4 * k) ×
            Fin (4 * k))))[(i : ℕ)], Z.matching d.1 = Z.matching c.2) →
      IsChordChain Z s (cs.map fun c => {c})
  | _, [], _, _ => trivial
  | s, c :: cs, hup, h => by
    refine ⟨hasSection_of_injOn (hup {c} (by simp)) (by simp) (by simp) (h ⟨0, by simp⟩).1
      (h ⟨0, by simp⟩).2, isChordChain_of_isStronglyBoundaryMonotone
        (fun ρ hρ => hup ρ (List.mem_cons_of_mem _ hρ)) fun i => ?_⟩
    exact h i.succ

/-- **Non-zero implies distinct.**  If a sequence of chords is strongly boundary monotone from the
pairs `s` and the product of the reversed chords is non-zero after the idempotent of the
complement, each chord joins two different pairs. -/
theorem matching_fst_ne_snd {s : Finset (Fin (2 * k))} {cs : List (Fin (4 * k) × Fin (4 * k))}
    (h : IsStronglyBoundaryMonotone Z s (cs.map fun c => {c}))
    (hne : idempotent Z.reverse sᶜ * reversedChordProduct Z cs ≠ 0) :
    ∀ c ∈ cs, Z.matching c.1 ≠ Z.matching c.2 :=
  matching_ne_of_isChordChain
    (isChordChain_of_isStronglyBoundaryMonotone h.2.1 fun i => (h.2.2 i).2.2) hne

/-- Along a chain the product lies between the idempotents of the complements. -/
theorem idempotent_mul_reversedChordProduct_mul_idempotent :
    ∀ {s : Finset (Fin (2 * k))} {cs : List (Fin (4 * k) × Fin (4 * k))},
      IsChordChain Z s (cs.map fun c => {c}) →
      idempotent Z.reverse sᶜ * reversedChordProduct Z cs *
          idempotent Z.reverse (occupiedAfter Z s (cs.map fun c => {c}))ᶜ =
        idempotent Z.reverse sᶜ * reversedChordProduct Z cs
  | s, [], _ => by
    simp [reversedChordProduct, occupiedAfter, idempotent_mul_idempotent]
  | s, c :: cs, ⟨hf, h⟩ => by
    have he : occupiedAfter Z s ((c :: cs).map fun c => {c}) =
        occupiedAfter Z (MatchedAlgebra.pairsAfter Z s {c}) (cs.map fun c => {c}) := rfl
    rw [he, reversedChordProduct_cons, ← mul_assoc,
      ← idempotent_mul_reversedChord_mul_idempotent (chain_step hf).2.1]
    simp only [mul_assoc]
    rw [← mul_assoc (idempotent Z.reverse (MatchedAlgebra.pairsAfter Z s {c})ᶜ)
      (reversedChordProduct Z cs), idempotent_mul_reversedChordProduct_mul_idempotent h]

/-- The differential of a product of reversed chords after the idempotent splits each chord in
two at every point inside, the piece at the start of the chord first. -/
theorem idempotent_mul_differential_reversedChordProduct :
    ∀ {s : Finset (Fin (2 * k))} {cs : List (Fin (4 * k) × Fin (4 * k))},
      IsChordChain Z s (cs.map fun c => {c}) →
      idempotent Z.reverse sᶜ * differential (reversedChordProduct Z cs) =
        idempotent Z.reverse sᶜ * ∑ i : Fin cs.length,
          ∑ m ∈ univ.filter (fun m => cs[(i : ℕ)].1 < m ∧ m < cs[(i : ℕ)].2),
            reversedChordProduct Z
              (cs.take i ++ (cs[(i : ℕ)].1, m) :: (m, cs[(i : ℕ)].2) :: cs.drop (i + 1))
  | s, [], _ => by
    have h : differential (1 : MatchedAlgebra Z.reverse) = 0 := by
      rw [← sum_idempotent, map_sum]
      exact Finset.sum_eq_zero fun t _ => differential_idempotent t
    simp [reversedChordProduct, h]
  | s, c :: cs, ⟨hf, h⟩ => by
    classical
    obtain ⟨h₀, h₁, -⟩ := chain_step hf
    have ih := idempotent_mul_differential_reversedChordProduct h
    set u := idempotent Z.reverse sᶜ
    set a := chordElement Z.reverse {(c.2.rev, c.1.rev)}
    have hd : u * differential a = u * ∑ m ∈ univ.filter (fun m => c.1 < m ∧ m < c.2),
        chordElement Z.reverse {(m.rev, c.1.rev)} * chordElement Z.reverse {(c.2.rev, m.rev)} := by
      by_cases hM : Z.matching c.1 = Z.matching c.2
      · have hz : u * a = 0 := idempotent_mul_reversedChord_eq_zero (hM ▸ h₁)
        have hleft : u * differential a = 0 := by
          have := congrArg differential hz
          rwa [differential_mul, differential_idempotent, zero_mul, zero_add, map_zero] at this
        rw [hleft, Finset.sum_eq_zero fun m hm => ?_, mul_zero]
        refine chordElement_mul_eq_zero ?_ (Or.inl ?_)
        · simpa using h₀.ne
        · simpa [matching_reverse_rev] using hM
      · rw [differential_chordElement_eq_mul _ (Fin.rev_lt_rev.2 h₀)
          (by simpa [matching_reverse_rev] using Ne.symm hM)]
        refine congrArg (u * ·) (Finset.sum_nbij' Fin.rev Fin.rev ?_ ?_ ?_ ?_ ?_)
        · intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp ⊢
          exact ⟨Fin.lt_rev_iff.1 hp.2, Fin.rev_lt_iff.1 hp.1⟩
        · intro m hm
          simp only [mem_filter, mem_univ, true_and] at hm ⊢
          exact ⟨Fin.rev_lt_rev.2 hm.2, Fin.rev_lt_rev.2 hm.1⟩
        · exact fun p _ => Fin.rev_rev p
        · exact fun p _ => Fin.rev_rev p
        · intro p _
          simp
    have hrest : u * a * differential (reversedChordProduct Z cs) = u * a *
        ∑ i : Fin cs.length, ∑ m ∈ univ.filter (fun m => cs[(i : ℕ)].1 < m ∧ m < cs[(i : ℕ)].2),
          reversedChordProduct Z
            (cs.take i ++ (cs[(i : ℕ)].1, m) :: (m, cs[(i : ℕ)].2) :: cs.drop (i + 1)) := by
      rw [← idempotent_mul_reversedChord_mul_idempotent h₁, mul_assoc, ih, ← mul_assoc]
    rw [reversedChordProduct_cons, differential_mul, mul_add,
      ← mul_assoc u _ (reversedChordProduct Z cs), hd, ← mul_assoc u a, hrest,
      mul_assoc u _ (reversedChordProduct Z cs), mul_assoc u a, ← mul_add]
    refine congrArg (u * ·) (Eq.symm ((Fin.sum_univ_succ (n := cs.length) _).trans ?_))
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ =>
        (reversedChordProduct_cons _ _).trans ((congrArg _ (reversedChordProduct_cons _ _)).trans
          (mul_assoc _ _ _).symm)
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => reversedChordProduct_cons _ _

/-- Along rising chords the reversed product raises the sum of the final points over that of the
initial points by at least one for each chord. -/
theorem length_add_sum_source_le : ∀ {cs : List (Fin (4 * k) × Fin (4 * k))},
    (∀ c ∈ cs, c.1 < c.2) → ∀ h, (reversedChordProduct Z cs).toStrands h ≠ 0 →
      (cs.length : ℤ) + ∑ i ∈ h.source, (i : ℤ) ≤ ∑ j ∈ h.target, (j : ℤ)
  | [], _, h, hh => by
    simp only [reversedChordProduct, List.map_nil, List.prod_nil, one_apply, ne_eq,
      ite_eq_right_iff, Classical.not_imp, Strand.moving_eq_empty] at hh
    obtain ⟨⟨-, hh⟩, -⟩ := hh
    rw [hh.eq_idStrand]
    simp [(Strand.target_idStrand _).1, (Strand.target_idStrand _).2.1]
  | c :: cs, hup, h, hh => by
    classical
    rw [reversedChordProduct_cons] at hh
    change ((chordElement Z.reverse _).toStrands * (reversedChordProduct Z cs).toStrands) h ≠ 0
      at hh
    rw [StrandsAlgebra.mul_apply] at hh
    obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
    rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hg
    obtain ⟨⟨hc, rfl⟩, hne⟩ := hg
    have hrest := length_add_sum_source_le (fun d hd => hup d (List.mem_cons_of_mem _ hd)) g
      (right_ne_zero_of_mul hne)
    have hfm := left_ne_zero_of_mul hne
    rw [chordElement_coeff, ne_eq, ite_eq_right_iff, Classical.not_imp] at hfm
    have hlt : c.2.rev < c.1.rev := Fin.rev_lt_rev.2 (hup c List.mem_cons_self)
    obtain ⟨e, -⟩ := Strand.mem_moving.1 (hfm.1.2 ▸ mem_singleton_self (c.2.rev, c.1.rev))
    have hsnd : c.1.rev ∉ f.source := fun hs => hlt.ne' (f.inj
      (Strand.apply_eq_self hs fun l hl => by
        rw [hfm.1.2, mem_singleton] at hl
        exact hlt.ne' (congrArg Prod.fst hl)) e)
    have hfst : c.2.rev ∈ f.source := Strand.mem_source.2 ⟨_, e⟩
    have ht : f.target = insert c.1.rev (f.source.erase c.2.rev) := by
      rw [Strand.target_eq, hfm.1.2]
      ext i
      simp only [image_singleton, mem_union, mem_sdiff, mem_singleton, mem_insert, mem_erase]
      tauto
    rw [hc.1.symm, ht, Finset.sum_insert (by simp [hsnd])] at hrest
    rw [(Strand.target_comp hc.1).1, (Strand.target_comp hc.1).2, List.length_cons,
      ← Finset.add_sum_erase _ _ hfst]
    have : (c.2.rev : ℤ) < c.1.rev := by exact_mod_cast hlt
    push_cast
    omega

/-- The reversed chords of a long sequence of rising chords multiply to zero. -/
theorem reversedChordProduct_eq_zero {cs : List (Fin (4 * k) × Fin (4 * k))}
    (hup : ∀ c ∈ cs, c.1 < c.2) (hlen : 4 * k * (4 * k) < cs.length) :
    reversedChordProduct Z cs = 0 := by
  refine toStrands_injective (funext fun h => by_contra fun hne => ?_)
  have h₁ := length_add_sum_source_le hup h hne
  have h₂ : ∑ j ∈ h.target, (j : ℤ) ≤ (4 * k * (4 * k) : ℕ) := by
    refine (Finset.sum_le_card_nsmul _ _ ((4 * k : ℕ) : ℤ) fun j _ => ?_).trans ?_
    · exact_mod_cast j.2.le
    · rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.cast_le]
      exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (Fintype.card_fin _).le)
  have h₃ : 0 ≤ ∑ i ∈ h.source, (i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
  omega

/-! ### The coefficients of a diagram -/

variable {H : AnalyticBorderedDiagram Z}

/-- For an admissible structure the counted sequences of sets of chords are chains that end in
the pairs of the last generator. -/
theorem chain_and_endsOccupied {J : H.StructureFamily} (hJ : J ∈ H.admissibleStructures)
    {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hc : H.curveCount J x y ρs ≠ 0) :
    IsChordChain Z (H.occupied x) ρs ∧ occupiedAfter Z (H.occupied x) ρs = H.occupied y := by
  obtain ⟨V, hV, hJV⟩ := hJ
  obtain ⟨-, -, X, _, _, Pm, Pp, E, u, v, hcurve, -, -⟩ := curves_nonempty_of_curveCount hc
  obtain ⟨_, _⟩ := hcurve.source
  exact ⟨isChordChain_of_isCurve hcurve hV fun s hs a ha w => (hJV.2 s hs).2 a ha w,
    CurveOccupancy.occupiedAfter_eq hcurve hV fun s hs a ha w => (hJV.2 s hs).2 a ha w⟩

variable {J : H.StructureFamily}

/-- A long sequence of chords does not contribute. -/
theorem smul_reversedChordProduct_eq_zero (hJ : J ∈ H.admissibleStructures) (x y : H.Generator)
    {cs : List (Fin (4 * k) × Fin (4 * k))} (hlen : 4 * k * (4 * k) < cs.length) :
    H.curveCount J x y (cs.map fun c => {c}) • reversedChordProduct Z cs = 0 := by
  by_contra h
  exact right_ne_zero_of_smul h (reversedChordProduct_eq_zero
    (fst_lt_snd_of_isChordChain (chain_and_endsOccupied hJ (left_ne_zero_of_smul h)).1) hlen)

/-- **Finiteness.**  For an admissible structure only finitely many sequences of chords
contribute to a coefficient of `δ¹`. -/
theorem finite_support_typeDCoefficient (hJ : J ∈ H.admissibleStructures) (x y : H.Generator) :
    (Function.support fun cs : List (Fin (4 * k) × Fin (4 * k)) =>
      H.curveCount J x y (cs.map fun c => {c}) • reversedChordProduct Z cs).Finite :=
  (List.finite_length_le _ (4 * k * (4 * k))).subset fun _ hcs =>
    not_lt.1 fun hlen => hcs (smul_reversedChordProduct_eq_zero hJ x y hlen)

/-- A coefficient of `δ¹` is a finite sum over the short sequences of chords. -/
theorem typeDCoefficient_eq_sum (hJ : J ∈ H.admissibleStructures) (x y : H.Generator) :
    H.typeDCoefficient J x y = idempotent Z.reverse (H.occupied x)ᶜ *
      (∑ cs ∈ (List.finite_length_le _ (4 * k * (4 * k))).toFinset,
        H.curveCount J x y (cs.map fun c => {c}) • reversedChordProduct Z cs) *
      idempotent Z.reverse (H.occupied y)ᶜ := by
  rw [typeDCoefficient, finsum_eq_sum_of_support_subset _ fun cs hcs => ?_]
  rw [Finset.mem_coe, Set.Finite.mem_toFinset]
  exact not_lt.1 fun hlen => hcs (smul_reversedChordProduct_eq_zero hJ x y hlen)

/-- The product of a contributing sequence ends at the idempotent of its last generator. -/
theorem smul_idempotent_mul_reversedChordProduct (hJ : J ∈ H.admissibleStructures)
    (x y : H.Generator) (cs : List (Fin (4 * k) × Fin (4 * k))) :
    H.curveCount J x y (cs.map fun c => {c}) •
        (idempotent Z.reverse (H.occupied x)ᶜ * reversedChordProduct Z cs *
          idempotent Z.reverse (H.occupied y)ᶜ) =
      H.curveCount J x y (cs.map fun c => {c}) •
        (idempotent Z.reverse (H.occupied x)ᶜ * reversedChordProduct Z cs) := by
  by_cases hc : H.curveCount J x y (cs.map fun c => {c}) = 0
  · simp [hc]
  · rw [← (chain_and_endsOccupied hJ hc).2,
      idempotent_mul_reversedChordProduct_mul_idempotent (chain_and_endsOccupied hJ hc).1]

/-- **The product of two coefficients.**  It is the sum over the pairs of sequences of the product
of the two counts times the reversed chords of the first sequence followed by those of the
second. -/
theorem typeDCoefficient_mul (hJ : J ∈ H.admissibleStructures) (x w y : H.Generator) :
    H.typeDCoefficient J x w * H.typeDCoefficient J w y =
      idempotent Z.reverse (H.occupied x)ᶜ *
        (∑ᶠ p : List (Fin (4 * k) × Fin (4 * k)) × List (Fin (4 * k) × Fin (4 * k)),
          (H.curveCount J x w (p.1.map fun c => {c}) *
            H.curveCount J w y (p.2.map fun c => {c})) • reversedChordProduct Z (p.1 ++ p.2)) *
        idempotent Z.reverse (H.occupied y)ᶜ := by
  set S := (List.finite_length_le (Fin (4 * k) × Fin (4 * k)) (4 * k * (4 * k))).toFinset
  set u := idempotent Z.reverse (H.occupied x)ᶜ
  set t := idempotent Z.reverse (H.occupied w)ᶜ
  set v := idempotent Z.reverse (H.occupied y)ᶜ
  have hS : ∀ cs, cs ∉ S → 4 * k * (4 * k) < cs.length := fun cs h => by
    simpa [S] using h
  rw [finsum_eq_sum_of_support_subset (s := S ×ˢ S) _ fun p hp => ?_, Finset.sum_product,
    typeDCoefficient_eq_sum hJ, typeDCoefficient_eq_sum hJ]
  · have htt : t * t = t := by rw [idempotent_mul_idempotent, if_pos rfl]
    have hterm : u * (∑ cs ∈ S, H.curveCount J x w (cs.map fun c => {c}) •
        reversedChordProduct Z cs) * t =
        u * ∑ cs ∈ S, H.curveCount J x w (cs.map fun c => {c}) • reversedChordProduct Z cs := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun cs _ => ?_
      rw [mul_smul_comm, smul_mul_assoc]
      exact smul_idempotent_mul_reversedChordProduct hJ x w cs
    rw [mul_assoc t _ v, ← mul_assoc (u * _ * t) t _, mul_assoc (u * _) t t, htt, hterm,
      ← mul_assoc, mul_assoc u, Finset.sum_mul_sum]
    refine congrArg (fun X => u * X * v) (Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => ?_)
    rw [reversedChordProduct_append, smul_mul_assoc, mul_smul_comm, smul_smul]
  · obtain ⟨p₁, p₂⟩ := p
    simp only [Function.mem_support, ← smul_smul, reversedChordProduct_append] at hp
    rw [Finset.coe_product, Set.mem_prod]
    constructor <;> refine Finset.mem_coe.2 (Classical.byContradiction fun h => hp ?_)
    · rw [smul_comm, ← smul_mul_assoc,
        smul_reversedChordProduct_eq_zero hJ x w (hS _ h), zero_mul, smul_zero]
    · rw [← mul_smul_comm, smul_reversedChordProduct_eq_zero hJ w y (hS _ h), mul_zero, smul_zero]

/-- **The differential of a coefficient.**  It is the sum over the sequences and over the ways to
split one chord at a point inside it of the count of the sequence times the reversed chords of
the longer sequence, in which the piece from the start of the chord comes first. -/
theorem differential_typeDCoefficient (hJ : J ∈ H.admissibleStructures) (x y : H.Generator) :
    differential (H.typeDCoefficient J x y) =
      idempotent Z.reverse (H.occupied x)ᶜ *
        (∑ᶠ cs : List (Fin (4 * k) × Fin (4 * k)),
          H.curveCount J x y (cs.map fun c => {c}) • ∑ i : Fin cs.length,
            ∑ m ∈ univ.filter (fun m => cs[(i : ℕ)].1 < m ∧ m < cs[(i : ℕ)].2),
              reversedChordProduct Z
                (cs.take i ++ (cs[(i : ℕ)].1, m) :: (m, cs[(i : ℕ)].2) :: cs.drop (i + 1))) *
        idempotent Z.reverse (H.occupied y)ᶜ := by
  set S := (List.finite_length_le (Fin (4 * k) × Fin (4 * k)) (4 * k * (4 * k))).toFinset
  set u := idempotent Z.reverse (H.occupied x)ᶜ
  have hd : ∀ cs, H.curveCount J x y (cs.map fun c => {c}) •
      (u * differential (reversedChordProduct Z cs)) =
      H.curveCount J x y (cs.map fun c => {c}) • (u * ∑ i : Fin cs.length,
        ∑ m ∈ univ.filter (fun m => cs[(i : ℕ)].1 < m ∧ m < cs[(i : ℕ)].2),
          reversedChordProduct Z
            (cs.take i ++ (cs[(i : ℕ)].1, m) :: (m, cs[(i : ℕ)].2) :: cs.drop (i + 1))) := by
    intro cs
    by_cases hc : H.curveCount J x y (cs.map fun c => {c}) = 0
    · simp [hc]
    · rw [idempotent_mul_differential_reversedChordProduct
        (chain_and_endsOccupied hJ hc).1]
  rw [typeDCoefficient_eq_sum hJ, differential_mul, differential_mul, differential_idempotent,
    differential_idempotent, zero_mul, zero_add, mul_zero, add_zero]
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun cs hcs => ?_]
  · refine congrArg (· * _) ?_
    rw [map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun cs _ => ?_
    rw [map_smul, mul_smul_comm, hd cs, ← mul_smul_comm]
  · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    show cs.length ≤ 4 * k * (4 * k)
    refine not_lt.1 fun hlen => hcs ?_
    by_cases hc : H.curveCount J x y (cs.map fun c => {c}) = 0
    · simp [hc]
    have hup := fst_lt_snd_of_isChordChain (chain_and_endsOccupied hJ hc).1
    dsimp only
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun m hm => ?_, smul_zero]
    refine reversedChordProduct_eq_zero (fun c hmem => ?_) ?_
    · simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with h | rfl | rfl | h
      exacts [hup c (List.mem_of_mem_take h), (mem_filter.1 hm).2.1, (mem_filter.1 hm).2.2,
        hup c (List.mem_of_mem_drop h)]
    · simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
      omega

end FloerTheory.BorderedExamples
