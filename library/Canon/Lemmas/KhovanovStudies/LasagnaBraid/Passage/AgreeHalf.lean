/-
Comparing coloured chains over a web in packed numbers.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.AgreeBeyond
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelChecks

/-!
# Comparing coloured chains over a web in packed numbers

The thicknesses of a web are packed into one number.  Over this number the coloured chains of two
lists of steps are compared at the decreasing pairs of pigments, everywhere or beyond a third list.

* `KhovanovStudies.LasagnaBraid.agree_of_agreePacked`: the packed comparison suffices.
* `KhovanovStudies.LasagnaBraid.agreeBeyond_of_agreePackedBeyond`: so does the one beyond a third list.
-/

open GlFoam GlFoam.BraidModel Numerals QuickDecide

namespace KhovanovStudies.LasagnaBraid

/-- The thicknesses of a web in one number, handed on if they can be read off it. -/
def packThen (g : List ℕ) (k : ℕ → Bool) : Bool :=
  numeralThen (foldOf g 0 fun t n => Nat.lor (Nat.shiftLeft n 4) t) fun w => unpack w == g && k w

/-- The coloured chains over a web agree, compared in packed numbers. -/
def agreePacked (g : List ℕ) (P P' : List Step) : Bool := packThen g fun w => agreeHalf w P P'

/-- The coloured chains over a web agree beyond `R`, compared in packed numbers. -/
def agreePackedBeyond (g : List ℕ) (P P' R : List Step) : Bool :=
  isInside P && isInside P' && isInside R && packThen g fun w => packThen (lastWeb P g) fun v =>
    allOf (quickColourings w) fun p => allOf (packedHistories P p ++ packedHistories P' p) fun k =>
      (match chainsTo P p (packedTop p k), chainsTo P' p (packedTop p k) with
        | [h], [h'] => sameHalf P P' p h h'
        | _, _ => false) ||
      (quickColourings v).any fun t => sameEntries (packedTop p k) t && quickAlone v R t &&
        allBelow 3 fun i => (choices (21 + i) (cell v (21 + i))).contains (cell t (21 + i))

theorem of_packThen {g : List ℕ} {k : ℕ → Bool} (h : packThen g k = true) :
    ∃ w, unpack w = g ∧ k w = true := by
  rw [packThen, numeralThen_eq, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨_, h⟩

/-- **The packed comparison suffices.** -/
theorem agree_of_agreePacked {g : List ℕ} {P P' : List Step} (e : agreePacked g P P' = true) :
    agree g P P' = true := by
  obtain ⟨w, rfl, e'⟩ := of_packThen e
  exact agree_of_agreeHalf e'

/-- **The packed comparison beyond a third suffices.** -/
theorem agreeBeyond_of_agreePackedBeyond {g : List ℕ} {P P' R : List Step}
    (e : agreePackedBeyond g P P' R = true) : agreeBeyond g P P' R = true := by
  rw [agreePackedBeyond, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at e
  obtain ⟨⟨⟨hP, hP'⟩, hR⟩, e⟩ := e
  replace hP := lt_of_isInside hP
  replace hP' := lt_of_isInside hP'
  replace hR := lt_of_isInside hR
  obtain ⟨w, rfl, e⟩ := of_packThen e
  obtain ⟨v, hv, e⟩ := of_packThen e
  rw [agreeBeyond, List.all_eq_true]
  intro μ hμ
  rw [← map_quickColourings] at hμ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hμ
  have e := allOf_iff.1 (allOf_iff.1 e p hp)
  rw [List.all_map, List.all_eq_true]
  intro h hh
  rw [histories_unpack fun s hs x hx => (hP s hs x hx).trans (by decide),
    histories_unpack fun s hs x hx => (hP' s hs x hx).trans (by decide), ← List.map_append] at hh
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hh
  have e := e k hk
  rw [Bool.or_eq_true] at e
  rw [Function.comp_apply, top_unpack, ← map_chainsTo hP, ← map_chainsTo hP', Bool.or_eq_true, ← hv]
  refine e.symm.imp (fun e => ?_) fun e => ?_
  · obtain ⟨t, ht, e⟩ := List.any_eq_true.1 e
    rw [Bool.and_eq_true, Bool.and_eq_true, sameEntries_iff, allBelow_iff] at e
    obtain ⟨⟨et, ea⟩, el⟩ := e
    rw [et, Bool.and_eq_true, List.all_eq_true]
    refine ⟨isAlone_of_quickAlone hR ht ea, fun i hi => ?_⟩
    have hi := List.mem_range.1 hi
    rw [getD_unpack (by omega), getD_unpack (by omega)]
    exact el i hi
  · split at e
    · next h h' e₁ e₂ =>
      rw [e₁, e₂]
      exact sameData_of_sameHalf hP hP' e
    · exact absurd e Bool.false_ne_true

end KhovanovStudies.LasagnaBraid
