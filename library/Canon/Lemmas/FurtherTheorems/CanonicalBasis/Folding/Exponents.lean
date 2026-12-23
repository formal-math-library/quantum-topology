import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Powers

/-!
# Exponents of monomials

For a list of letters that contains every letter often enough, every word of a given length is the
word with repeated letters of suitable exponents.

* `FurtherTheorems.CanonicalBasis.Exponents`: the exponents that give a word of a weight.
* `FurtherTheorems.CanonicalBasis.exists_powerWord_rounds_eq`: every word is of this form.
-/

namespace FurtherTheorems.CanonicalBasis

variable {I : Type*}

/-- Words with repeated letters for a concatenation. -/
theorem powerWord_append {l l' : List I} {s s' : List ℕ} (h : s.length = l.length) :
    powerWord (l ++ l') (s ++ s') = powerWord l s ++ powerWord l' s' := by
  rw [powerWord, List.zip_append h.symm, List.flatMap_append]
  rfl

/-- One letter of a list without repetitions. -/
theorem flatMap_replicate_ite [DecidableEq I] {l : List I} (hl : l.Nodup) {i : I} (hi : i ∈ l) :
    (l.flatMap fun j => List.replicate (if j = i then 1 else 0) j) = [i] := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    rw [List.flatMap_cons]
    by_cases h : j = i
    · subst h
      rw [if_pos rfl, List.flatMap_eq_nil_iff.2 fun k hk => by
        rw [if_neg fun h : k = j => hj (h ▸ hk), List.replicate_zero]]
      rfl
    · rw [if_neg h, ih hl ((List.mem_cons.1 hi).resolve_left (Ne.symm h))]
      rfl

/-- Every word is a word with repeated letters for sufficiently many rounds. -/
theorem exists_powerWord_rounds_eq [Fintype I] {m : ℕ} {w : List I} (hw : w.length ≤ m) :
    ∃ s : List ℕ, s.length = (rounds I m).length ∧ powerWord (rounds I m) s = w := by
  classical
  induction m generalizing w with
  | zero => exact ⟨[], rfl, (List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)).symm⟩
  | succ m ih =>
    have hrounds : rounds I (m + 1) = (Finset.univ : Finset I).toList ++ rounds I m := by
      rw [rounds, List.replicate_succ, List.flatten_cons, rounds]
    obtain ⟨f, w', hw', hf⟩ : ∃ (f : I → ℕ) (w' : List I), w'.length ≤ m ∧
        ((Finset.univ : Finset I).toList.flatMap fun i => List.replicate (f i) i) ++ w' = w := by
      rcases w with _ | ⟨i, w⟩
      · exact ⟨fun _ => 0, [], Nat.zero_le m, by simp⟩
      · refine ⟨fun j => if j = i then 1 else 0, w, Nat.le_of_succ_le_succ hw, ?_⟩
        rw [flatMap_replicate_ite (Finset.nodup_toList _) (by simp)]
        rfl
    obtain ⟨s, hs, rfl⟩ := ih hw'
    refine ⟨(Finset.univ : Finset I).toList.map f ++ s, ?_, ?_⟩
    · rw [hrounds, List.length_append, List.length_append, List.length_map, hs]
    · rw [hrounds, powerWord_append (List.length_map _), ← hf]
      congr 1
      have h := List.zip_map' (f := id) (g := f) (l := (Finset.univ : Finset I).toList)
      rw [List.map_id] at h
      rw [powerWord, h, List.flatMap_map]
      rfl

/-- The exponents for a list of letters that give a word of a weight. -/
abbrev Exponents [DecidableEq I] (l : List I) (ν : I → ℕ) : Type :=
  {s : List ℕ // s.length = l.length ∧ ∀ i, (powerWord l s).count i = ν i}

/-- A weight has finitely many exponents. -/
instance [DecidableEq I] (l : List I) (ν : I → ℕ) : Finite (Exponents l ν) := by
  have h : ∀ (s : Exponents l ν) (k : Fin l.length),
      s.1[(k : ℕ)]'(lt_of_lt_of_eq k.2 s.2.1.symm) < ν l[k] + 1 := fun s k => by
    have h1 : (k : ℕ) < (l.zip s.1).length := by
      rw [List.length_zip, s.2.1, min_self]
      exact k.2
    rw [Nat.lt_succ_iff, ← s.2.2]
    refine le_of_le_of_eq ?_ List.count_flatMap.symm
    refine List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.2 ⟨(l.zip s.1)[(k : ℕ)], List.getElem_mem h1, ?_⟩)
    simp
  refine Finite.of_injective (β := ∀ k : Fin l.length, Fin (ν l[k] + 1))
    (fun s k => ⟨_, h s k⟩) fun s s' hss => Subtype.ext ?_
  refine List.ext_getElem (s.2.1.trans s'.2.1.symm) fun n h1 h2 => ?_
  exact congrArg Fin.val (congrFun hss ⟨n, h1.trans_eq s.2.1⟩)

end FurtherTheorems.CanonicalBasis
