import Canon.Lemmas.Jacobi.Wheeling.StackAlgebra
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Struts between two sites

The diagram made of `n` parallel struts from a site `s` to a site `t`: `n` edges without
trivalent vertices, each joining a leg at `s` to a leg at `t`, the legs at both sites standing in
the same order. In the stacking algebra the class of `n` struts is the `n`-th power of the class
of one strut.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type} [DecidableEq S]

/-- The diagram of `n` parallel struts from the site `s` to the site `t`: no trivalent vertices,
the legs `Sum.inl i` at `s` and `Sum.inr i` at `t` for `i < n`, each in the order of `i`, and an
edge joining `Sum.inl i` to `Sum.inr i` for every `i`. -/
def struts (s t : S) (hst : s ≠ t) (n : ℕ) : TangleDiagram S where
  V := Empty
  L := Fin n ⊕ Fin n
  graph :=
    { pair := Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm (Fin n) (Fin n))
      pair_pair := by
        rintro (⟨v, _⟩ | l | l)
        · exact v.elim
        · rfl
        · rfl
      pair_ne := by
        rintro (⟨v, _⟩ | l | l)
        · exact v.elim
        · exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)
        · exact fun h => Sum.inl_ne_inr (Sum.inr_injective h) }
  legs u := if u = s then (List.finRange n).map Sum.inl else
    if u = t then (List.finRange n).map Sum.inr else []
  legs_nodup u := by
    split_ifs
    · exact (List.nodup_finRange n).map Sum.inl_injective
    · exact (List.nodup_finRange n).map Sum.inr_injective
    · exact List.nodup_nil
  legs_disjoint u u' huu' := by
    intro a ha ha'
    by_cases h1 : u = s
    · rw [if_pos h1] at ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      rw [if_neg fun h => huu' (h1.trans h.symm)] at ha'
      split_ifs at ha'
      · obtain ⟨j, -, hj⟩ := List.mem_map.mp ha'
        exact Sum.inr_ne_inl hj
      · exact List.not_mem_nil ha'
    · rw [if_neg h1] at ha
      by_cases h2 : u = t
      · rw [if_pos h2] at ha
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
        split_ifs at ha' with h3 h4
        · obtain ⟨j, -, hj⟩ := List.mem_map.mp ha'
          exact Sum.inl_ne_inr hj
        · exact huu' (h2.trans h4.symm)
        · exact List.not_mem_nil ha'
      · rw [if_neg h2] at ha
        exact List.not_mem_nil ha
  legs_cover l := by
    rcases l with i | i
    · exact ⟨s, by rw [if_pos rfl]; exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩
    · exact ⟨t, by
        rw [if_neg (Ne.symm hst), if_pos rfl]
        exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩
  linked_leg v := v.elim

variable (s t : S) (hst : s ≠ t) (n : ℕ)

/-- The legs of the struts at their first site. -/
theorem struts_legs_left : (struts s t hst n).legs s = (List.finRange n).map Sum.inl :=
  if_pos rfl

/-- The legs of the struts at their second site. -/
theorem struts_legs_right : (struts s t hst n).legs t = (List.finRange n).map Sum.inr :=
  (if_neg (Ne.symm hst)).trans (if_pos rfl)

/-- The struts have no legs at the other sites. -/
theorem struts_legs_of_ne {u : S} (hs : u ≠ s) (ht : u ≠ t) : (struts s t hst n).legs u = [] :=
  (if_neg hs).trans (if_neg ht)

/-- The list of the first `m + n` indices is the list of the first `m`, followed by the next
`n`. -/
theorem _root_.List.finRange_add' (m n : ℕ) :
    List.finRange (m + n) = (List.finRange m).map (Fin.castAdd n) ++
      (List.finRange n).map (Fin.natAdd m) := by
  rw [← List.ofFn_id, List.ofFn_add, List.ofFn_eq_map, List.ofFn_eq_map]
  rfl

/-- The ends of `m` struts and of `n` further struts, as the ends of `m + n` struts. -/
def strutsLegEquiv (m n : ℕ) : (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n) ≃ Fin (m + n) ⊕ Fin (m + n) :=
  (Equiv.sumSumSumComm (Fin m) (Fin m) (Fin n) (Fin n)).trans
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

/-- The ends on the first site of `m` struts followed by `n` struts are those of `m + n`
struts, in the same order. -/
theorem map_strutsLegEquiv_left (m n : ℕ) :
    (((List.finRange m).map (Sum.inl : Fin m → Fin m ⊕ Fin m)).map Sum.inl ++
        ((List.finRange n).map (Sum.inl : Fin n → Fin n ⊕ Fin n)).map Sum.inr).map
        (strutsLegEquiv m n) = (List.finRange (m + n)).map Sum.inl := by
  rw [List.finRange_add', List.map_append, List.map_append, List.map_map, List.map_map,
    List.map_map, List.map_map, List.map_map, List.map_map]
  rfl

/-- The ends on the second site of `m` struts followed by `n` struts are those of `m + n`
struts, in the same order. -/
theorem map_strutsLegEquiv_right (m n : ℕ) :
    (((List.finRange m).map (Sum.inr : Fin m → Fin m ⊕ Fin m)).map Sum.inl ++
        ((List.finRange n).map (Sum.inr : Fin n → Fin n ⊕ Fin n)).map Sum.inr).map
        (strutsLegEquiv m n) = (List.finRange (m + n)).map Sum.inr := by
  rw [List.finRange_add', List.map_append, List.map_append, List.map_map, List.map_map,
    List.map_map, List.map_map, List.map_map, List.map_map]
  rfl

/-- `m` struts followed by `n` struts are `m + n` struts. -/
theorem iso_stack_struts (κ : S → SiteKind) (m n : ℕ) :
    Iso κ ((struts s t hst m).stack (struts s t hst n)) (struts s t hst (m + n)) := by
  refine Iso.of_pair (Equiv.sumEmpty Empty Empty) (strutsLegEquiv m n) (fun x => ?_) fun u => ?_
  · rcases x with ⟨v | v, _⟩ | (i | i) | (i | i)
    · exact v.elim
    · exact v.elim
    all_goals rfl
  · refine SiteKind.SameLegs.of_eq _ ?_
    have hl : ((struts s t hst m).stack (struts s t hst n)).legs u =
        ((struts s t hst m).legs u).map Sum.inl ++ ((struts s t hst n).legs u).map Sum.inr := rfl
    rw [hl]
    by_cases h1 : u = s
    · subst h1
      rw [struts_legs_left, struts_legs_left, struts_legs_left]
      exact (map_strutsLegEquiv_left m n).symm
    · by_cases h2 : u = t
      · subst h2
        rw [struts_legs_right, struts_legs_right, struts_legs_right]
        exact (map_strutsLegEquiv_right m n).symm
      · rw [struts_legs_of_ne s t hst _ h1 h2, struts_legs_of_ne s t hst _ h1 h2,
          struts_legs_of_ne s t hst _ h1 h2]
        rfl

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  (s t : S) (hst : s ≠ t)

/-- In the stacking algebra, the classes of `m` struts and of `n` struts multiply to the class
of `m + n` struts. -/
theorem of_struts_mul (m n : ℕ) :
    of k κ (struts s t hst m) * of k κ (struts s t hst n) = of k κ (struts s t hst (m + n)) := by
  rw [of_mul_of]
  exact (of_iso (iso_stack_struts s t hst κ m n)).symm

/-- The class of no struts is the unit of the stacking algebra. -/
theorem of_struts_zero : of k κ (struts s t hst 0) = 1 := by
  rw [stack_one_def]
  have : IsEmpty (struts s t hst 0).V := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (struts s t hst 0).L := inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0))
  exact of_iso (iso_empty_of_isEmpty (struts s t hst 0))

/-- The class of `n` struts is the `n`-th power of the class of one strut. -/
theorem of_struts_eq_pow (n : ℕ) :
    of k κ (struts s t hst n) = of k κ (struts s t hst 1) ^ n := by
  induction n with
  | zero => rw [pow_zero, of_struts_zero]
  | succ n ih => rw [pow_succ, ← ih, of_struts_mul]

end TangleSpace

end Jacobi

end
