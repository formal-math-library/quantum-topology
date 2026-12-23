import Canon.LanglandsStatement.SatakeFunctor.RootSet

/-!
# Runs across several clusters

Four steps over three labels in separate clusters, the middle two at two labels each: at each
cluster one step is just before the next and no other two steps meet.  Here being between two steps
is a matter of chains of comparisons and not of single ones: the first and the last step are no
run, though no single step is after the one and before the other.

## Main definitions

* `LanglandsTheory.RootSplit.zigzag`: the operation.

## Main results

* `LanglandsTheory.RootSplit.not_exists_carrier_zigzag_ends`
* `LanglandsTheory.RootSplit.before_zigzag_last`
-/

universe w

open CategoryTheory InfinityCat

namespace LanglandsTheory.RootSplit

open LanglandsStatement FactorisationOperation

/-- Four steps over three separate labels, the step `a` at the labels `a - 1` and `a` in range. -/
def zigzag : FactorisationOperation.{w} where
  src :=
    { index := FinPtd.of 4
      colour := fun a => ⟨min a.val (3 - a.val), ⊥, true⟩ }
  tgt :=
    { index := FinPtd.of 1
      colour := fun _ => ⟨2, ⊥, true⟩ }
  hom :=
    { index := fun _ => some (0 : Fin 1)
      label := fun a _ _ i => (⟨a.val - 1 + i.val, by
        have ha : a.val < 4 := a.isLt
        have hi : i.val < min a.val (3 - a.val) + 1 := i.isLt
        change a.val - 1 + i.val < 3
        omega⟩ : Fin 3)
      reflects := fun a _ _ i i' h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
      isHecke_eq_false := fun _ _ _ h => nomatch h
      exists_eq_label := fun b _ j => ⟨(⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin 4),
        congrArg some (Subsingleton.elim (0 : Fin 1) b), (0 : Fin (_ + 1)), rfl,
        Fin.ext (show j.val + 1 - 1 + 0 = j.val by omega)⟩
      before := fun _ j a a' => a.val = j.val ∧ a'.val = j.val + 1
      before_congr := fun _ j j' h => by
        obtain rfl : j = j' := h
        rfl
      meets_of_before := fun b j a a' ⟨ha, ha'⟩ => by
        have hj : j.val < 3 := j.isLt
        have e : some (0 : Fin 1) = some b := congrArg some (Subsingleton.elim (0 : Fin 1) b)
        refine ⟨⟨rfl, e, ⟨min a.val 1, ?_⟩, ?_⟩, ⟨rfl, e, (0 : Fin (_ + 1)), ?_⟩⟩
        · change min a.val 1 < min a.val (3 - a.val) + 1
          omega
        · exact Fin.ext (show a.val - 1 + min a.val 1 = j.val by omega)
        · exact Fin.ext (show a'.val - 1 + 0 = j.val by omega)
      acyclic := fun a h => by
        have key : ∀ x y : Fin 4, Relation.TransGen
            (fun s t : Fin 4 => ∃ (_ : Fin 1) (j : Fin 3), s.val = j.val ∧ t.val = j.val + 1)
              x y → x.val < y.val := by
          intro x y h
          induction h with
          | single h => obtain ⟨_, j, h, h'⟩ := h; omega
          | tail _ h ih => obtain ⟨_, j, h, h'⟩ := h; omega
        exact lt_irrefl _ (key a a h)
      before_trans := fun _ j a a' a'' h h' => by
        obtain ⟨-, h⟩ := h
        obtain ⟨h', -⟩ := h'
        omega
      before_total := fun _ j a a' => by
        rintro ⟨_, _, i, hai⟩ ⟨_, _, i', hai'⟩ hne
        have h₁ : a.val - 1 + i.val = j.val := congrArg Fin.val hai
        have h₂ : a'.val - 1 + i'.val = j.val := congrArg Fin.val hai'
        have hb : i.val < min a.val (3 - a.val) + 1 := i.isLt
        have hb' : i'.val < min a'.val (3 - a'.val) + 1 := i'.isLt
        have hne' : a.val ≠ a'.val := fun e => hne (Fin.ext e)
        omega }
  root := (0 : Fin 1)

/-- A step is compared only with the next. -/
theorem precedes_zigzag_iff {a b : Fin 4} :
    Precedes zigzag.{w} a b ↔ b.val = a.val + 1 := by
  refine ⟨fun ⟨j, h, h'⟩ => by omega, fun h => ?_⟩
  have hb : b.val < 4 := b.isLt
  exact ⟨(⟨a.val, by omega⟩ : Fin 3), rfl, h⟩

/-- Every position is a step. -/
theorem mem_heckeInputs_zigzag (a : Fin 4) : a ∈ heckeInputs zigzag.{w} :=
  ⟨rfl, rfl⟩

/-- A chain of comparisons goes up. -/
theorem lt_of_transGen_zigzag {a b : Fin 4} (h : Relation.TransGen (Precedes zigzag.{w}) a b) :
    a.val < b.val := by
  induction h with
  | single h => exact (precedes_zigzag_iff.1 h) ▸ Nat.lt_succ_self _
  | tail _ h ih => exact ih.trans ((precedes_zigzag_iff.1 h) ▸ Nat.lt_succ_self _)

/-- **The first and the last step are no run**, though no single step is after the first and before
the last. -/
theorem not_exists_carrier_zigzag_ends :
    (∀ c : Fin 4, ¬ (Precedes zigzag.{w} (0 : Fin 4) c ∧ Precedes zigzag.{w} c (3 : Fin 4))) ∧
      ¬ ∃ D : RootSet zigzag.{w}, D.carrier = ({0, 3} : Set (Fin 4)) := by
  refine ⟨fun c ⟨h, h'⟩ => ?_, ?_⟩
  · have h₁ : c.val = 0 + 1 := precedes_zigzag_iff.1 h
    have h₂ : 3 = c.val + 1 := precedes_zigzag_iff.1 h'
    omega
  rintro ⟨D, hD⟩
  have h : (1 : Fin 4) ∈ D.carrier :=
    D.mem_of_between (a := (0 : Fin 4)) (b := (3 : Fin 4)) (hD.symm.subset (Or.inl rfl))
      (hD.symm.subset (Or.inr rfl)) (.single (precedes_zigzag_iff.2 rfl))
      (.head (precedes_zigzag_iff.2 rfl : Precedes zigzag.{w} (1 : Fin 4) (2 : Fin 4))
        (.single (precedes_zigzag_iff.2 rfl)))
  have h' : (1 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) := hD.subset h
  simp at h'

/-- The run of the last step: what is before it is all three others, and around it lies its label
alone. -/
theorem before_zigzag_last {D : RootSet zigzag.{w}} (hD : D.carrier = ({3} : Set (Fin 4))) :
    D.before.inputs = ({0, 1, 2} : Set (Fin 4)) ∧ D.before.support = ({2} : Set (Fin 3)) := by
  have h₂ : Relation.TransGen (Precedes zigzag.{w}) (2 : Fin 4) (3 : Fin 4) :=
    .single (precedes_zigzag_iff.2 rfl)
  have h₁ := h₂.head (precedes_zigzag_iff.2 rfl : Precedes zigzag.{w} (1 : Fin 4) (2 : Fin 4))
  have h₀ := h₁.head (precedes_zigzag_iff.2 rfl : Precedes zigzag.{w} (0 : Fin 4) (1 : Fin 4))
  refine ⟨Set.ext fun (a : Fin 4) => ⟨?_, ?_⟩, Set.ext fun (j : Fin 3) => ⟨?_, ?_⟩⟩
  · rintro ⟨ha, -⟩
    have hne : a.val ≠ 3 := fun e => ha (hD.symm.subset (Fin.ext e : a = (3 : Fin 4)))
    have hlt : a.val < 4 := a.isLt
    rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 by omega) with e | e | e
    exacts [Or.inl (Fin.ext e), Or.inr (Or.inl (Fin.ext e)), Or.inr (Or.inr (Fin.ext e))]
  · intro ha
    refine ⟨fun h => ?_, (3 : Fin 4), hD.symm.subset rfl, ?_⟩
    · have e : a.val = 3 := congrArg Fin.val (show a = (3 : Fin 4) from hD.subset h)
      rcases ha with rfl | rfl | rfl <;> cases e
    · rcases ha with rfl | rfl | rfl
      exacts [h₀, h₁, h₂]
  · rintro ⟨a, ha, -, i, rfl⟩
    obtain rfl : a = (3 : Fin 4) := hD.subset ha
    have hi : i.val < 0 + 1 := i.isLt
    exact Fin.ext (show 2 + i.val = 2 by omega)
  · rintro rfl
    exact ⟨(3 : Fin 4), hD.symm.subset rfl, rfl, (0 : Fin (_ + 1)), rfl⟩

end LanglandsTheory.RootSplit
