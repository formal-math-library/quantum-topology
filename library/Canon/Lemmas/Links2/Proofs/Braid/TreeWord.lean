import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.Braid.Combing.Generation
import Canon.Lemmas.Braid.MarkovWord
import Canon.Lemmas.Links2.Proofs.Braid.Clasp
import Canon.Published2.Braid.TreeCommutator

/-!
# Words of tree claspers and tree commutators

`Canon.BraidWord.IsTreeWord n w` holds for certain words `w` on `n + 2` strands. Their braids are
tree commutators in the sense of `Published2.Braid.IsTreeCommutator`, namely those for which the
leaves of the tree have been attached in the order of the strands and by positive clasps.

## Main results

* `Published2.Links.Braid.isTreeCommutator_of_isTreeWord`: the braids of tree words are tree
  commutators of all strands.
* `Published2.Links.Braid.exists_isTreeWord_iff`: which tree commutators they are.
-/

namespace Published2.Links.Braid

open _root_.Braid (BraidGroup)
open _root_.Braid.BraidGroup (mk inclSucc)
open _root_.Braid.PureBraidGroup (A)
open Published2.Braid (IsTreeCommutator)
open Canon.BraidWord (IsTreeWord lastClasp invWord)
open scoped commutatorElement

variable {n : ℕ}

/-- The clasps of the last strand in the group presented by the Artin generators. -/
private theorem mk_lastClasp (i : Fin n) :
    mk (n + 1) (FreeGroup.mk (lastClasp i)) = A i.castSucc (Fin.last n) :=
  (Bridge.Braid.groupEquiv (n + 1)).injective ((_root_.Braid.groupEquiv_mk _).trans
    (ofWord_lastClasp i))

/-- The braid of the word of a tree with one more leaf. -/
private theorem mk_grow (x : Canon.BraidWord (n + 2)) (i : Fin (n + 2)) :
    mk (n + 1 + 2) (FreeGroup.mk (x.map (fun l => (⟨l.1, by have := l.1.isLt; omega⟩, l.2)) ++
      lastClasp i ++ invWord (x.map fun l => (⟨l.1, by have := l.1.isLt; omega⟩, l.2)) ++
      invWord (lastClasp i))) =
      ⁅inclSucc (n + 2) (mk (n + 2) (FreeGroup.mk x)), A i.castSucc (Fin.last (n + 2))⁆ := by
  rw [← mk_lastClasp, _root_.Braid.BraidGroup.inclSucc_mk_mk, commutatorElement_def, ← map_inv,
    ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  rfl

/-- The braid of the word of the tree with two leaves. -/
private theorem mk_clasp :
    mk 2 (FreeGroup.mk (Canon.BraidWord.brunnianWord 0)) = A (0 : Fin 2) 1 := by
  rw [show (FreeGroup.mk (Canon.BraidWord.brunnianWord 0) : FreeGroup (Fin (2 - 1))) =
    FreeGroup.of 0 ^ 2 from rfl, map_pow, _root_.Braid.BraidGroup.mk_of]
  exact (_root_.Braid.PureBraidGroup.A_adjacent (n := 2) 0).symm

/-- A tree commutator stays one when a straight last strand is added. -/
private theorem isTreeCommutator_inclSucc {s : Finset (Fin n)} {b : BraidGroup n}
    (h : IsTreeCommutator s b) :
    IsTreeCommutator (s.map Fin.castSuccEmb) (inclSucc n b) := by
  induction h with
  | @clasp i j h e =>
    rw [map_zpow, _root_.Braid.Combing.inclSucc_A]
    simpa using IsTreeCommutator.clasp (i := i.castSucc) (j := j.castSucc) (by simpa using h) e
  | @grow s b i j h hi hj e ih =>
    rw [map_commutatorElement, map_zpow, _root_.Braid.Combing.inclSucc_A]
    simpa using
      ih.grow (i := i.castSucc) (j := j.castSucc) (by simpa using hi) (by simpa using hj) e

/-- **Tree words spell tree commutators.** The braid of a tree word on `n + 2` strands is a tree
commutator whose leaves are all the strands. -/
theorem isTreeCommutator_of_isTreeWord {w : Canon.BraidWord (n + 2)} (h : IsTreeWord n w) :
    IsTreeCommutator Finset.univ (mk (n + 2) (FreeGroup.mk w)) := by
  induction h with
  | clasp =>
    rw [mk_clasp, show (Finset.univ : Finset (Fin 2)) = {0, 1} from rfl]
    simpa using IsTreeCommutator.clasp (i := (0 : Fin 2)) (j := 1) (by decide) 1
  | @grow n x h i ih =>
    rw [mk_grow]
    have := (isTreeCommutator_inclSucc ih).grow (i := i.castSucc) (j := Fin.last (n + 2))
      (by simp) (by simp) 1
    rw [Units.val_one, zpow_one] at this
    convert this
    exact (Finset.eq_univ_iff_forall.2 fun k => k.lastCases (by simp) (by simp)).symm

/-- **Which tree commutators tree words spell.** The braids of the tree words on `n + 2` strands are
the tree commutators that arise from the clasp of the first two strands when each further strand
`k` in turn becomes a new leaf next to an earlier strand `f k`, with a positive clasp. -/
theorem exists_isTreeWord_iff {b : BraidGroup (n + 2)} :
    (∃ w, IsTreeWord n w ∧ mk (n + 2) (FreeGroup.mk w) = b) ↔
      ∃ f : Fin n → Fin (n + 2), (∀ k, f k < k.succ.succ) ∧
        b = Fin.foldl n (fun x k => ⁅x, A (f k) k.succ.succ⁆) (A 0 1) := by
  have hfold : ∀ {n : ℕ} (f : Fin n → Fin (n + 2)),
      inclSucc (n + 2) (Fin.foldl n (fun x k => ⁅x, A (f k) k.succ.succ⁆) (A 0 1)) =
        Fin.foldl n (fun x k => ⁅x, A (f k).castSucc k.castSucc.succ.succ⁆) (A 0 1) := by
    intro n f
    rw [Fin.foldl_eq_finRange_foldl, Fin.foldl_eq_finRange_foldl,
      ← List.foldl_hom (f := inclSucc (n + 2)) (init := A 0 1)]
    · rw [_root_.Braid.Combing.inclSucc_A]
      rfl
    · intro x k
      rw [map_commutatorElement, _root_.Braid.Combing.inclSucc_A]
      rfl
  constructor
  · rintro ⟨w, hw, rfl⟩
    induction hw with
    | clasp => exact ⟨Fin.elim0, fun k => k.elim0, mk_clasp⟩
    | @grow n x h i ih =>
      obtain ⟨f, hf, hb⟩ := ih
      refine ⟨Fin.snoc (fun k => (f k).castSucc) i.castSucc, fun k => ?_, ?_⟩
      · induction k using Fin.lastCases with
        | last => simp
        | cast k => simpa [Fin.lt_def] using hf k
      · rw [mk_grow, hb, hfold, Fin.foldl_succ_last]
        simp
  · rintro ⟨f, hf, rfl⟩
    induction n with
    | zero => exact ⟨_, .clasp, mk_clasp⟩
    | succ n ih =>
      have hlt : ∀ k, (f k : ℕ) < n + 2 := fun k =>
        (Fin.lt_def.1 (hf k)).trans_le (by simp; omega)
      obtain ⟨w, hw, e⟩ := ih (fun k => ⟨f k.castSucc, hlt _⟩) fun k => by
        simpa [Fin.lt_def] using hf k.castSucc
      refine ⟨_, hw.grow ⟨f (Fin.last n), hlt _⟩, ?_⟩
      rw [mk_grow, e, hfold, Fin.foldl_succ_last]
      rfl

end Published2.Links.Braid
