/-
The code of a word with the crossings ordered so that the lowest position comes last.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.CodePermute
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.CodeMergeSplit
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.EdgeScalars
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Prod.Lex

/-!
# The order of the letters for the gauge

Number the letters of a word from the highest position down, those of one position from the last
in time to the first.  Then the last turned crossing of a state is the first turned letter of the
lowest position, so turning it back keeps the meetings on different circles.

## Main results

* `FloerLinks.GrigsbyNi.Seam.StrandCode.isMergeOrSplit_permute`.
* `FloerLinks.GrigsbyNi.Braided.IsWordCode.exists_order`.
-/

open Function KhovanovB.CubeCommutes FloerLinks.GrigsbyNi.Seam

namespace KhovanovB.CubeCommutes

variable {X X' A A' B B' : Type*} {f : X → A} {g : X → B} {f' : X' → A'} {g' : X' → B'}

/-- Renaming the points keeps a merge. -/
theorem Refines.relabel {p q : X} (h : Refines f g p q) {e : X → X'} (he : Surjective e)
    (hf : ∀ u v, f' (e u) = f' (e v) ↔ f u = f v)
    (hg : ∀ u v, g' (e u) = g' (e v) ↔ g u = g v) : Refines f' g' (e p) (e q) := by
  refine ⟨fun hh => h.1 ((hf _ _).1 hh), (hg _ _).2 h.2.1, fun u v => ?_⟩
  obtain ⟨u, rfl⟩ := he u
  obtain ⟨v, rfl⟩ := he v
  simp only [hf, hg]
  exact h.2.2 u v

/-- Renaming the points keeps merges and splits. -/
theorem MergeOrSplit.relabel {p q : X} (h : MergeOrSplit f g p q) {e : X → X'} (he : Surjective e)
    (hf : ∀ u v, f' (e u) = f' (e v) ↔ f u = f v)
    (hg : ∀ u v, g' (e u) = g' (e v) ↔ g u = g v) : MergeOrSplit f' g' (e p) (e q) :=
  h.imp (fun h => h.relabel he hf hg) fun h => h.relabel he hg hf

end KhovanovB.CubeCommutes

namespace FloerLinks.GrigsbyNi.Seam.StrandCode

variable {n m : ℕ} (S : StrandCode n m) (π : Equiv.Perm (Fin m))

/-- Changing one coordinate, read along the permutation. -/
theorem update_comp_symm (s : Fin m → Bool) (c : Fin m) (b : Bool) :
    update s c b ∘ π.symm = update (s ∘ π.symm) (π c) b := by
  funext t
  rcases eq_or_ne t (π c) with rfl | ht
  · simp
  · have : π.symm t ≠ c := fun e => ht (by rw [← e, Equiv.apply_symm_apply])
    simp [update_of_ne ht, update_of_ne this]

/-- **Reordering keeps merges and splits.** -/
theorem isMergeOrSplit_permute
    (hms : ∀ s c, s c = false → S.IsMergeOrSplit s c) {s : Fin m → Bool} {c : Fin m}
    (hc : s c = false) : (S.permute π).IsMergeOrSplit s c := by
  have h := (hms (s ∘ π.symm) (π c) (by simpa using hc)).relabel
    (permuteNode (n := n) π).surjective (f' := (S.permute π).circ s)
    (g' := (S.permute π).circ (update s c true)) (fun u v => S.circ_permute_iff π s u v)
    fun u v => by rw [S.circ_permute_iff, update_comp_symm]
  rwa [← inSeg_permute, permuteNode_inr, Equiv.symm_apply_apply] at h

/-- The states with the meetings apart correspond. -/
theorem isTopState_permute (s : Fin m → Bool) :
    (S.permute π).IsTopState s ↔ S.IsTopState (s ∘ π.symm) :=
  forall_congr' fun j => forall_congr' fun j' =>
    imp_congr (S.circ_permute_iff π s (Sum.inl j) (Sum.inl j')) Iff.rfl

end FloerLinks.GrigsbyNi.Seam.StrandCode

namespace FloerLinks.GrigsbyNi.Braided.IsWordCode

open Grid.BraidGrid

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {n : ℕ} {hn : n ≤ m}
  {S : StrandCode n w.length}

/-- **An order with the gauge property**: turning back the last turned crossing keeps the
meetings on different circles. -/
theorem exists_order (h : IsWordCode w hn S) : ∃ o : Equiv.Perm (Fin w.length),
    ∀ s c, (S.permute o).IsTopState s → s c = !(S.permute o).oriented c →
      (∀ j, c < j → s j = (S.permute o).oriented j) →
      (S.permute o).IsTopState (update s c ((S.permute o).oriented c)) := by
  set key : Fin w.length → Lex (ℕ × Fin w.length) := fun t => toLex (pos w t, t)
  refine ⟨Fin.revPerm.trans (Tuple.sort key), fun s c hs hc hup => ?_⟩
  set o := Fin.revPerm.trans (Tuple.sort key) with ho
  have hanti : ∀ i, i ≤ c → key (o c) ≤ key (o i) := fun i hi =>
    Tuple.monotone_sort key (show Fin.revPerm c ≤ Fin.revPerm i by simpa using hi)
  rw [S.isTopState_permute] at hs ⊢
  rw [StrandCode.update_comp_symm]
  have hturned : ∀ j, (s ∘ o.symm) j ≠ S.oriented j → key (o c) ≤ key j := fun j hj => by
    have hle : o.symm j ≤ c := le_of_not_gt fun hlt => by
      have := hup _ hlt
      simp [StrandCode.permute, this] at hj
    simpa using hanti _ hle
  refine h.injective_circ_update_oriented hs
    (by simpa [StrandCode.permute] using hc) (fun j hj => ?_) fun j hj hp => ?_
  · rcases Prod.Lex.le_iff.1 (hturned j hj) with hlt | ⟨he, -⟩
    · exact le_of_lt hlt
    · exact le_of_eq he
  · rcases Prod.Lex.le_iff.1 (hturned j hj) with hlt | ⟨-, hle⟩
    · exact absurd (show pos w (o c) < pos w j from hlt) (by omega)
    · exact hle

end FloerLinks.GrigsbyNi.Braided.IsWordCode
