import Canon.Lemmas.StrandChord.LiftsCable
import Canon.Lemmas.StrandChord.ClosureCyclic
import Canon.Lemmas.StrandChord.ClosureIsolated
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Jacobi.Cabling.Basic
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.StrandChord.Completion
import Canon.Lemmas.GroupTheory.IterateCycle
import Mathlib.GroupTheory.Perm.Fin

/-!
# Cabling of chord diagrams and cabling of Jacobi diagrams

A chord diagram on one strand is lifted to `m + 1` parallel strands by summing over all ways of
putting each end point of a chord on one of the strands. Closing the parallel strands along their
cyclic rotation gives one circle, which winds `m + 1` times around the closure of the single
strand; a lifting then amounts to the choice of a lap for every end point, and the end points are
met along the long circle lap after lap. Hence the map `λ` from chord diagrams to Jacobi diagrams
on the circle carries this operation on chord diagrams to the sum of the cables of a Jacobi
diagram over all lifts of its legs.

* `Jacobi.exists_ofChordSpace_closurePerm_pull_of`: the statement for one chord diagram, with
  the closed diagrams written as diagrams of the pairing of the end points.
* `Jacobi.ofChordSpace_closurePerm_pull_eq_cabling`: the statement for the algebra of chord
  diagrams on one strand and the cabling operation `Jacobi.cabling`.
* `Jacobi.ofChordSpace_closurePerm_pull`: the same for formal sums, term by term.
-/

noncomputable section

namespace ChordDiagram

open Finset

variable {α : Type*} [DecidableEq α]

/-- An end point of a chord set is joined by a chord of the set to another end point. -/
theorem exists_mk_mem_of_mem_chordPoints {U : Finset (Sym2 α)} (x : {x // x ∈ chordPoints U}) :
    ∃ y : {y // y ∈ chordPoints U}, s(x.1, y.1) ∈ U := by
  obtain ⟨c, hc, hx⟩ := mem_chordPoints.mp x.2
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
  exact ⟨⟨y, mem_chordPoints.mpr ⟨_, hc, Sym2.mem_mk_right _ _⟩⟩, hc⟩

/-- The other end of a chord at an end point of a set of chords. -/
def partner (U : Finset (Sym2 α)) (x : {x // x ∈ chordPoints U}) : {x // x ∈ chordPoints U} :=
  (exists_mk_mem_of_mem_chordPoints x).choose

theorem mk_partner_mem (U : Finset (Sym2 α)) (x : {x // x ∈ chordPoints U}) :
    s(x.1, (partner U x).1) ∈ U :=
  (exists_mk_mem_of_mem_chordPoints x).choose_spec

theorem IsChordSet.partner_ne {U : Finset (Sym2 α)} (hU : IsChordSet U)
    (x : {x // x ∈ chordPoints U}) : partner U x ≠ x := by
  intro h
  have h1 := mk_partner_mem U x
  rw [h] at h1
  exact hU.not_isDiag _ h1 (Sym2.mk_isDiag_iff.mpr rfl)

theorem IsChordSet.partner_involutive {U : Finset (Sym2 α)} (hU : IsChordSet U) :
    Function.Involutive (partner U) := by
  intro x
  have h1 := mk_partner_mem U x
  have h2 := mk_partner_mem U (partner U x)
  have h3 := hU.eq_of_mem _ h1 _ h2 (partner U x).1 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  rw [Sym2.eq_iff] at h3
  rcases h3 with ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd (Subtype.ext h.symm) (hU.partner_ne x)
  · exact Subtype.ext h.symm

/-- The two ends of a chord lie on the same chord. -/
theorem IsChordSet.chordsAt_partner {U : Finset (Sym2 α)} (hU : IsChordSet U)
    (x : {x // x ∈ chordPoints U}) : chordsAt U (partner U x).1 = chordsAt U x.1 := by
  rw [hU.chordsAt_eq (mk_partner_mem U x) (Sym2.mem_mk_right _ _),
    hU.chordsAt_eq (mk_partner_mem U x) (Sym2.mem_mk_left _ _)]

end ChordDiagram

namespace Jacobi

open StrandChord ChordDiagram TangleDiagram

/-- Sorting by laps a list in which every two entries are related gives a list in which every
entry comes before the entries of a later lap and is related to the later entries of its own
lap. -/
theorem pairwise_lapSort_of_pairwise {α : Type*} {n : ℕ} {r : α → α → Prop} (f : α → Fin n)
    {l : List α} (h : l.Pairwise r) :
    (lapSort f l).Pairwise fun x y => f x < f y ∨ (f x = f y ∧ r x y) := by
  unfold lapSort
  rw [List.pairwise_flatMap]
  constructor
  · intro j _
    refine (h.filter _).imp_of_mem ?_
    intro x y hx hy hxy
    have h1 : f x = j := by simpa using (List.mem_filter.mp hx).2
    have h2 : f y = j := by simpa using (List.mem_filter.mp hy).2
    exact Or.inr ⟨h1.trans h2.symm, hxy⟩
  · refine (List.pairwise_lt_finRange n).imp ?_
    intro i j hij x hx y hy
    have h1 : f x = i := by simpa using (List.mem_filter.mp hx).2
    have h2 : f y = j := by simpa using (List.mem_filter.mp hy).2
    exact Or.inl (by rw [h1, h2]; exact hij)

/-- The elements of a finite type can be listed in the order of their values under a one-to-one
map to a linear order. -/
theorem exists_list_pairwise_lt {L K : Type*} [Fintype L] [LinearOrder K] (ψ : L → K)
    (hψ : Function.Injective ψ) :
    ∃ l : List L, l.Nodup ∧ (∀ x, x ∈ l) ∧ (l.map ψ).Pairwise (· < ·) := by
  let _ : LinearOrder L := LinearOrder.lift' ψ hψ
  refine ⟨Finset.univ.sort (· ≤ ·), Finset.sort_nodup _ _,
    fun x => (Finset.mem_sort _).mpr (Finset.mem_univ x), ?_⟩
  rw [List.pairwise_map]
  exact (Finset.sortedLT_sort _).pairwise

/-- The cable of the diagram of a pairing is the diagram of the same pairing with the legs sorted
by their laps. -/
theorem pairingTangle_cable {L : Type} [Fintype L] [DecidableEq L] {τ : L → L}
    (hτ : Function.Involutive τ) (hτ' : ∀ x, τ x ≠ x) (l : List L) (hnd : l.Nodup)
    (hmem : ∀ x, x ∈ l) {n : ℕ} (f : L → Fin n) :
    (pairingTangle τ hτ hτ' l hnd hmem).cable f =
      pairingTangle τ hτ hτ' (lapSort f l) ((lapSort_perm f l).nodup_iff.mpr hnd)
        fun x => (lapSort_perm f l).mem_iff.mpr (hmem x) := by
  refine mk_legs_congr _ (funext fun t => ?_) ..
  cases t
  rw [Function.update_self]
  exact reorder_of_perm _ (lapSort_perm f l)

variable (k : Type*) [CommRing k]

/-- The map `λ` sends the class of a chord set on a line to the class of the closed diagram of
its word. -/
theorem ofChordSpace_ofWords_lineWord {K : Type*} [LinearOrder K] {V : Finset (Sym2 K)}
    (hV : IsChordSet V) :
    ofChordSpace k (Space.ofWords k fun _ : Fin 1 => lineWord V) =
      TangleSpace.of k _
        (chordTangle (lineWord V) (count_eq_two_of_isCode hV.isCode_lineWord)) := by
  rw [Space.ofWords_of_isCode k hV.isCode_lineWord, ofChordSpace_of_mk]

/-- The closed diagram of the word of a chord set placed on a line is the diagram of the pairing
of its end points, listed in the order in which they are placed. -/
theorem of_chordTangle_lineWord_image {α : Type} [DecidableEq α] {K : Type*} [LinearOrder K]
    {U : Finset (Sym2 α)} (hU : IsChordSet U) {φ : α → K}
    (hφ : Set.InjOn φ (chordPoints U : Set α)) (l : List {x // x ∈ chordPoints U})
    (hnd : l.Nodup) (hmem : ∀ x, x ∈ l) (hsort : (l.map fun x => φ x.1).Pairwise (· < ·))
    (hcode : ∀ a ∈ lineWord (U.image (Sym2.map φ)),
      (lineWord (U.image (Sym2.map φ))).count a = 2) :
    TangleSpace.of k (fun _ : Unit => SiteKind.circle)
        (chordTangle (lineWord (U.image (Sym2.map φ))) hcode) =
      TangleSpace.of k _
        (pairingTangle (partner U) hU.partner_involutive hU.partner_ne l hnd hmem) := by
  obtain ⟨W, hW⟩ : ∃ W, W = (l.map Subtype.val).map (chordsAt U) := ⟨_, rfl⟩
  have h1 : lineWord (U.image (Sym2.map φ)) = firstPlaces W := by
    rw [hW]
    refine lineWord_image_of_sort hφ ?_ ?_
    · intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact y.2
    · refine sort_eq_of_pairwise_lt ?_ ?_
      · rw [List.map_map]
        exact hsort
      · intro z
        rw [List.mem_map, Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
          exact ⟨y.1, y.2, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, List.mem_map.mpr ⟨⟨x, hx⟩, hmem _, rfl⟩, rfl⟩
  have h2 : firstPlaces W = l.map fun x => W.idxOf (chordsAt U x.1) := by
    subst hW
    unfold firstPlaces
    rw [List.map_map, List.map_map]
    rfl
  have hc : ∀ x : {x // x ∈ chordPoints U},
      W.idxOf (chordsAt U (partner U x).1) = W.idxOf (chordsAt U x.1) := fun x => by
    rw [hU.chordsAt_partner]
  have hv : ∀ a ∈ l.map fun x : {x // x ∈ chordPoints U} => W.idxOf (chordsAt U x.1),
      (l.map fun x : {x // x ∈ chordPoints U} => W.idxOf (chordsAt U x.1)).count a = 2 := by
    rw [← h2, ← h1]
    exact hcode
  rw [chordTangle_eq_of_eq (h1.trans h2) hcode hv]
  exact TangleSpace.of_iso (pairingTangle_iso_chordTangle _ _ l hnd hmem _ hc hv)

/-- The closed curve of the rotation of the strands runs through every strand. -/
theorem mem_iterate_finRotate_inv (m : ℕ) (s : Fin (m + 1)) :
    s ∈ List.iterate (⇑(finRotate (m + 1))⁻¹) 0 (Fintype.card (Fin (m + 1))) := by
  refine Equiv.Perm.mem_iterate_of_sameCycle (fun x => ?_) s
  rw [Equiv.Perm.sameCycle_inv]
  rcases m with _ | m
  · have hx : x = 0 := Fin.ext (by have := x.isLt; omega)
    rw [hx]
  · have hsupp : ∀ y : Fin (m + 2), finRotate (m + 2) y ≠ y := fun y =>
      Equiv.Perm.mem_support.mp (by rw [support_finRotate]; exact Finset.mem_univ y)
    exact isCycle_finRotate.sameCycle (hsupp 0) (hsupp x)

/-- **Cabling of a chord diagram on one strand.** Let `D` be a chord diagram on one strand. The
closed diagram of its closure is the diagram of the pairing of its end points, listed along the
strand; and the closed diagram of the closure, along the rotation of the strands, of the sum of
the liftings of `D` to `m + 1` parallel strands is the sum, over all maps `f` from the end points
to the laps `0, …, m`, of the diagrams of the same pairing with the end points listed lap after
lap. -/
theorem exists_ofChordSpace_closurePerm_pull_of (m : ℕ) (D : StrandChord.Diagram (Fin 1)) :
    ∃ (l₀ : List {x // x ∈ chordPoints D.chords}) (hnd : l₀.Nodup) (hmem : ∀ x, x ∈ l₀),
      ofChordSpace k (ChordAlgebra.closure k [0] (ChordAlgebra.of k (Fin 1) D)) =
        TangleSpace.of k _ (pairingTangle (partner D.chords) D.isChordSet_chords.partner_involutive
          D.isChordSet_chords.partner_ne l₀ hnd hmem) ∧
      ofChordSpace k (ChordAlgebra.closurePerm k (finRotate (m + 1)) 0
          (ChordAlgebra.pull k (fun _ : Fin (m + 1) => some (0 : Fin 1))
            (ChordAlgebra.of k (Fin 1) D))) =
        ∑ f : {x // x ∈ chordPoints D.chords} → Fin (m + 1),
          TangleSpace.of k _ (pairingTangle (partner D.chords)
            D.isChordSet_chords.partner_involutive D.isChordSet_chords.partner_ne
            (lapSort f l₀) ((lapSort_perm f l₀).nodup_iff.mpr hnd)
            fun x => (lapSort_perm f l₀).mem_iff.mpr (hmem x)) := by
  have hT := D.isValid_chords
  have hU := D.isChordSet_chords
  have ho0 : ∀ s : Fin 1, s ∈ ([0] : List (Fin 1)) := fun s => by
    rw [Subsingleton.elim s 0]
    exact List.mem_singleton_self _
  have hinj0 := walkKey_injective ho0
  obtain ⟨l₀, hnd, hmem, hsort⟩ := exists_list_pairwise_lt
    (fun x : {x // x ∈ chordPoints D.chords} => walkKey ([0] : List (Fin 1)) x.1)
    (hinj0.comp Subtype.val_injective)
  refine ⟨l₀, hnd, hmem, ?_, ?_⟩
  · rw [ChordAlgebra.closure_of_eq_ofWords k ho0 D]
    exact (ofChordSpace_ofWords_lineWord k (isChordSet_image_walkKey ho0 hT)).trans
      (of_chordTangle_lineWord_image k hU hinj0.injOn l₀ hnd hmem hsort _)
  · unfold ChordAlgebra.closurePerm
    obtain ⟨o, hodef⟩ : ∃ o, o = List.iterate (⇑(finRotate (m + 1))⁻¹) 0
        (Fintype.card (Fin (m + 1))) := ⟨_, rfl⟩
    have ho : ∀ s, s ∈ o := fun s => hodef ▸ mem_iterate_finRotate_inv m s
    have hndo : o.Nodup := by
      rw [hodef]
      exact Equiv.Perm.nodup_iterate_of_mem (mem_iterate_finRotate_inv m)
    have hlen : o.length = m + 1 := by
      rw [hodef, List.length_iterate, Fintype.card_fin]
    rw [← hodef, ChordAlgebra.pull_of, map_multiset_sum, map_multiset_sum, Multiset.map_map,
      Multiset.map_map,
      Diagram.sum_map_lifts (fun _ : Fin (m + 1) => some (0 : Fin 1)) D,
      Diagram.sum_rawLifts_const (0 : Fin 1) hT]
    let lap : Fin (m + 1) ≃ Fin (m + 1) :=
      (hndo.getEquivOfForallMemList o ho).symm.trans (finCongr hlen)
    have hlap : ∀ j, ((lap j : Fin (m + 1)) : ℕ) = o.idxOf j := fun j => rfl
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) lap) _ _ fun g => ?_
    have hSg := Diagram.image_cablePoint_mem_rawLifts (κ := Fin (m + 1)) (0 : Fin 1) D.chords g
    have hvalid := Diagram.isValid_of_mem_rawLifts _ hT hSg
    have hinjg : Function.Injective (walkKey o ∘ Diagram.cablePoint D.chords g) :=
      (walkKey_injective ho).comp (Diagram.cablePoint_injective D.chords g)
    have himg : (D.chords.image (Sym2.map (Diagram.cablePoint D.chords g))).image
        (Sym2.map (walkKey o)) =
        D.chords.image (Sym2.map (walkKey o ∘ Diagram.cablePoint D.chords g)) := by
      rw [Finset.image_image, Sym2.map_comp]
    have hsortg : ((lapSort (fun x => lap (g x)) l₀).map fun x =>
        (walkKey o ∘ Diagram.cablePoint D.chords g) x.1).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine (pairwise_lapSort_of_pairwise (fun x => lap (g x))
        (List.pairwise_map.mp hsort)).imp ?_
      intro x y h
      show walkKey o (Diagram.cablePoint D.chords g x.1) <
        walkKey o (Diagram.cablePoint D.chords g y.1)
      rw [walkKey_lt_walkKey, Diagram.cablePoint_fst D.chords g x.2,
        Diagram.cablePoint_fst D.chords g y.2]
      rcases h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨congrArg Fin.val h1, ?_⟩
        rw [walkKey_lt_walkKey] at h2
        rcases h2 with h2 | ⟨-, h2⟩
        · rw [Subsingleton.elim x.1.1 y.1.1] at h2
          exact absurd h2 (lt_irrefl _)
        · exact h2
    show ofChordSpace k (ChordAlgebra.closure k o (ChordAlgebra.of k (Fin (m + 1))
      (Diagram.ofRaw (D.chords.image (Sym2.map (Diagram.cablePoint D.chords g)))))) = _
    rw [ChordAlgebra.closure_of_eq_ofWords k ho, Diagram.closureWord_ofRaw ho hvalid,
      ofChordSpace_ofWords_lineWord k (isChordSet_image_walkKey ho hvalid)]
    have hcode : ∀ a ∈ lineWord (D.chords.image
        (Sym2.map (walkKey o ∘ Diagram.cablePoint D.chords g))),
        (lineWord (D.chords.image
          (Sym2.map (walkKey o ∘ Diagram.cablePoint D.chords g)))).count a = 2 := by
      rw [← himg]
      exact count_eq_two_of_isCode (isChordSet_image_walkKey ho hvalid).isCode_lineWord
    rw [chordTangle_eq_of_eq (congrArg lineWord himg) _ hcode]
    exact of_chordTangle_lineWord_image k hU hinjg.injOn _ _ _ hsortg hcode

/-- **Cabling of chord diagrams on one strand and cabling of Jacobi diagrams.** For `x` in the
algebra of chord diagrams on one strand, the closed diagrams of the closure, along the rotation
of the strands, of the lifting of `x` to `m + 1` parallel strands are the image under the cabling
operation `ψ^(m + 1)` of the closed diagrams of the closure of `x`. -/
theorem ofChordSpace_closurePerm_pull_eq_cabling (m : ℕ) (x : ChordAlgebra k (Fin 1)) :
    ofChordSpace k (ChordAlgebra.closurePerm k (finRotate (m + 1)) 0
        (ChordAlgebra.pull k (fun _ : Fin (m + 1) => some (0 : Fin 1)) x)) =
      cabling k (m + 1) (ofChordSpace k (ChordAlgebra.closure k [0] x)) := by
  have key : ofChordSpace k ∘ₗ ChordAlgebra.closurePerm k (finRotate (m + 1)) 0 ∘ₗ
      (ChordAlgebra.pull k (fun _ : Fin (m + 1) => some (0 : Fin 1))).toLinearMap =
      cabling k (m + 1) ∘ₗ ofChordSpace k ∘ₗ ChordAlgebra.closure k [0] := by
    refine LinearMap.ext_on (ChordAlgebra.span_range_of (R := k) (ι := Fin 1)) ?_
    rintro _ ⟨D, rfl⟩
    obtain ⟨l₀, hnd, hmem, h1, h2⟩ := exists_ofChordSpace_closurePerm_pull_of k m D
    show ofChordSpace k (ChordAlgebra.closurePerm k (finRotate (m + 1)) 0
        (ChordAlgebra.pull k (fun _ : Fin (m + 1) => some (0 : Fin 1))
          (ChordAlgebra.of k (Fin 1) D))) =
      cabling k (m + 1)
        (ofChordSpace k (ChordAlgebra.closure k [0] (ChordAlgebra.of k (Fin 1) D)))
    rw [h1, h2, cabling_of]
    exact Finset.sum_congr rfl fun f _ => congrArg _ (pairingTangle_cable _ _ l₀ hnd hmem f).symm
  exact LinearMap.congr_fun key x

/-- **Cabling of formal sums of chord diagrams on one strand, term by term.** The closed diagrams
of the closure, along the rotation of the strands, of the term of degree `d` of the lifting of a
formal sum `x` to `m + 1` parallel strands are the image under the cabling operation `ψ^(m + 1)`
of the closed diagrams of the closure of the term of degree `d` of `x`. -/
theorem ofChordSpace_closurePerm_pull (x : CompletedChordAlgebra k (Fin 1)) (m d : ℕ) :
    ofChordSpace k (ChordAlgebra.closurePerm k (finRotate (m + 1)) 0
        (GradedCompletion.component (ChordAlgebra.degreePart k (Fin (m + 1))) d
          (CompletedChordAlgebra.pull k (fun _ : Fin (m + 1) => some (0 : Fin 1)) x))) =
      cabling k (m + 1) (ofChordSpace k (ChordAlgebra.closure k [0]
        (GradedCompletion.component (ChordAlgebra.degreePart k (Fin 1)) d x))) := by
  rw [CompletedChordAlgebra.pull, GradedCompletion.component_map]
  exact ofChordSpace_closurePerm_pull_eq_cabling k m _

end Jacobi

end
