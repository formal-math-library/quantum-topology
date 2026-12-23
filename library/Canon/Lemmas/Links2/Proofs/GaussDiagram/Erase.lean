/-
Taking crossings away from a signed Gauss word and deleting arrows of a Gauss diagram.
-/
import Canon.Lemmas.Links2.Proofs.Virtual.GaussDiagram
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.MoveSound

/-!
# Taking crossings away from a signed Gauss word

A valid signed word is the word of a Gauss diagram on one circle.  When the crossings of a list are
taken away from the word, `VolumeConjecture.Expansion.SignedWord.erase`, what is left is the word
of the Gauss diagram with these arrows deleted, and every diagram that arises by deleting them
differs from that one by a renumbering of its arrows.

## Main definition

* `Published2.Links.GaussDiagram.toLink`: the Gauss diagram of a signed word.

## Main results

* `Published2.Links.GaussDiagram.valid_erase`: the word that is left is valid.
* `Published2.Links.GaussDiagram.isDeletion_iff_of_isDeletion`: two results of deleting the same
  arrows differ by a renumbering.
* `Published2.Links.GaussDiagram.isDeletion_iff_erase`: the two notions agree.
-/

open VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord
open Published2.Links.Virtual (gaussDiagramEquiv isErasure_iff_isDeletion)

namespace Published2.Links.GaussDiagram

/-- If deleting the arrows in `S` leaves `B`, then it leaves `B'` exactly when `B'` is `B` with its
arrows renumbered. -/
theorem isDeletion_iff_of_isDeletion {A B B' : LinkGaussDiagram} {S : Finset (Fin A.m)}
    (h : A.IsDeletion S B) : A.IsDeletion S B' ↔ B.IsDeletion ∅ B' := by
  rw [← isErasure_iff_isDeletion] at h ⊢
  rw [← isErasure_iff_isDeletion]
  constructor
  · intro h'
    obtain ⟨-, σ, hs, hn⟩ := Canon.GaussDiagram.isIso_of_isErasure h' h
    exact ⟨h'.1.trans h.1.symm, σ.toEmbedding, fun a =>
      iff_of_true ⟨σ.symm a, σ.apply_symm_apply a⟩ (Finset.notMem_empty a), fun a => (hs a).symm,
      fun x => ⟨1, one_pos, hn x, fun j h0 h1 => by omega⟩⟩
  · rintro ⟨hc', e', hr', hs', hn'⟩
    obtain ⟨hc, e, hr, hs, hn⟩ := h
    refine ⟨hc'.trans hc, e'.trans e, fun a => ?_, fun a => (hs' a).trans (hs _), fun x => ?_⟩
    · rw [← hr a]
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨b, rfl⟩
        obtain ⟨c, rfl⟩ := (hr' b).2 (Finset.notMem_empty b)
        exact ⟨c, rfl⟩
    · obtain ⟨k, hk, hk', hj⟩ := hn (Prod.map e' id x)
      obtain ⟨i, hi, hi', hij⟩ := hn' x
      obtain rfl : i = 1 := by
        by_contra hne
        exact Finset.notMem_empty _ (hij 1 one_pos (by omega))
      exact ⟨k, hk, hk'.trans (congrArg (Prod.map e id) hi'), hj⟩

/-- Erasing arrows from equal diagrams. -/
theorem isErasure_of_eq {G G' H H' : Canon.GaussDiagram} (hG : G' = G) (hH : H' = H)
    {S : Finset (Fin G.numArrows)} {S' : Finset (Fin G'.numArrows)} (hS : HEq S' S)
    (h : G.IsErasure H S) : G'.IsErasure H' S' := by
  subst hG hH
  obtain rfl := eq_of_heq hS
  exact h

/-- The official Gauss diagram of a signed word: one arrow for each crossing, from the upper to the
lower visit, on one circle. -/
def toLink (W : SignedWord) : LinkGaussDiagram := gaussDiagramEquiv.symm W.gauss

variable {W : SignedWord}

/-- The word that is left when crossings are taken away from a valid word is valid. -/
theorem valid_erase (h : W.Valid) (cs : List ℕ) : (W.erase cs).Valid := by
  set ord := W.survivors cs with hord
  have hnd : ord.Nodup := List.nodup_range.filter _
  have hlt : ∀ c ∈ ord, c < W.size := fun c hc => List.mem_range.1 (List.mem_filter.1 hc).1
  show List.Perm ((W.word.filter fun x => ord.contains (x / 2)).map fun x =>
    2 * ord.idxOf (x / 2) + x % 2) (List.range (2 * (ord.map _).length))
  rw [List.length_map, List.perm_ext_iff_of_nodup _ List.nodup_range]
  · intro y
    simp only [List.mem_map, List.mem_filter, List.contains_iff_mem, h.mem_word_iff, List.mem_range]
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      have := List.idxOf_lt_length_iff.2 hx
      omega
    · intro hy
      have hy' : y / 2 < ord.length := by omega
      have hc := hlt _ (List.getElem_mem hy')
      refine ⟨2 * ord[y / 2] + y % 2, ⟨by omega, ?_⟩, ?_⟩
      · rw [show (2 * ord[y / 2] + y % 2) / 2 = ord[y / 2] by omega]
        exact List.getElem_mem hy'
      · rw [show (2 * ord[y / 2] + y % 2) / 2 = ord[y / 2] by omega, hnd.idxOf_getElem]
        omega
  · refine (h.nodup.filter _).map_on fun x hx y hy hxy => ?_
    simp only [List.mem_filter, List.contains_iff_mem] at hx hy
    have he := (List.idxOf_inj hx.2).1 (show ord.idxOf (x / 2) = ord.idxOf (y / 2) by omega)
    omega

/-- **Taking crossings away is deleting arrows.**  For every valid signed word `W`, every list `cs`
of numbers and every Gauss diagram `B`: deleting the arrows of the crossings in `cs` from the Gauss
diagram of `W` leaves `B` exactly when `B` is the Gauss diagram of the word `W` without the
crossings in `cs`, up to a renumbering of the arrows. -/
theorem isDeletion_iff_erase (h : W.Valid) (cs : List ℕ) {S : Finset (Fin (toLink W).m)}
    (hS : ∀ a, a ∈ S ↔ (a : ℕ) ∈ cs) {B : LinkGaussDiagram} :
    (toLink W).IsDeletion S B ↔ (toLink (W.erase cs)).IsDeletion ∅ B :=
  isDeletion_iff_of_isDeletion <| isErasure_iff_isDeletion.1 <|
    isErasure_of_eq (gaussDiagramEquiv.apply_symm_apply _) (gaussDiagramEquiv.apply_symm_apply _)
      HEq.rfl (exists_erasure_erase h (valid_erase h cs) hS)

end Published2.Links.GaussDiagram
