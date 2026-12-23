/-
Smoothing all the chords of a chord diagram: whether one circle is left does not depend on the
Gauss word.
-/
import Canon.Lemmas.ChordDiagram.Code
import Canon.Lemmas.Jacobi.ConwayState
import Canon.Lemmas.Perm.CycleEmbedding

/-!
# Smoothing the chords of a rotated and renamed Gauss word

Smoothing all the chords of a chord diagram on one circle leaves a number of circles, the cycles
of the permutation `Jacobi.smoothingPerm` of the places of a Gauss word of the diagram. Two Gauss
words of one diagram differ by a rotation and an injective renaming of the letters. The rotation
is a bijection of the places that commutes with the cyclic successor and keeps the pairs of
places with equal letters, so it carries the one permutation to the other.

## Main results

* `Jacobi.forall_sameCycle_smoothingPerm_iff_of_bijective`: a bijection of the places of two
  Gauss words that commutes with the cyclic successor and keeps the pairs of places with equal
  letters carries the cycles of the smoothing of the one word to those of the other.
* `Jacobi.forall_sameCycle_smoothingPerm_rotate_map`: rotating a Gauss word and renaming its
  letters injectively does not change whether the smoothing has one cycle.
* `Jacobi.forall_sameCycle_smoothingPerm_iff_of_mk_eq`: whether smoothing all chords leaves one
  circle depends only on the chord diagram.
-/

namespace Jacobi

/-- The cyclic permutation of the places `0, …, n - 1` carries the place `i` to the place
`i + 1` modulo `n`. -/
private theorem formPerm_finRange_val (n : ℕ) (i : Fin n) :
    ((List.finRange n).formPerm i).val = (i.val + 1) % n := by
  have h := List.formPerm_apply_getElem (List.finRange n) (List.nodup_finRange _) i.val
    (by rw [List.length_finRange]; exact i.isLt)
  simp only [List.getElem_finRange, List.length_finRange] at h
  have hc : ∀ (p : (List.finRange n).length = n) q, Fin.cast p ⟨i.val, q⟩ = i :=
    fun _ _ => Fin.ext rfl
  rw [hc] at h
  rw [h]
  rfl

/-- A bijection from the places of a Gauss word `u'` to the places of a Gauss word `u` that
commutes with the cyclic successor of the places and carries the pairs of places with equal
letters to such pairs carries the smoothing of `u'` to the smoothing of `u`: the one has a
single cycle exactly when the other has. -/
theorem forall_sameCycle_smoothingPerm_iff_of_bijective {u u' : List ℕ}
    (hu : ∀ a ∈ u, u.count a = 2) (hu' : ∀ a ∈ u', u'.count a = 2)
    (g : Fin u'.length → Fin u.length) (hg : Function.Bijective g)
    (hrot : ∀ j, (List.finRange u.length).formPerm (g j) =
      g ((List.finRange u'.length).formPerm j))
    (hlet : ∀ i j, u.get (g i) = u.get (g j) ↔ u'.get i = u'.get j) :
    (∀ x y, (smoothingPerm u hu).SameCycle x y) ↔
      ∀ x y, (smoothingPerm u' hu').SameCycle x y := by
  have hcp : ∀ j, chordPartner u (g j) = g (chordPartner u' j) := fun j =>
    (chordPartner_spec hu _ _).2 ⟨fun h => chordPartner_ne hu' j (hg.1 h),
      (hlet _ _).2 ((chordPartner_spec hu' j _).1 rfl).2⟩
  have hinv : ∀ j, ((List.finRange u.length).formPerm)⁻¹ (g j) =
      g (((List.finRange u'.length).formPerm)⁻¹ j) := fun j => by
    rw [Equiv.Perm.inv_eq_iff_eq, hrot]
    simp
  have hconj : ∀ j, smoothingPerm u hu (g j) = g (smoothingPerm u' hu' j) := fun j => by
    change ((List.finRange u.length).formPerm)⁻¹ (chordPartner u (g j)) =
      g (((List.finRange u'.length).formPerm)⁻¹ (chordPartner u' j))
    rw [hcp, hinv]
  constructor
  · intro h x y
    exact (Equiv.Perm.sameCycle_iff_of_embedding hconj hg.1 x y).1 (h _ _)
  · intro h x y
    obtain ⟨a, rfl⟩ := hg.2 x
    obtain ⟨b, rfl⟩ := hg.2 y
    exact (Equiv.Perm.sameCycle_iff_of_embedding hconj hg.1 a b).2 (h _ _)

/-- Rotating a Gauss word and renaming its letters by a map that is injective on them does not
change whether the smoothing of all its chords has a single cycle. -/
theorem forall_sameCycle_smoothingPerm_rotate_map {u : List ℕ} (hu : ∀ a ∈ u, u.count a = 2)
    (r : ℕ) (f : ℕ → ℕ) (hf : ∀ a ∈ u, ∀ b ∈ u, f a = f b → a = b)
    (hu' : ∀ a ∈ (u.rotate r).map f, ((u.rotate r).map f).count a = 2) :
    (∀ x y, (smoothingPerm u hu).SameCycle x y) ↔
      ∀ x y, (smoothingPerm ((u.rotate r).map f) hu').SameCycle x y := by
  have hlen : ((u.rotate r).map f).length = u.length := by
    rw [List.length_map, List.length_rotate]
  have hpos : ∀ j : Fin ((u.rotate r).map f).length, 0 < u.length := fun j => by
    have := j.isLt
    omega
  -- the place of the rotated word that comes from the place `j + r` of the word
  let g : Fin ((u.rotate r).map f).length → Fin u.length := fun j =>
    ⟨(j.val + r) % u.length, Nat.mod_lt _ (hpos j)⟩
  have hginj : Function.Injective g := by
    intro a b hab
    have h1 : (a.val + r) % u.length = (b.val + r) % u.length := congrArg Fin.val hab
    have h2 : a.val ≡ b.val [MOD u.length] := Nat.ModEq.add_right_cancel' r h1
    exact Fin.ext (h2.eq_of_lt_of_lt (hlen ▸ a.isLt) (hlen ▸ b.isLt))
  have hg : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨hginj, by simp⟩
  have hget : ∀ j, ((u.rotate r).map f).get j = f (u.get (g j)) := fun j => by
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_rotate, g]
  refine forall_sameCycle_smoothingPerm_iff_of_bijective hu hu' g hg (fun j => ?_) fun i j => ?_
  · apply Fin.ext
    rw [formPerm_finRange_val]
    change ((j.val + r) % u.length + 1) % u.length =
      (((List.finRange ((u.rotate r).map f).length).formPerm j).val + r) % u.length
    have e : (j.val + 1) % ((u.rotate r).map f).length = (j.val + 1) % u.length :=
      congrArg (fun n => (j.val + 1) % n) hlen
    rw [formPerm_finRange_val, e, Nat.mod_add_mod, Nat.mod_add_mod, add_right_comm]
  · rw [hget, hget]
    exact ⟨fun h => congrArg f h, fun h => hf _ (List.get_mem _ _) _ (List.get_mem _ _) h⟩

/-- **Smoothing all chords depends only on the chord diagram.**  For two Gauss words of the same
chord diagram on one circle, the smoothing of all the chords of the one word has a single cycle
exactly when that of the other word has: the words differ by a rotation and an injective
renaming of the letters. -/
theorem forall_sameCycle_smoothingPerm_iff_of_mk_eq {w w' : Fin 1 → List ℕ}
    (hw : ChordDiagram.IsCode w) (hw' : ChordDiagram.IsCode w')
    (h : ChordDiagram.OnCircles.mk w hw = ChordDiagram.OnCircles.mk w' hw') :
    (∀ x y, (smoothingPerm (w 0) (count_eq_two_of_isCode hw)).SameCycle x y) ↔
      ∀ x y, (smoothingPerm (w' 0) (count_eq_two_of_isCode hw')).SameCycle x y := by
  obtain ⟨r, f, hf, hw'eq⟩ := (ChordDiagram.OnCircles.mk_eq_mk_iff hw hw').1 h.symm
  have key : ∀ (v : List ℕ) (hv : ∀ a ∈ v, v.count a = 2),
      v = ((w 0).rotate (r 0)).map f →
        ((∀ x y, (smoothingPerm (w 0) (count_eq_two_of_isCode hw)).SameCycle x y) ↔
          ∀ x y, (smoothingPerm v hv).SameCycle x y) := by
    rintro v hv rfl
    exact forall_sameCycle_smoothingPerm_rotate_map _ (r 0) f
      (fun a ha b hb =>
        hf a (ChordDiagram.mem_flat.2 ⟨0, ha⟩) b (ChordDiagram.mem_flat.2 ⟨0, hb⟩)) hv
  exact key (w' 0) _ (hw'eq 0)

end Jacobi
