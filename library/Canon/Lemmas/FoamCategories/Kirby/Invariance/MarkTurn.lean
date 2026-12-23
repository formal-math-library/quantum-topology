/-
Markings that differ by one step of a mark.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkedAgreement
import Canon.Lemmas.FoamCategories.Kirby.Windows.LevelShare
import Canon.Lemmas.FoamCategories.Kirby.Windows.StaticDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.RunExists
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnEnds

/-!
# A mark moved by one segment

The mark of one component moves along its first segment: its way is turned by one, those of the
other components stay.

## Main definitions

* `FoamCat.TangleMarking.IsMarkTurn`: the relation.

## Main results

* `FoamCat.TangleMarking.colourTower_eq_state`: cables of colours as configurations.
* `FoamCat.TangleMarking.IsMarkTurn.levelShift_eq`: the shifts of the turned marking.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}

/-- `M'` is `M` with the mark of the component `c` moved along its first segment. -/
structure IsMarkTurn (M M' : TangleMarking T) (c : Fin r) : Prop where
  /-- The way of `c` is turned by one. -/
  path_eq : M'.path c = (M.path c).tail ++ (M.path c).take 1
  /-- The other ways stay. -/
  path_other : ∀ i, i ≠ c → M'.path i = M.path i

/-- **The cable of colours is a configuration** of straight points. -/
theorem colourTower_eq_state (M : TangleMarking T) (t : Fin r → ℤ) (m : Fin r → ℕ) :
    M.colourTower t m = stateTower T.layers (cableBase m) (segmentBase T.layers m)
      (configPieces u T.layers (cableBase m) (segmentBase T.layers m) fun _ => [])
      (M.levelShift fun i => -t i) ∧
    IsConfig u T.layers (cableBase m) (segmentBase T.layers m) fun _ => [] := by
  have hbase : ∀ (i : Fin r) {x : ℕ} (hx : x < (M.path i).length),
      segmentBase T.layers m (M.path i)[x] = m i := fun i x hx => by
    obtain ⟨σ, hσ, hc⟩ := (M.isCircuit i).1.2.2.1 _ (List.getElem_mem hx)
    simp [segmentBase, hσ, hc, cableBase]
  have h : IsConfig u T.layers (cableBase m) (segmentBase T.layers m) fun _ => [] :=
    M.isConfig_of_path rfl (fun s σ hσ hn => by simp [segmentBase, hσ, hn, cableBase])
      (fun _ _ _ _ => rfl) fun i x y hx hy _ =>
        ⟨trivial, (hbase i hx).trans (hbase i hy).symm, rfl⟩
  exact ⟨(M.colourTower_eq t m).trans (h.levelTower_eq (a := 0) (fun _ => Or.inl rfl) _), h⟩

namespace IsMarkTurn

variable {M M' : TangleMarking T} {c : Fin r} (h : IsMarkTurn M M' c)

include h

/-- The turned way has the same length. -/
theorem length_path : (M'.path c).length = (M.path c).length := by
  have := M.one_lt_length_path c
  rw [h.path_eq, List.length_append, List.length_tail, List.length_take]
  omega

/-- The segments of the turned way are the next ones. -/
theorem getD_path {x : ℕ} (hx : x < (M.path c).length) :
    (M'.path c).getD x (0, 0) = (M.path c).getD ((x + 1) % (M.path c).length) (0, 0) := by
  have := M.one_lt_length_path c
  rw [h.path_eq]
  rcases Nat.lt_or_ge (x + 1) (M.path c).length with hl | hl
  · rw [Nat.mod_eq_of_lt hl, List.getD, List.getElem?_append_left (by simp; omega), List.getD,
      List.getElem?_tail]
  · obtain rfl : x = (M.path c).length - 1 := by omega
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self, List.getD,
      List.getElem?_append_right (by simp), List.length_tail, Nat.sub_self, List.getD,
      List.getElem?_take_of_lt Nat.one_pos]

/-- **The points of the turned way** are the next ones. -/
theorem pathPoint_eq (x : ℕ) : M'.pathPoint c x = M.pathPoint c (x + 1) := by
  have := M.one_lt_length_path c
  simp only [pathPoint, h.length_path, h.getD_path (Nat.mod_lt x (by omega)),
    Nat.mod_add_mod]

/-- The points of the other ways stay. -/
theorem pathPoint_other {i : Fin r} (hi : i ≠ c) (x : ℕ) : M'.pathPoint i x = M.pathPoint i x := by
  simp only [pathPoint, h.path_other i hi]

/-- The new mark is the next point of the old way. -/
theorem point_eq : M'.point c = M.pathPoint c 1 := by
  rw [← M'.pathPoint_zero, h.pathPoint_eq]

/-- The marks of the other components stay. -/
theorem point_other {i : Fin r} (hi : i ≠ c) : M'.point i = M.point i := by
  rw [← M'.pathPoint_zero, h.pathPoint_other hi, M.pathPoint_zero]

/-- **The segment of the step**, from the old mark to the new one. -/
theorem exists_segment : ∃ (t : ℕ) (σ : Segment r) (l : TangleLayer r),
    T.layers[M.stepLevel c 0]? = some l ∧
    (layerSegments l (M.stepLevel c 0))[t]? = some σ ∧
    (M.path c).getD 0 (0, 0) = (M.stepLevel c 0, t) ∧ σ.strand.1 = some c ∧
    σ.tail = M.point c ∧ σ.head = M'.point c ∧
    ((M.point c).1 = M.stepLevel c 0 ∨ (M.point c).1 = M.stepLevel c 0 + 1) ∧
    ((M'.point c).1 = M.stepLevel c 0 ∨ (M'.point c).1 = M.stepLevel c 0 + 1) := by
  have hL := M.one_lt_length_path c
  obtain ⟨σ, hσ, hc, ht, hh⟩ := M.exists_pathSegment c (show 0 < (M.path c).length by omega)
  obtain ⟨l, hl, hs⟩ := segmentAt_eq_some.1 hσ
  rw [M.pathPoint_zero] at ht
  rw [← h.point_eq] at hh
  have e : M.stepLevel c 0 = (M.path c)[0].1 := M.stepLevel_eq (by omega)
  have side : ∀ Q, σ.tail = Q ∨ σ.head = Q →
      Q.1 = (M.path c)[0].1 ∨ Q.1 = (M.path c)[0].1 + 1 := fun Q hQ => by
    rcases ((isEnd_layerSegments hs).1 Q).1 hQ with ⟨e₁, -⟩ | ⟨e₁, -⟩
    exacts [Or.inl e₁, Or.inr e₁]
  refine ⟨(M.path c)[0].2, σ, l, ?_, ?_, ?_, hc, ht, hh, e ▸ side _ (Or.inl ht),
    e ▸ side _ (Or.inr hh)⟩ <;> rw [e]
  exacts [hl, hs,
    by simp [List.getD, List.getElem?_eq_getElem (show 0 < (M.path c).length by omega)]]

/-- **The shifts of the turned marking**: that at the mark of `c` is at the next point. -/
theorem levelShift_eq (f : Fin r → ℤ) (J : ℕ) :
    M'.levelShift f J = M.levelShift f J - (if (M.point c).1 = J then f c else 0) +
      if (M'.point c).1 = J then f c else 0 := by
  simp only [levelShift]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    Finset.sum_congr rfl fun i hi => show (if (M'.point i).1 = J then f i else 0) =
      if (M.point i).1 = J then f i else 0 by rw [h.point_other (Finset.ne_of_mem_erase hi)]]
  ring

/-- Outside the two levels of the step the shifts agree, and so do their sums at the two. -/
theorem levelShift_window (f : Fin r → ℤ) :
    (∀ J, J ≠ M.stepLevel c 0 → J ≠ M.stepLevel c 0 + 1 →
      M.levelShift f J = M'.levelShift f J) ∧
    M.levelShift f (M.stepLevel c 0) + M.levelShift f (M.stepLevel c 0 + 1) =
      M'.levelShift f (M.stepLevel c 0) + M'.levelShift f (M.stepLevel c 0 + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h₀, h₁⟩ := h.exists_segment
  refine ⟨fun J hJ hJ' => ?_, ?_⟩
  · rw [h.levelShift_eq, if_neg (by omega), if_neg (by omega)]
    ring
  · rw [h.levelShift_eq, h.levelShift_eq]
    rcases h₀ with e | e <;> rcases h₁ with e' | e' <;> simp [e, e']

end IsMarkTurn

end TangleMarking

end FoamCat

end
