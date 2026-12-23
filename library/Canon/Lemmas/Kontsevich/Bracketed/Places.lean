import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Interchange
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.WordDrawing
import Canon.Lemmas.Kontsevich.Bracketed.DiagramIntegral
import Canon.Lemmas.Tangle.Closure.Existence
import Canon.Lemmas.Tangle.StringLinkGaps
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The places of the strings in a diagram of a string link

In a diagram of a string link every string begins on the top line and ends on the bottom line, at
the place of its end points, counted from the left, and is directed downwards there.

## Main results

* `FurtherNotions.BracketedIntegral.head?_walk_eq_and_getLast?_walk_eq`: the places.
* `FurtherNotions.BracketedIntegral.isUp_eq_false`: the directions.
* `FurtherNotions.BracketedIntegral.IsStringLinkDiagram.exists_draws`: a diagram of a string link is the
  picture of a string link over the same points.
-/

noncomputable section

namespace FurtherNotions.BracketedIntegral

open FiniteTypeFoundations TangleB Set
open Kontsevich (Level)

variable {m : ℕ} {p : Fin m → ℝ} {T : TangleB m 0}

/-- The place of a number among different numbers. -/
theorem ncard_setOf_lt (hp : Function.Injective p) (k : Fin m) :
    {j | p j < p k}.ncard = ((Tuple.sort p).symm k : ℕ) := by
  have hs : StrictMono (p ∘ Tuple.sort p) :=
    (Tuple.monotone_sort p).strictMono_of_injective (hp.comp (Tuple.sort p).injective)
  have h : {j | p j < p k} = Tuple.sort p '' Iio ((Tuple.sort p).symm k) := by
    ext j
    rw [Equiv.image_eq_preimage_symm]
    have := hs.lt_iff_lt (a := (Tuple.sort p).symm j) (b := (Tuple.sort p).symm k)
    simpa using this
  rw [h, ncard_image_of_injective _ (Tuple.sort p).injective, ncard_eq_toFinset_card']
  simp

/-- On both faces a string link has the word `+ ⋯ +`. -/
theorem faceWord_eq_replicate (hT : T.IsStringLink p) (top : Bool) :
    T.faceWord top = List.replicate m true := by
  have hend : ∀ i c, T.IsTopEnd (i, c) ↔ c = false := fun i c => by
    cases c <;> simp [IsTopEnd, TangleB.endPoint, (hT.2 i).1, (hT.2 i).2, T.height_pos.ne]
  have hs : StrictMono (p ∘ Tuple.sort p) :=
    (Tuple.monotone_sort p).strictMono_of_injective
      (hT.point_injective.comp (Tuple.sort p).injective)
  rw [T.faceWord_eq_map top (L := (List.finRange m).map fun i => (Tuple.sort p i, !top)) ?_ ?_]
  · rw [List.map_map, List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    cases top <;> simp [endSign, hend]
  · rintro ⟨i, c⟩
    rw [hend, List.mem_map]
    constructor
    · rintro ⟨j, -, h⟩
      cases c <;> cases top <;> simp_all
    · intro h
      refine ⟨(Tuple.sort p).symm i, List.mem_finRange _, ?_⟩
      cases c <;> cases top <;> simp_all
  · refine List.pairwise_map.mpr ((List.pairwise_lt_finRange m).imp fun {i j} h => ?_)
    have := hs h
    cases top <;> simpa [TangleB.endPoint, (hT.2 _).1, (hT.2 _).2] using this

/-- The place of an end point on its face. -/
theorem place_end (hT : T.IsStringLink p) (k : Fin m) {e : ℝ} (he : e = 0 ∨ e = 1) :
    DrawnTangle.place T (.inl k) e = ((Tuple.sort p).symm k : ℕ) := by
  have he' : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  obtain ⟨y, hy, h⟩ : ∃ y, (y = T.height ∧ e = 0 ∨ y = 0 ∧ e = 1) ∧
      ∀ j, T.arc j e = (p j, 0, y) := by
    rcases he with rfl | rfl
    · exact ⟨_, Or.inl ⟨rfl, rfl⟩, fun j => (hT.2 j).1⟩
    · exact ⟨_, Or.inr ⟨rfl, rfl⟩, fun j => (hT.2 j).2⟩
  have hset : {q ∈ T.carrier | q.2.2 = (T.arc k e).2.2 ∧ q.1 < (T.arc k e).1} =
      (fun j => T.arc j e) '' {j | p j < p k} := by
    rw [carrier_eq_image_jets]
    ext q
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hz, hx⟩
      rw [h] at hz hx
      obtain ⟨i, rfl⟩ := hT.exists_end hj (e := e) (hz.symm ▸ hy)
      exact ⟨i, by simpa [h] using hx, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨_, T.comp_mem_jets (.inl i) he', rfl⟩, by simp [h], by simpa [h] using hi⟩
  rw [DrawnTangle.place_eq_ncard_carrier, ← ncard_setOf_lt hT.point_injective]
  refine (congrArg ncard hset).trans (ncard_image_of_injective _ fun i j hij => ?_)
  exact (T.arc_injective i j e he' e he' hij).1

variable {D : QTangleDecomposition (Fin m)}

/-- On both lines all signs of a diagram of a string link are those of downward strands. -/
theorem signList_eq_replicate {e : Fin m ≃ Fin m ⊕ Fin 0} (hT : T.IsStringLink p)
    (hD : D.Draws e T) : Level.signList D.top = List.replicate m false ∧
      Level.signList D.bottom = List.replicate m false := by
  obtain ⟨z, hz⟩ := hD.exists_isCut
  obtain ⟨-, hb, ht⟩ := hz.isMorseWord
  have key : ∀ w, boundarySigns w = List.replicate m true →
      Level.signList w = List.replicate m false := fun w hw => by
    have := congrArg (List.map not) hw
    simpa [boundarySigns, Function.comp_def] using this
  exact ⟨key _ (ht.symm.trans (faceWord_eq_replicate hT true)),
    key _ (hb.symm.trans (faceWord_eq_replicate hT false))⟩

/-- A string link is directed downwards at the ends of its diagram. -/
theorem isUp_eq_false {e : Fin m ≃ Fin m ⊕ Fin 0} (hT : T.IsStringLink p) (hD : D.Draws e T)
    (side : Bool) (i : ℕ) : D.isUp (if side then 0 else D.levels.length, i) = false := by
  obtain ⟨ht, hb⟩ := signList_eq_replicate hT hD
  rw [D.isUp_boundary]
  have h : Level.signList (if side then D.top else D.bottom) = List.replicate m false := by
    cases side
    exacts [hb, ht]
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

/-- On the top and on the bottom line a string of the diagram has the place of its end point. -/
theorem eq_of_mem_walk {e : Fin m ≃ Fin m ⊕ Fin 0} (hT : T.IsStringLink p) (hD : D.Draws e T)
    {x k : Fin m} (hk : e x = .inl k) (side : Bool) {i : ℕ}
    (hi : (if side then 0 else D.levels.length, i) ∈ D.walk x) :
    i = ((Tuple.sort p).symm k : ℕ) := by
  obtain ⟨-, z, hz, hN, h0, htop, hbot, -, hcut⟩ := hD
  have hle : ∀ i j, i ≤ j → j ≤ D.levels.length → z j ≤ z i := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (hz j hj).le.trans (ih (Nat.le_of_succ_le hj))
  have hN0 := hle 0 _ (Nat.zero_le _) le_rfl
  cases side
  · obtain ⟨t, ht, htz, hti⟩ := (hcut (Fin.last _)).2 x i hi
    rw [hk] at ht htz hti
    rw [Fin.val_last] at htz hti
    obtain ⟨l, hl⟩ := hbot.exists_levelWord hN.le le_rfl (hN0.trans h0.le)
    rw [← place_end hT k (Or.inr rfl), ← hT.place_eq_of_bundle ⟨hN, hN0.trans_lt h0⟩
      (Or.inr ⟨rfl, rfl⟩) (by rwa [uIcc_of_ge hN.le]) ht htz, DrawnTangle.place_eq_ncard_carrier,
      htz]
    exact hti.symm
  · obtain ⟨t, ht, htz, hti⟩ := (hcut 0).2 x i hi
    rw [hk] at ht htz hti
    obtain ⟨l, hl⟩ := htop.exists_levelWord h0.le (hN.le.trans hN0) le_rfl
    rw [← place_end hT k (Or.inl rfl), ← hT.place_eq_of_bundle ⟨hN.trans_le hN0, h0⟩
      (Or.inl ⟨rfl, rfl⟩) (by rwa [uIcc_of_le h0.le]) ht htz, DrawnTangle.place_eq_ncard_carrier,
      htz]
    exact hti.symm

/-- **The places of the strings** in a diagram of a string link: every string begins and ends at the
place of its end points, counted from the left. -/
theorem head?_walk_eq_and_getLast?_walk_eq
    (hT : T.IsStringLink p) (hD : D.Draws (Equiv.sumEmpty (Fin m) (Fin 0)).symm T) (x : Fin m) :
    (D.walk x).head? = some (0, ((Tuple.sort p).symm x : ℕ)) ∧
      (D.walk x).getLast? = some (D.levels.length, ((Tuple.sort p).symm x : ℕ)) := by
  have hu := isUp_eq_false hT hD
  have hpl := fun side i => eq_of_mem_walk hT hD (x := x) (k := x) rfl side (i := i)
  have hc : D.closed x = false := hD.1 x
  constructor
  · have h := (D.walk_arc x hc).1
    obtain ⟨⟨j, i⟩, l, hl⟩ := List.exists_cons_of_ne_nil (D.walk_ne_nil x)
    rw [hl, List.headD_cons, QTangle.enters, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_iff, decide_eq_true_iff] at h
    rcases h with ⟨rfl, -⟩ | ⟨rfl, h⟩
    · rw [hl, List.head?_cons, ← hpl true i (by simp [hl])]
    · exact absurd (h.symm.trans (hu false i)) Bool.noConfusion
  · have h := (D.isOrbit_walk x).map_getLast.trans (if_neg (hc ▸ Bool.false_ne_true))
    have hm := List.getLast_mem (D.walk_ne_nil x)
    rw [List.getLast?_eq_some_getLast (D.walk_ne_nil x)]
    obtain ⟨⟨j, i⟩, hs⟩ : ∃ s, s = (D.walk x).getLast (D.walk_ne_nil x) := ⟨_, rfl⟩
    rw [← hs] at h hm ⊢
    have hj := (QTangle.mem_points.mp ((D.walk_nodup x).2 _ hm)).1
    rw [QTangle.next?] at h
    split_ifs at h with h1 h2 h2
    · obtain rfl : j = 0 := h2
      exact absurd (h1.symm.trans (hu true i)) Bool.noConfusion
    · obtain rfl : j = D.levels.length := le_antisymm hj (not_lt.mp h2)
      rw [← hpl false i hm]

/-- The brackets on the ends of a diagram of a string link have a letter for every string. -/
theorem length_unsigned_top {e : Fin m ≃ Fin m ⊕ Fin 0} (hT : T.IsStringLink p)
    (hD : D.Draws e T) : (Level.unsigned D.top).length = m := by
  rw [← QTangleDecomposition.length_signList, (signList_eq_replicate hT hD).1,
    List.length_replicate]

/-- A diagram of a string link is the picture of a string link over the same points. -/
theorem IsStringLinkDiagram.exists_draws {b : NonAssocWord Unit} {w : Fin m → ℤ}
    (hT : T.IsStringLink p) (hD : IsStringLinkDiagram b T w D) :
    ∃ S, S.IsStringLink p ∧ T.FixedEndIsotopic S ∧
      D.Draws (Equiv.sumEmpty (Fin m) (Fin 0)).symm S := by
  obtain ⟨-, -, -, S, hTS, h0, hS⟩ := hD
  obtain ⟨hw, hh, e, he⟩ := exists_perm_of_fixedEndIsotopic hTS
  refine ⟨S, ⟨hw.trans hT.1, fun i => ?_⟩, hTS, hS⟩
  have hi : e i = i := (S.arc_injective _ _ 0 (by simp) 0 (by simp)
    ((he i).1.trans (h0 i).symm)).1
  have h := he i
  rw [hi, (hT.2 i).1, (hT.2 i).2, ← hh] at h
  exact h

end FurtherNotions.BracketedIntegral
