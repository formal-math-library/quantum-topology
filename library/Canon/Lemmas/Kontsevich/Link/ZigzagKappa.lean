/-
The class of a word of chords on a link picture in which an edge is replaced by a zigzag.
-/
import Canon.Lemmas.Kontsevich.Link.Kappa
import Canon.Lemmas.Kontsevich.Link.ZigzagPicture

/-!
# The class of a word with a zigzag on a link

When an edge `e₀` of a link picture is replaced by a zigzag of three edges, a word of chords
that consists of chords above the zigzag, chords among the three edges of the zigzag and chords
below it has, on the circle of the component of `e₀`, a Gauss word in which the feet of the
chords of the zigzag form one block; the other feet form the Gauss words of the outer chords on
the link picture without the zigzag.  Hence the class of the word is the connected sum, along
the circle of the component of `e₀`, of the class of the closed zigzag with its chords and the
class of the word of the outer chords.

* `Kontsevich.LinkInvariance.reducedSpace_of_wordDiagram`: the class of the diagram of a word
  from its Gauss words.
* `Kontsevich.LinkInvariance.zigFeet`, `Kontsevich.LinkInvariance.outerFeet`: the feet on an
  edge, with and without the zigzag.
* `Kontsevich.LinkInvariance.gaussWords_zigzag`: the block of the zigzag in the Gauss words.
* `Kontsevich.LinkInvariance.wordSign_smul_of_wordDiagram_zigzag`: the signed class of a word
  with a zigzag is the connected sum of the signed classes of the closed zigzag and of the outer
  word.
-/

open ChordDiagram StrandChord

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {c m k : ℕ}

variable {R : Type*} [CommRing R]

/-- The class of the diagram of a word of chords between the edges of a link is the class of
its Gauss words, which form a Gauss code. -/
theorem reducedSpace_of_wordDiagram (up : Fin c → Bool) (comp : Fin c → Fin k)
    (order : Fin k → List (Fin c)) (ho : ∀ e i, e ∈ order i ↔ comp e = i)
    (hnd : ∀ i, (order i).Nodup) (w : Fin m → Fin c × Fin c) (hw : ∀ j, (w j).1 ≠ (w j).2)
    {L : Fin k → List ℕ} (hL : ∀ i, ((order i).flatMap (edgeChords up w)).map Fin.val = L i) :
    IsCode L ∧ ReducedSpace.of R (wordDiagram up comp (fun e => (order (comp e)).idxOf e) w) =
      Space.toReduced R k (Space.ofWords R L) := by
  have hfun : endpointWords (fun j b => (comp (bif b then (w j).2 else (w j).1),
      footCoord up (fun e => (order (comp e)).idxOf e) m j
        (bif b then (w j).2 else (w j).1))) = L := by
    funext i
    rw [endpointWords_footCoord up comp order ho hnd w hw i, hL]
  have hcode : IsCode L := by
    rw [← hfun]
    exact isCode_endpointWords _
  refine ⟨hcode, ?_⟩
  rw [Space.ofWords_of_isCode R hcode, Space.toReduced_of]
  congr 1
  exact Subtype.ext (congrArg codes hfun)

section feet

variable (up : Fin c → Bool) (e₀ : Fin c) (u z v : List (Fin (c + 2) × Fin (c + 2)))

/-- The feet on the edge `x` of the curve with a zigzag of the chords of a word made of three
parts, in the order in which the curve meets them. -/
def zigFeet (x : Fin (c + 2)) : List ℕ :=
  dirList (zigUp up e₀ x) (feet x u 0 ++ feet x z u.length ++ feet x v (u.length + z.length))

/-- The feet on the edge `e` of the curve without the zigzag of the outer chords of a word made
of three parts, in the order in which the curve meets them; the chords keep their numbers in the
whole word. -/
def outerFeet (e : Fin c) : List ℕ :=
  dirList (up e) (feet e (u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) 0 ++
    feet e (v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) (u.length + z.length))

/-- The chords of a word with a zigzag on an edge of the curve with a zigzag. -/
theorem map_edgeChords_zigzag (x : Fin (c + 2)) :
    (edgeChords (zigUp up e₀) (u ++ z ++ v).get x).map Fin.val = zigFeet up e₀ u z v x := by
  have h := edgeChords_map (zigUp up e₀) (u ++ z ++ v) x 0
  simp only [Nat.add_zero] at h
  rw [feet_three] at h
  exact h

/-- The chords of the outer word on an edge of the curve without the zigzag, with the numbers
that they have in the whole word. -/
theorem map_edgeChords_outer (e : Fin c) :
    (edgeChords up ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get e).map
        (fun j => if j.val < u.length then j.val else j.val + z.length) =
      outerFeet up e₀ u z v e := by
  have h1 : (edgeChords up ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get
      e).map (fun j => if j.val < u.length then j.val else j.val + z.length) =
      (dirList (up e) (feet e ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
        0)).map (fun j => if j < u.length then j else j + z.length) := by
    rw [← edgeChords_map up ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) e 0,
      List.map_map]
    rfl
  have h2 := feet_outer_map e (u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
    (v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) z.length
  rw [List.length_map] at h2
  rw [h1, dirList_map, List.map_append, h2]
  rfl

variable {up e₀ u z v}

/-- On an edge away from the zigzag the feet of a word with a zigzag are the feet of its outer
word on the edge of the curve from which the edge comes. -/
theorem zigFeet_of_not_inZig (hz : ∀ q ∈ z, q.1 ≠ q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2)
    {x : Fin (c + 2)} (hx : ¬InZig e₀ x) :
    zigFeet up e₀ u z v x = outerFeet up e₀ u z v (zigCollapse e₀ x) := by
  have hup : zigUp up e₀ x = up (zigCollapse e₀ x) := by
    refine zigUp_of_ne up e₀ fun h => hx ?_
    unfold InZig
    omega
  have hzk : feet x z u.length = [] := by
    refine feet_eq_nil x z _ fun q hq => ?_
    obtain ⟨-, h1, h2⟩ := hz q hq
    rintro (rfl | rfl)
    · exact hx h1
    · exact hx h2
  have huk : ∀ (l : List (Fin (c + 2) × Fin (c + 2))) (off : ℕ),
      feet (zigCollapse e₀ x) (l.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) off =
        feet x l off := fun l off =>
    feet_map (zigCollapse e₀) x (zigCollapse e₀ x) l off fun q _ => by
      rw [zigCollapse_eq_iff_of_not_inZig e₀ hx, zigCollapse_eq_iff_of_not_inZig e₀ hx]
  unfold zigFeet outerFeet
  rw [hup, hzk, huk, huk, List.append_nil]

/-- The feet on the zigzag of a list of chords that meet it in the end edge number `t` only:
they lie on that edge, and they are the feet on `e₀` of the chords on the curve without the
zigzag. -/
theorem feet_of_forall_inZig (l : List (Fin (c + 2) × Fin (c + 2))) (t : ℕ)
    (hl : ∀ q ∈ l, ∀ x, (x = q.1 ∨ x = q.2) → InZig e₀ x → (x : ℕ) = t) :
    (∀ (T : Fin (c + 2)), InZig e₀ T → (T : ℕ) = t → ∀ off,
      feet e₀ (l.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) off = feet T l off) ∧
    ∀ (E : Fin (c + 2)), InZig e₀ E → (E : ℕ) ≠ t → ∀ off, feet E l off = [] := by
  refine ⟨fun T hT hTt off => ?_, fun E hE hne off => ?_⟩
  · refine feet_map (zigCollapse e₀) T e₀ l off fun q hq => ?_
    rw [zigCollapse_eq_self_iff, zigCollapse_eq_self_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (Fin.ext ((hl q hq q.1 (Or.inl rfl) h).trans hTt.symm))
      · exact Or.inr (Fin.ext ((hl q hq q.2 (Or.inr rfl) h).trans hTt.symm))
    · rintro (h | h)
      · exact Or.inl (h ▸ hT)
      · exact Or.inr (h ▸ hT)
  · refine feet_eq_nil E l off fun q hq => ?_
    rintro (h | h)
    · exact hne (hl q hq E (Or.inl h.symm) hE)
    · exact hne (hl q hq E (Or.inr h.symm) hE)

/-- The feet of a word with a zigzag on the three edges of the zigzag, one edge after the
other: the feet of the chords of the zigzag form one block, which is the Gauss word of the
closed zigzag, and the other feet are the feet of the outer word on the edge `e₀`. -/
theorem zigFeet_zigEdge
    (hu : ∀ q ∈ u, q.1 ≠ q.2 ∧ ∀ x, (x = q.1 ∨ x = q.2) → InZig e₀ x →
      (x : ℕ) = if up e₀ then (e₀ : ℕ) + 2 else e₀)
    (hz : ∀ q ∈ z, q.1 ≠ q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2)
    (hv : ∀ q ∈ v, q.1 ≠ q.2 ∧ ∀ x, (x = q.1 ∨ x = q.2) → InZig e₀ x →
      (x : ℕ) = if up e₀ then (e₀ : ℕ) else e₀ + 2) :
    ∃ X Y : List ℕ,
      zigFeet up e₀ u z v (zigEdge e₀ 0) ++ zigFeet up e₀ u z v (zigEdge e₀ 1) ++
          zigFeet up e₀ u z v (zigEdge e₀ 2) =
        X ++ (circleWord ![up e₀, !up e₀, up e₀]
          (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get).map (fun j => u.length + j.val)
          ++ Y ∧
      outerFeet up e₀ u z v e₀ = X ++ Y := by
  have hI : ∀ i : Fin 3, InZig e₀ (zigEdge e₀ i) := fun i =>
    (zigCollapse_eq_self_iff e₀ _).1 (zigCollapse_zigEdge e₀ i)
  -- the block of the zigzag
  have hzi : ∀ i : Fin 3,
      (feet i (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))) 0).map (fun j => u.length + j) =
        feet (zigEdge e₀ i) z u.length := by
    intro i
    have h1 := feet_add i (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))) 0 u.length
    rw [zero_add] at h1
    have h2 : (fun j => u.length + j) = (· + u.length) := by
      funext j
      omega
    rw [h2, ← h1]
    refine feet_map (zigPlace e₀) (zigEdge e₀ i) i z u.length fun q hq => ?_
    obtain ⟨-, hq1, hq2⟩ := hz q hq
    rw [zigPlace_eq_iff e₀ hq1, zigPlace_eq_iff e₀ hq2, Fin.ext_iff, Fin.ext_iff]
    rfl
  have hZ : (circleWord ![up e₀, !up e₀, up e₀]
      (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get).map (fun j => u.length + j.val) =
      dirList (up e₀) (feet (zigEdge e₀ 0) z u.length) ++
        dirList (!up e₀) (feet (zigEdge e₀ 1) z u.length) ++
        dirList (up e₀) (feet (zigEdge e₀ 2) z u.length) := by
    rw [circleWord_map _ _ (fun j => u.length + j)]
    have h3 : List.finRange 3 = [0, 1, 2] := rfl
    rw [h3]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dirList_map]
    rw [hzi 0, hzi 1, hzi 2, List.append_assoc]
    rfl
  rw [hZ]
  unfold zigFeet outerFeet
  rw [zigUp_zigEdge_zero, zigUp_zigEdge_one, zigUp_zigEdge_two]
  have hv0 : ((zigEdge e₀ 0 : Fin (c + 2)) : ℕ) = e₀ := by simp [zigEdge]
  have hv1 : ((zigEdge e₀ 1 : Fin (c + 2)) : ℕ) = e₀ + 1 := by simp [zigEdge]
  have hv2 : ((zigEdge e₀ 2 : Fin (c + 2)) : ℕ) = e₀ + 2 := by simp [zigEdge]
  cases hb : up e₀
  · obtain ⟨huT, huN⟩ := feet_of_forall_inZig u e₀ fun q hq x hx hxz => by
      have := (hu q hq).2 x hx hxz
      rwa [hb, if_neg (by simp)] at this
    obtain ⟨hvT, hvN⟩ := feet_of_forall_inZig v (e₀ + 2) fun q hq x hx hxz => by
      have := (hv q hq).2 x hx hxz
      rwa [hb, if_neg (by simp)] at this
    refine ⟨feet (zigEdge e₀ 0) u 0, feet (zigEdge e₀ 2) v (u.length + z.length), ?_, ?_⟩
    · rw [hvN _ (hI 0) (by omega), huN _ (hI 1) (by omega), hvN _ (hI 1) (by omega),
        huN _ (hI 2) (by omega)]
      simp [dirList]
    · rw [huT _ (hI 0) hv0, hvT _ (hI 2) hv2]
      simp [dirList]
  · obtain ⟨huT, huN⟩ := feet_of_forall_inZig u (e₀ + 2) fun q hq x hx hxz => by
      have := (hu q hq).2 x hx hxz
      rwa [hb, if_pos rfl] at this
    obtain ⟨hvT, hvN⟩ := feet_of_forall_inZig v e₀ fun q hq x hx hxz => by
      have := (hv q hq).2 x hx hxz
      rwa [hb, if_pos rfl] at this
    refine ⟨(feet (zigEdge e₀ 0) v (u.length + z.length)).reverse,
      (feet (zigEdge e₀ 2) u 0).reverse, ?_, ?_⟩
    · rw [huN _ (hI 0) (by omega), huN _ (hI 1) (by omega), hvN _ (hI 1) (by omega),
        hvN _ (hI 2) (by omega)]
      simp [dirList]
    · rw [huT _ (hI 2) hv2, hvT _ (hI 0) hv0]
      simp [dirList]

/-- The feet of a word with a zigzag on the edges over an edge other than `e₀` are the feet of
its outer word on that edge. -/
theorem flatMap_zigOrder_zigFeet_of_ne
    (hz : ∀ q ∈ z, q.1 ≠ q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2) {e : Fin c} (he : e ≠ e₀) :
    (zigOrder e₀ e).flatMap (zigFeet up e₀ u z v) = outerFeet up e₀ u z v e := by
  have hx : ¬InZig e₀ (zigLift e₀ false e) := fun h =>
    he ((zigCollapse_zigLift e₀ false e).symm.trans ((zigCollapse_eq_self_iff e₀ _).2 h))
  unfold zigOrder
  rw [if_neg he]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [zigFeet_of_not_inZig hz hx, zigCollapse_zigLift]

end feet

/-- **The Gauss words of a word with a zigzag.**  On the link picture with a zigzag on the edge
`e₀`, let a word consist of chords above the zigzag, chords among its three edges and chords
below it.  On the circle of the component of `e₀` the feet of the chords of the zigzag form one
block, which is the Gauss word of the closed zigzag, and the other feet form the Gauss word of
the outer chords on the link picture without the zigzag; on the other circles the Gauss words
are those of the outer chords. -/
theorem gaussWords_zigzag {M : LinkPicture k} (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i)
    (hnd : ∀ i, (M.order i).Nodup) (e₀ : Fin M.c)
    (u z v : List (Fin (M.c + 2) × Fin (M.c + 2)))
    (hu : ∀ q ∈ u, q.1 ≠ q.2 ∧ ∀ x, (x = q.1 ∨ x = q.2) → InZig e₀ x →
      (x : ℕ) = if M.up e₀ then (e₀ : ℕ) + 2 else e₀)
    (hz : ∀ q ∈ z, q.1 ≠ q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2)
    (hv : ∀ q ∈ v, q.1 ≠ q.2 ∧ ∀ x, (x = q.1 ∨ x = q.2) → InZig e₀ x →
      (x : ℕ) = if M.up e₀ then (e₀ : ℕ) else e₀ + 2) :
    ∃ A B : List ℕ,
      (∀ i, ((M.zigList e₀ i).flatMap
          (edgeChords (zigUp M.up e₀) (u ++ z ++ v).get)).map Fin.val =
        Function.update (fun i => ((M.order i).flatMap (edgeChords M.up
            ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get)).map
            (fun j => if j.val < u.length then j.val else j.val + z.length)) (M.comp e₀)
          (A ++ (circleWord ![M.up e₀, !M.up e₀, M.up e₀]
            (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get).map
              (fun j => u.length + j.val) ++ B) i) ∧
      ((M.order (M.comp e₀)).flatMap (edgeChords M.up
          ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get)).map
          (fun j => if j.val < u.length then j.val else j.val + z.length) = A ++ B := by
  -- the Gauss words, edge by edge
  have hQ : ∀ i, ((M.zigList e₀ i).flatMap
      (edgeChords (zigUp M.up e₀) (u ++ z ++ v).get)).map Fin.val =
      (M.order i).flatMap fun e => (zigOrder e₀ e).flatMap (zigFeet M.up e₀ u z v) := by
    intro i
    unfold LinkPicture.zigList
    rw [List.map_flatMap, List.flatMap_assoc]
    simp only [map_edgeChords_zigzag]
  have hP : ∀ i, ((M.order i).flatMap (edgeChords M.up
      ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get)).map
      (fun j => if j.val < u.length then j.val else j.val + z.length) =
      (M.order i).flatMap (outerFeet M.up e₀ u z v) := by
    intro i
    rw [List.map_flatMap]
    simp only [map_edgeChords_outer]
  obtain ⟨X, Y, hXY, hPe⟩ := zigFeet_zigEdge hu hz hv
  -- the list of the component of `e₀`
  obtain ⟨S, T, hST⟩ := List.append_of_mem (LinkPicture.mem_order_comp hmem e₀)
  have hnd' := hnd (M.comp e₀)
  rw [hST] at hnd'
  have hS : ∀ e ∈ S, e ≠ e₀ := by
    rintro e he rfl
    exact (List.nodup_append.1 hnd').2.2 e he e List.mem_cons_self rfl
  have hT : ∀ e ∈ T, e ≠ e₀ := by
    rintro e he rfl
    exact (List.nodup_cons.1 (List.nodup_append.1 hnd').2.1).1 he
  have hblock : ∀ e, e ≠ e₀ →
      (zigOrder e₀ e).flatMap (zigFeet M.up e₀ u z v) = outerFeet M.up e₀ u z v e :=
    fun e he => flatMap_zigOrder_zigFeet_of_ne hz he
  have hblock0 : (zigOrder e₀ e₀).flatMap (zigFeet M.up e₀ u z v) =
      X ++ (circleWord ![M.up e₀, !M.up e₀, M.up e₀]
        (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get).map (fun j => u.length + j.val)
        ++ Y := by
    unfold zigOrder
    rw [if_pos rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← List.append_assoc]
    exact hXY
  refine ⟨S.flatMap (outerFeet M.up e₀ u z v) ++ X, Y ++ T.flatMap (outerFeet M.up e₀ u z v),
    fun i => ?_, ?_⟩
  · rw [hQ]
    by_cases hi : i = M.comp e₀
    · subst hi
      rw [Function.update_self, hST, List.flatMap_append, List.flatMap_cons, hblock0,
        flatMap_congr_mem S _ _ fun e he => hblock e (hS e he),
        flatMap_congr_mem T _ _ fun e he => hblock e (hT e he)]
      simp only [List.append_assoc]
    · rw [Function.update_of_ne hi, hP]
      refine flatMap_congr_mem _ _ _ fun e he => hblock e ?_
      rintro rfl
      exact hi ((hmem _ _).1 he).symm
  · rw [hP, hST, List.flatMap_append, List.flatMap_cons, hPe]
    simp only [List.append_assoc]

/-- The sign of a word with a zigzag is the product of the sign of the word of the chords of
the zigzag on the closed zigzag and the sign of the word of the outer chords on the curve
without the zigzag. -/
theorem wordSign_zigzag (up : Fin c → Bool) (e₀ : Fin c)
    (u z v : List (Fin (c + 2) × Fin (c + 2)))
    (hu : ∀ q ∈ u, q.1 ≠ q.2 ∧ ∀ x, (x = q.1 ∨ x = q.2) → InZig e₀ x →
      (x : ℕ) = if up e₀ then (e₀ : ℕ) + 2 else e₀)
    (hz : ∀ q ∈ z, q.1 ≠ q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2)
    (hv : ∀ q ∈ v, q.1 ≠ q.2 ∧ ∀ x, (x = q.1 ∨ x = q.2) → InZig e₀ x →
      (x : ℕ) = if up e₀ then (e₀ : ℕ) else e₀ + 2) :
    wordSign (zigUp up e₀) (u ++ z ++ v).get =
      wordSign ![up e₀, !up e₀, up e₀] (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get *
        wordSign up ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get := by
  have hmid : ∀ q ∈ u ++ v, ∀ x, (x = q.1 ∨ x = q.2) → (x : ℕ) ≠ e₀ + 1 := by
    intro q hq x hx hx1
    have hin : InZig e₀ x := ⟨by omega, by omega⟩
    rcases List.mem_append.1 hq with hq | hq
    · have := (hu q hq).2 x hx hin
      split_ifs at this <;> omega
    · have := (hv q hq).2 x hx hin
      split_ifs at this <;> omega
  have h1 : ∀ q ∈ z, ((bif zigUp up e₀ q.1 then 1 else -1) *
      (bif zigUp up e₀ q.2 then 1 else -1) : ℤ) =
      (bif ![up e₀, !up e₀, up e₀] (Prod.map (zigPlace e₀) (zigPlace e₀) q).1 then 1 else -1) *
        (bif ![up e₀, !up e₀, up e₀] (Prod.map (zigPlace e₀) (zigPlace e₀) q).2
          then 1 else -1) := fun q hq =>
    chordSign_congr _ _ _ q (zigUp_of_inZig up e₀ (hz q hq).2.1)
      (zigUp_of_inZig up e₀ (hz q hq).2.2)
  have h2 : ∀ q ∈ u ++ v, ((bif zigUp up e₀ q.1 then 1 else -1) *
      (bif zigUp up e₀ q.2 then 1 else -1) : ℤ) =
      (bif up (Prod.map (zigCollapse e₀) (zigCollapse e₀) q).1 then 1 else -1) *
        (bif up (Prod.map (zigCollapse e₀) (zigCollapse e₀) q).2 then 1 else -1) :=
    fun q hq => chordSign_congr _ _ _ q (zigUp_of_ne up e₀ (hmid q hq q.1 (Or.inl rfl)))
      (zigUp_of_ne up e₀ (hmid q hq q.2 (Or.inr rfl)))
  rw [wordSign_get, wordSign_get, wordSign_get, List.map_map, List.map_map,
    List.map_append, List.map_append, List.prod_append, List.prod_append,
    List.map_append, List.prod_append,
    List.map_congr_left h1,
    List.map_congr_left fun q hq => h2 q (List.mem_append_left v hq),
    List.map_congr_left fun q hq => h2 q (List.mem_append_right u hq)]
  simp only [Function.comp_def]
  ring

/-- **The class of a word with a zigzag on a link.**  On the link picture with a zigzag on the
edge `e₀`, let a word consist of chords above the zigzag, which meet the zigzag only in its
upper end edge, then chords among the three edges of the zigzag, then chords below the zigzag,
which meet it only in its lower end edge.  With its sign, the class of the diagram of the word
is the connected sum, along the circle of the component of `e₀`, of the signed class of the
diagram of the chords of the zigzag on the closed zigzag and the signed class of the diagram of
the outer chords on the link picture without the zigzag. -/
theorem wordSign_smul_of_wordDiagram_zigzag {M : LinkPicture k}
    (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i) (hnd : ∀ i, (M.order i).Nodup)
    (e₀ : Fin M.c) (u z v : List (Fin (M.c + 2) × Fin (M.c + 2)))
    (hu : ∀ q ∈ u, q.1 ≠ q.2 ∧ ∀ x, (x = q.1 ∨ x = q.2) → InZig e₀ x →
      (x : ℕ) = if M.up e₀ then (e₀ : ℕ) + 2 else e₀)
    (hz : ∀ q ∈ z, q.1 ≠ q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2)
    (hv : ∀ q ∈ v, q.1 ≠ q.2 ∧ ∀ x, (x = q.1 ∨ x = q.2) → InZig e₀ x →
      (x : ℕ) = if M.up e₀ then (e₀ : ℕ) else e₀ + 2) :
    wordSign (zigUp M.up e₀) (u ++ z ++ v).get •
        ReducedSpace.of R (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀)
          (u ++ z ++ v).get) =
      ReducedSpace.connectedSum (M.comp e₀)
        (wordSign ![M.up e₀, !M.up e₀, M.up e₀]
            (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get •
          ReducedSpace.of R (Invariance.wordDiagram ![M.up e₀, !M.up e₀, M.up e₀]
            (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get))
        (wordSign M.up ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get •
          ReducedSpace.of R (wordDiagram M.up M.comp M.rank
            ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get)) := by
  -- the chords of the three words have distinct ends
  have hW := ne_of_mem_zigzag_word M.up e₀ u z v hu hz hv
  have hZ := ne_of_mem_map_zigPlace e₀ z hz
  have hO := ne_of_mem_map_zigCollapse M.up e₀ u v hu hv
  -- the Gauss words
  obtain ⟨A, B, hG, hAB⟩ := gaussWords_zigzag hmem hnd e₀ u z v hu hz hv
  set Zw : List ℕ := (circleWord ![M.up e₀, !M.up e₀, M.up e₀]
    (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get).map (fun j => u.length + j.val)
    with hZw
  set G : Fin k → List ℕ := fun i => ((M.order i).flatMap (edgeChords M.up
    ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get)).map
    (fun j => if j.val < u.length then j.val else j.val + z.length) with hGdef
  obtain ⟨cW, eW⟩ := reducedSpace_of_wordDiagram (R := R) (zigUp M.up e₀) (M.zigComp e₀)
    (M.zigList e₀) (LinkPicture.mem_zigList e₀ hmem) (LinkPicture.nodup_zigList e₀ hnd)
    (u ++ z ++ v).get (fun j => hW _ (List.get_mem _ j)) hG
  obtain ⟨cZ, eZ⟩ := Invariance.reducedSpace_of_wordDiagram (R := R)
    ![M.up e₀, !M.up e₀, M.up e₀] (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get
    (fun j => hZ _ (List.get_mem _ j)) rfl
  obtain ⟨cO, eO⟩ := reducedSpace_of_wordDiagram (R := R) M.up M.comp M.order hmem hnd
    ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get
    (fun j => hO _ (List.get_mem _ j)) (fun i => rfl)
  have hbil : ∀ (s₁ s₂ : ℤ) (x : ReducedSpace R 1) (y : ReducedSpace R k),
      ReducedSpace.connectedSum (M.comp e₀) (s₁ • x) (s₂ • y) =
        (s₁ * s₂) • ReducedSpace.connectedSum (M.comp e₀) x y := by
    intro s₁ s₂ x y
    rw [map_zsmul (ReducedSpace.connectedSum (M.comp e₀)) s₁ x, LinearMap.smul_apply,
      map_zsmul, smul_smul]
  have eW' : ReducedSpace.of R (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀)
      (u ++ z ++ v).get) =
      Space.toReduced R k (Space.ofWords R (Function.update G (M.comp e₀) (A ++ Zw ++ B))) :=
    eW
  have eO' : ReducedSpace.of R (wordDiagram M.up M.comp M.rank
      ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get) =
      Space.toReduced R k (Space.ofWords R fun i => ((M.order i).flatMap (edgeChords M.up
        ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get)).map Fin.val) :=
    eO
  rw [wordSign_zigzag M.up e₀ u z v hu hz hv, eW', eZ, eO', hbil,
    ← Space.toReduced_connectedSum]
  refine congrArg _ (congrArg _ ?_)
  -- the Gauss word of the closed zigzag, its chords renamed
  have hadd : ∀ a b : ℕ, u.length + a = u.length + b → a = b := fun a b h =>
    Nat.add_left_cancel h
  have e1 := Space.ofWords_map R (fun _ : Fin 1 =>
    (circleWord ![M.up e₀, !M.up e₀, M.up e₀]
      (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get).map Fin.val)
    (fun a => u.length + a) (fun a _ b _ h => hadd a b h)
  have cZ' := cZ.map (fun a => u.length + a) (fun a _ b _ h => hadd a b h)
  simp only [List.map_map] at e1 cZ'
  -- the Gauss words of the outer chords, their chords renamed
  have hshift : ∀ a b : ℕ, (if a < u.length then a else a + z.length) =
      (if b < u.length then b else b + z.length) → a = b := by
    intro a b h
    split_ifs at h <;> omega
  have e2 := Space.ofWords_map R (fun i => ((M.order i).flatMap (edgeChords M.up
      ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get)).map Fin.val)
    (fun a => if a < u.length then a else a + z.length) (fun a _ b _ h => hshift a b h)
  have cO' := cO.map (fun a => if a < u.length then a else a + z.length)
    (fun a _ b _ h => hshift a b h)
  simp only [List.map_map] at e2 cO'
  have cG : IsCode G := cO'
  have e2' : Space.ofWords R G = Space.ofWords R fun i => ((M.order i).flatMap (edgeChords M.up
      ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get)).map Fin.val := e2
  -- the word of the circle of `e₀` read from its second part
  have hGe : G (M.comp e₀) = A ++ B := hAB
  have hrotG : ∀ i, G i ~r Function.update G (M.comp e₀) (B ++ A) i := by
    intro i
    by_cases hi : i = M.comp e₀
    · subst hi
      rw [Function.update_self, hGe]
      exact List.isRotated_append
    · rw [Function.update_of_ne hi]
  have cBA : IsCode (Function.update G (M.comp e₀) (B ++ A)) := cG.of_isRotated hrotG
  have e3 : Space.ofWords R (Function.update G (M.comp e₀) (B ++ A)) = Space.ofWords R G :=
    Space.ofWords_of_isRotated R hrotG
  rw [← e1, ← e2', ← e3, Space.ofWords_of_isCode R cZ', Space.ofWords_of_isCode R cBA,
    Space.connectedSum_of_mk]
  -- rotate the word of the circle of `e₀` and rename the letters
  have hrot : Space.ofWords R (Function.update G (M.comp e₀) (A ++ Zw ++ B)) =
      Space.ofWords R (Function.update G (M.comp e₀) (Zw ++ B ++ A)) :=
    Space.ofWords_of_isRotated R fun i => by
      by_cases hi : i = M.comp e₀
      · subst hi
        rw [Function.update_self, Function.update_self, List.append_assoc A Zw B]
        exact List.isRotated_append
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  have hname : ∀ a b : ℕ,
      (if u.length ≤ a ∧ a < u.length + z.length then 2 * a + 1 else 2 * a) =
        (if u.length ≤ b ∧ b < u.length + z.length then 2 * b + 1 else 2 * b) → a = b := by
    intro a b h
    split_ifs at h <;> omega
  have hmap := Space.ofWords_map R (Function.update G (M.comp e₀) (Zw ++ B ++ A))
    (fun a => if u.length ≤ a ∧ a < u.length + z.length then 2 * a + 1 else 2 * a)
    (fun a _ b _ h => hname a b h)
  -- the names of the chords
  have hinZ : ∀ a ∈ Zw, u.length ≤ a ∧ a < u.length + z.length := by
    intro a ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    have hj : (j : ℕ) < z.length := lt_of_lt_of_eq j.2 (List.length_map _)
    exact ⟨Nat.le_add_right _ _, by omega⟩
  have hinG : ∀ i, ∀ a ∈ G i, ¬ (u.length ≤ a ∧ a < u.length + z.length) := by
    intro i a ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    split_ifs <;> omega
  rw [hrot, ← hmap]
  refine congrArg _ (funext fun i => ?_)
  unfold sumWords spliceWords
  by_cases hi : i = M.comp e₀
  · subst hi
    rw [prependAt_self, Function.update_self, Function.update_self, List.append_assoc,
      List.map_append]
    congr 1
    · exact List.map_congr_left fun a ha => if_pos (hinZ a ha)
    · refine List.map_congr_left fun a ha => if_neg (hinG (M.comp e₀) a ?_)
      rw [hGe, List.mem_append]
      exact (List.mem_append.1 ha).symm
  · rw [prependAt_of_ne _ hi, Function.update_of_ne hi, Function.update_of_ne hi]
    exact List.map_congr_left fun a ha => if_neg (hinG i a ha)

end LinkInvariance

end Kontsevich
