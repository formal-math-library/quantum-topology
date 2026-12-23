/-
The official bigons of the trisection datum of a marking are the bigons of the marking.
-/
import Canon.Lemmas.Links2.Proofs.Trisection.MarkingValue
import Canon.Published2.TrisectionCode.Moves

/-!
# Bigons of markings and of trisection data

A marking `HandleCalculus.Marking` records the crossings of coloured curves by their positions on
the curves, and `Published2.Links.Trisection.markingCode` makes a trisection datum of it, in which
every curve has the list of its crossings. Two crossings bound a bigon of a marking when they follow
one another on both curves, so that the point from which a curve is read must not lie between them.
In a trisection datum the lists are compared up to rotation. The official bigons of the trisection
datum of a marking are therefore the bigons of the marking, its curves being read from suitable
points.

## Main results

* `Published2.Links.Trisection.codeCrossing`: the crossings of a marking are those of its datum.
* `Published2.Links.Trisection.IsRebased`: two markings differ in the points from which the curves
  are read.
* `Published2.Links.Trisection.isBigon_markingCode_iff`: the bigons agree.
-/

open HandleCalculus Published2.TrisectionCode

noncomputable section

namespace Published2.Links.Trisection

variable {I : Type*} {col : I → Fin 3} {X : Type} [Finite X] {g : ℕ}

section Crossings

/-- The crossings of a marking, sorted by the colour that they miss. -/
private def byMiss (M : Marking col X) :
    {x // M.miss x = 2} ⊕ {x // M.miss x = 0} ⊕ {x // M.miss x = 1} ≃ X :=
  Equiv.ofBijective (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)) <| by
    constructor
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩) (rfl : a = b) <;>
        first | rfl | exact absurd (ha.symm.trans hb) (by decide)
    · intro x
      have h : M.miss x = 2 ∨ M.miss x = 0 ∨ M.miss x = 1 := by omega
      rcases h with h | h | h
      exacts [⟨.inl ⟨x, h⟩, rfl⟩, ⟨.inr (.inl ⟨x, h⟩), rfl⟩, ⟨.inr (.inr ⟨x, h⟩), rfl⟩]

variable (M : Marking col X) (e : ∀ c, {i // col i = c} ↪ Fin g)

/-- The crossings of a marking are those of its trisection datum. -/
def codeCrossing : Crossing (markingCode M e) ≃ X :=
  ((Finite.equivFin _).symm.sumCongr
    ((Finite.equivFin _).symm.sumCongr (Finite.equivFin _).symm)).trans (byMiss M)

/-- A crossing has the same sign. -/
theorem sign_markingCode (a : Crossing (markingCode M e)) :
    sign (markingCode M e) a = M.sign (codeCrossing M e a) := by
  rcases a with a | a | a <;> rfl

/-- The crossings on a curve are the same. -/
theorem map_crossings {c : Fin 3} (i : {i // col i = c}) :
    (crossings (markingCode M e) c (e c i)).map (codeCrossing M e) = M.curveList i.1 := by
  have h := i.2
  match c with
  | 0 =>
    rw [← Marking.map_forget_curveWord (a := 2) (b := 1) (by decide) (by simp [h]) (by simp [h])]
    simp only [crossings, markingCode, (e 0).injective.extend_apply, List.map_map]
    exact List.map_congr_left fun s _ => by
      cases s <;> exact congrArg Subtype.val (Equiv.symm_apply_apply _ _)
  | 1 =>
    rw [← Marking.map_forget_curveWord (a := 2) (b := 0) (by decide) (by simp [h]) (by simp [h])]
    simp only [crossings, markingCode, (e 1).injective.extend_apply, List.map_map]
    exact List.map_congr_left fun s _ => by
      cases s <;> exact congrArg Subtype.val (Equiv.symm_apply_apply _ _)
  | 2 =>
    rw [← Marking.map_forget_curveWord (a := 0) (b := 1) (by decide) (by simp [h]) (by simp [h])]
    simp only [crossings, markingCode, (e 2).injective.extend_apply, List.map_map]
    exact List.map_congr_left fun s _ => by
      cases s <;> exact congrArg Subtype.val (Equiv.symm_apply_apply _ _)

/-- There are no crossings on the curves that were added. -/
theorem crossings_eq_nil {c : Fin 3} {k : Fin g} (hk : ¬ ∃ i, e c i = k) :
    crossings (markingCode M e) c k = [] := by
  match c with
  | 0 => simp only [crossings, markingCode, Function.extend_apply' _ _ _ hk, List.map_nil]
  | 1 => simp only [crossings, markingCode, Function.extend_apply' _ _ _ hk, List.map_nil]
  | 2 => simp only [crossings, markingCode, Function.extend_apply' _ _ _ hk, List.map_nil]

end Crossings

/-- The marking `N` is `M` with its curves read from other points. -/
structure IsRebased (M N : Marking col X) : Prop where
  /-- The crossings miss the same colours. -/
  miss_eq : N.miss = M.miss
  /-- They lie on the same curves. -/
  curve_eq : N.curve = M.curve
  /-- They have the same signs. -/
  sign_eq : N.sign = M.sign
  /-- The curves meet them in the same cyclic order. -/
  isRotated : ∀ i, (N.curveList i).IsRotated (M.curveList i)

/-- The curves of a marking can be read from any points. -/
theorem exists_isRebased (M : Marking col X) {L : I → List X}
    (hL : ∀ i, (L i).IsRotated (M.curveList i)) :
    ∃ N, IsRebased M N ∧ ∀ i, N.curveList i = L i := by
  classical
  have hmem : ∀ {i x}, x ∈ L i ↔ M.On x i := fun {i x} =>
    (hL i).mem_iff.trans Marking.mem_curveList
  let N : Marking col X :=
    { miss := M.miss
      curve := M.curve
      time := fun x c => (L (M.curve x c)).idxOf x
      sign := M.sign
      col_curve := M.col_curve
      time_inj := fun x y c hx hy hc ht => by
        rw [← hc, Nat.cast_inj] at ht
        exact (List.idxOf_inj (hmem.2 (Marking.on_curve hx))).1 ht }
  have hN : ∀ i, N.curveList i = L i := fun i => by
    refine (Marking.eq_curveList (M := N) (List.pairwise_iff_getElem.2 fun a b ha hb hab => ?_)
      fun x => hmem).symm
    have key : ∀ a (ha : a < (L i).length), N.pos (L i)[a] i = a := fun a ha => by
      have h := (hmem.1 (List.getElem_mem ha)).2
      simp only [Marking.pos, N, h, Nat.cast_inj]
      exact List.Nodup.idxOf_getElem ((hL i).nodup_iff.2 Marking.nodup_curveList) a ha
    rw [key a ha, key b hb]
    exact_mod_cast hab
  exact ⟨N, ⟨rfl, rfl, rfl, fun i => hN i ▸ hL i⟩, hN⟩

/-- Neighbours in the list of a curve follow one another on it. -/
theorem pos_lt_of_curveList {M : Marking col X} {i : I} {x y : X} {u v : List X}
    (h : M.curveList i = u ++ ([x, y] ++ v)) : M.pos x i < M.pos y i := by
  have hp := Marking.pairwise_curveList (M := M) (i := i)
  rw [h, List.pairwise_append, List.pairwise_append, List.pairwise_pair] at hp
  exact hp.2.1.1

/-- Neighbours in the list of a curve are neighbours on the curve. -/
theorem adjacent_of_curveList {M : Marking col X} {i : I} {x y : X} {u v : List X}
    (h : M.curveList i = u ++ ([x, y] ++ v)) : M.Adjacent x y i := by
  intro z hz
  have hz := Marking.mem_curveList.2 hz
  have hp := Marking.pairwise_curveList (M := M) (i := i)
  rw [h] at hz hp
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hz hp
  obtain ⟨-, ⟨⟨hxy, -⟩, -, hv⟩, hu⟩ := hp
  have hxy := hxy y rfl
  have key : M.pos z i ≤ M.pos x i ∨ M.pos y i ≤ M.pos z i := by
    rcases hz with hz | (rfl | rfl) | hz
    exacts [.inl (hu z hz x (.inl (.inl rfl))).le, .inl le_rfl, .inr le_rfl,
      .inr (hv y (.inr rfl) z hz).le]
  constructor <;> rintro ⟨h1, h2⟩ <;> rcases key with h | h <;> linarith

/-- **Bigons.**  Two crossings bound an official bigon in the trisection datum of a marking exactly
when they bound a bigon of the marking, its curves being read from suitable points. -/
theorem isBigon_markingCode_iff (M : Marking col X) (e : ∀ c, {i // col i = c} ↪ Fin g)
    {x y : Crossing (markingCode M e)} :
    TrisectionCode.IsBigon (markingCode M e) x y ↔
      ∃ N, IsRebased M N ∧ N.IsBigon (codeCrossing M e x) (codeCrossing M e y) := by
  set p := codeCrossing M e
  constructor
  · rintro ⟨hs, h⟩
    rw [sign_markingCode, sign_markingCode] at hs
    have key : ∀ i, ∃ L : List X, L.IsRotated (M.curveList i) ∧
        (M.On (p x) i → ∃ l, L = p x :: p y :: l ∨ L = p y :: p x :: l) := fun i => by
      by_cases hi : M.On (p x) i
      · have hx : x ∈ crossings (markingCode M e) (col i) (e _ ⟨i, rfl⟩) := by
          rw [← List.mem_map_of_injective p.injective, map_crossings]
          exact Marking.mem_curveList.2 hi
        obtain ⟨l, hl⟩ := h _ _ hx
        rw [← map_crossings M e ⟨i, rfl⟩]
        rcases hl with hl | hl
        · exact ⟨_, (hl.map p).symm, fun _ => ⟨l.map p, .inl rfl⟩⟩
        · exact ⟨_, (hl.map p).symm, fun _ => ⟨l.map p, .inr rfl⟩⟩
      · exact ⟨_, .refl _, fun h => absurd h hi⟩
    choose L hL hLi using key
    obtain ⟨N, hN, hNL⟩ := exists_isRebased M hL
    -- the second crossing lies on the same curves
    have hy : ∀ c, c ≠ M.miss (p x) → M.On (p y) (M.curve (p x) c) := fun c hc => by
      rw [← Marking.mem_curveList, ← (hL _).mem_iff]
      obtain ⟨l, h | h⟩ := hLi _ (Marking.on_curve hc) <;> simp [h]
    have hm : M.miss (p y) = M.miss (p x) := by
      by_contra hm
      have := (hy _ hm).1
      rw [M.col_curve _ _ hm] at this
      exact this rfl
    refine ⟨N, hN, fun he => ?_, by rw [hN.miss_eq, hm], fun c hc => ?_, by rw [hN.sign_eq, hs],
      fun c hc => ?_⟩
    · rw [← he] at hs
      exact units_ne_neg_self _ hs
    · rw [hN.miss_eq] at hc
      have := (hy c hc).2
      rw [M.col_curve _ _ hc] at this
      rw [hN.curve_eq, this]
    · rw [hN.miss_eq] at hc
      rw [hN.curve_eq]
      obtain ⟨l, h | h⟩ := hLi _ (Marking.on_curve hc)
      · exact adjacent_of_curveList (u := []) ((hNL _).trans h)
      · exact fun z hz => (adjacent_of_curveList (u := []) ((hNL _).trans h) z hz).symm
  · rintro ⟨N, hN, hB⟩
    refine ⟨?_, fun c k hk => ?_⟩
    · rw [sign_markingCode, sign_markingCode, ← hN.sign_eq]
      exact hB.sign_eq
    · obtain ⟨i, rfl⟩ : ∃ i, e c i = k := by
        by_contra h
        rw [crossings_eq_nil M e h] at hk
        exact List.not_mem_nil hk
      rw [← List.mem_map_of_injective p.injective, map_crossings, ← (hN.isRotated _).mem_iff,
        Marking.mem_curveList] at hk
      have hc : N.curve (p x) (col i.1) = i := hk.2
      have hy : N.On (p y) i := ⟨hB.miss_eq ▸ hk.1, (hB.curve_eq _ hk.1).trans hc⟩
      have hadj := hB.adjacent _ hk.1
      rw [hc] at hadj
      have hl : crossings (markingCode M e) c (e c i) = (M.curveList i).map p.symm := by
        rw [← map_crossings M e i, List.map_map, Equiv.symm_comp_self, List.map_id]
      have hrot : ∀ {a b u v}, N.curveList i = u ++ ([a, b] ++ v) →
          (crossings (markingCode M e) c (e c i)).IsRotated
            (p.symm a :: p.symm b :: (v ++ u).map p.symm) := fun {a b u v} h => by
        rw [hl]
        exact ((hN.isRotated i).symm.trans (h ▸ List.isRotated_append)).map p.symm
      rcases lt_or_gt_of_ne fun h => hB.ne (hk.pos_inj hy h) with h | h
      · obtain ⟨u, v, h⟩ := Marking.exists_split hk hy h hadj
        exact ⟨_, .inl (by simpa using hrot h)⟩
      · obtain ⟨u, v, h⟩ := Marking.exists_split hy hk h fun z hz => (hadj z hz).symm
        exact ⟨_, .inr (by simpa using hrot h)⟩

end Published2.Links.Trisection
