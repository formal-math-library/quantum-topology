/-
The words of bottom tangles are the diagrams in rows of the bottom tangles in a box.
-/
import Canon.Lemmas.Checks.Diagram.BottomTangleArcs
import Canon.Lemmas.Hopf.Proofs.TangleFormFunctor
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Framed

/-!
# Bottom tangles in a box and their diagrams in rows

A bottom tangle with `n` components is a framed tangle in a box that consists of `n` arcs, all of
whose end points lie on the bottom face; counted from the left and from `1`, the `i`-th arc runs
from the end point `2i` to the end point `2i - 1`.  The library presents these tangles by words
`w` with `Diagram.Sliced.IsBottomTangle w n`.

## Main definitions

* `TangleB.IsBottom`: a tangle in a box is a bottom tangle.

## Main results

* `FurtherNotions.UndirectedTangle.isBottomTangle_iff`: the words of bottom tangles are the diagrams in
  rows of the bottom tangles in a box.
* `FurtherNotions.UndirectedTangle.exists_isBottomTangle`: every bottom tangle has a word.
* `FurtherNotions.UndirectedTangle.freeEndIsotopic_iff_sameFramed`: two bottom tangles are isotopic
  exactly when their words differ by framed Turaev moves.
-/

open Autonomous.WordCat (Slab IsPath)
open Canon.BottomTangleDiagram
open Checks.BottomTangleArcs (Joined)
open Diagram Diagram.Sliced
open FurtherTheory.CylinderValues (slabPicture)
open Supplements
open TangleB (FramedHom)
open TangleB.FramedHom (stacking)
open TangleB.RibbonCat (sig admits_slabClass_iff)

noncomputable section

namespace TangleB

variable {n : ℕ} {S : Type*} {T : TangleB n 0}

/-- The tangle `T`, which consists of `n` arcs, is a **bottom tangle**: all end points are on the
bottom face, and from left to right they are the final and the initial point of the first arc, the
final and the initial point of the second arc, and so on. -/
structure IsBottom (T : TangleB n 0) : Prop where
  snd_snd_eq_zero (i : Fin n) : (T.arc i 0).2.2 = 0 ∧ (T.arc i 1).2.2 = 0
  one_lt_zero (i : Fin n) : (T.arc i 1).1 < (T.arc i 0).1
  zero_lt_one ⦃i j : Fin n⦄ : i < j → (T.arc i 0).1 < (T.arc j 1).1

/-- The end points of a bottom tangle whose arcs may be reversed, from the left to the right. -/
theorem IsBottom.faceEnds_reverse (h : T.IsBottom) (s : Fin n → Bool) (r : Fin 0 → Bool) :
    (T.reverse s r).faceEnds false =
      (List.finRange n).flatMap fun i => [(i, !s i), (i, s i)] := by
  have hs (i : Fin n) (b : Bool) :
      (T.reverse s r).endPoint (i, b) = T.arc i (if xor (s i) b then 1 else 0) := by
    cases b <;> cases hi : s i <;> simp [endPoint, reverse, revParam, hi]
  refine ((T.reverse s r).eq_faceEnds false (fun ⟨i, b⟩ => iff_of_true
    (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩) ?_) ?_).symm
  · cases b <;> cases s i <;> simp
  · suffices ¬(T.reverse s r).IsTopEnd (i, b) by simpa
    rw [IsTopEnd, hs]
    obtain ⟨h₀, h₁⟩ := h.snd_snd_eq_zero i
    split_ifs
    exacts [h₁.trans_ne T.height_pos.ne, h₀.trans_ne T.height_pos.ne]
  · rw [List.pairwise_flatMap]
    refine ⟨fun i _ => by simpa [hs] using h.one_lt_zero i,
      (List.pairwise_lt_finRange n).imp fun {i j} hij => ?_⟩
    have h₁ := h.one_lt_zero i
    have h₂ := h.zero_lt_one hij
    have h₃ := h.one_lt_zero j
    simp [hs]
    exact ⟨⟨h₁.trans h₂, h₁.trans (h₂.trans h₃)⟩, h₂, h₂.trans h₃⟩

/-- The two end points of every component of a bottom tangle have one colour. -/
theorem IsBottom.exists_pairColours (h : T.IsBottom) {s : Fin n → Bool} {r : Fin 0 → Bool}
    {α β : List S} (hα : (T.reverse s r).Admits α β) : ∃ c : Fin n → S, α = pairColours c := by
  obtain ⟨c, rfl, -⟩ := hα.exists_colWord
  refine ⟨c, ?_⟩
  rw [← map_fst_pairEnds, Lyubashenko.Contraction.pairEnds_map_fst]
  simp [colWord, h.faceEnds_reverse s r, List.map_flatMap, Lyubashenko.endLabels]

/-- From the left to the right, a bottom tangle points downwards and upwards by turns. -/
theorem IsBottom.botWord_eq (h : T.IsBottom) :
    T.botWord = (List.finRange n).flatMap fun _ => [true, false] := by
  have hf := h.faceEnds_reverse (fun _ => false) fun _ => false
  rw [botWord, T.faceWord_eq_map false (T.mem_faceEnds false) (T.pairwise_faceEnds false),
    show T.faceEnds false = _ from hf, List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  obtain ⟨h₀, h₁⟩ := h.snd_snd_eq_zero i
  simp [endSign, IsTopEnd, endPoint, h₀, h₁, T.height_pos.ne]

theorem IsBottom.topWord_eq (h : T.IsBottom) : T.topWord = [] := by
  have := T.length_topWord_add_length_botWord
  rw [h.botWord_eq] at this
  exact List.eq_nil_of_length_eq_zero (by simp at this; omega)

/-- If the end points of a tangle, all on the bottom face, can be coloured by `0, 0, 1, 1, …`, the
end points of every arc are neighbours there. -/
theorem Admits.exists_perm (h : T.Admits (pairColours (Fin.val : Fin n → ℕ)) ([] : List ℕ)) :
    ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → Bool), (∀ e, (T.endPoint e).2.2 = 0) ∧
      (∀ i, (T.endPoint (σ i, d i)).1 < (T.endPoint (σ i, !d i)).1) ∧
        ∀ i j, i < j → (T.endPoint (σ i, !d i)).1 < (T.endPoint (σ j, d j)).1 := by
  obtain ⟨c, h₀, h₁⟩ := h.exists_colWord
  have htop (e) : ¬T.IsTopEnd e := fun he => by
    have := (T.mem_faceEnds true e).2 (iff_of_true he rfl)
    rw [show T.faceEnds true = [] by simpa [colWord] using h₁] at this
    exact List.not_mem_nil this
  have hbot (e) : e ∈ T.faceEnds false := (T.mem_faceEnds false e).2 (by simpa using htop e)
  have hlen : (T.faceEnds false).length = 2 * n := by
    have := congrArg List.length h₀
    rw [length_pairColours] at this
    simpa [colWord, Nat.mul_comm] using this
  have hc (q) (hq : q < (T.faceEnds false).length) : c (T.faceEnds false)[q].1 = q / 2 := by
    have := List.getElem_of_eq h₀ (i := q) (by simpa [colWord] using hq)
    rw [getElem_pairColours _ _ _ (by omega)] at this
    simpa [colWord] using this
  have hlt : ∀ (q q') (hq : q < (T.faceEnds false).length) (hq' : q' < (T.faceEnds false).length),
      q < q' → (T.endPoint (T.faceEnds false)[q]).1 < (T.endPoint (T.faceEnds false)[q']).1 :=
    List.pairwise_iff_getElem.1 (T.pairwise_faceEnds false)
  have hl (i : Fin n) : 2 * i.1 < (T.faceEnds false).length := by omega
  have hr (i : Fin n) : 2 * i.1 + 1 < (T.faceEnds false).length := by omega
  have hpair (i : Fin n) : (T.faceEnds false)[2 * i.1 + 1] =
      ((T.faceEnds false)[2 * i.1].1, !(T.faceEnds false)[2 * i.1].2) := by
    obtain ⟨q, hq, e⟩ := List.mem_iff_getElem.1
      (hbot ((T.faceEnds false)[2 * i.1].1, !(T.faceEnds false)[2 * i.1].2))
    have h₂ := hc q hq
    rw [e] at h₂
    have h₃ := (hc _ (hl i)).symm.trans h₂
    have h₄ : q ≠ 2 * i.1 := by
      rintro rfl
      simpa using congrArg Prod.snd e
    obtain rfl : q = 2 * i.1 + 1 := by omega
    exact e
  have hinj : Function.Injective fun i : Fin n => (T.faceEnds false)[2 * i.1].1 := fun i j e => by
    have := (hc _ (hl i)).symm.trans ((congrArg c e).trans (hc _ (hl j)))
    exact Fin.ext (by omega)
  refine ⟨.ofBijective _ (Finite.injective_iff_bijective.1 hinj),
    fun i => (T.faceEnds false)[2 * i.1].2, fun e => (T.not_isTopEnd_iff e).1 (htop e),
    fun i => ?_, fun i j hij => ?_⟩
  · have := hlt _ _ (hl i) (hr i) (by omega)
    rwa [hpair] at this
  · have := hlt _ _ (hr i) (hl j) (by have := Fin.lt_def.1 hij; omega)
    rwa [hpair] at this

end TangleB

namespace FurtherNotions.UndirectedTangle

variable {n : ℕ} {S : Type*} {v : List Bool} {w w' : List (List Elementary)} {W : List (Slab sig)}
  {P : Piece} {l : List Piece} {L' : List (ℕ × ℕ)} {T T' : FramedTangleB n 0}

/-! ### Words draw bottom tangles -/

/-- A framed tangle of arcs whose end points, all on the bottom face, can be coloured by
`0, 0, 1, 1, …` is a bottom tangle, up to the numbers and the directions of its arcs. -/
theorem exists_isBottom {T : FramedTangleB n 0} (hT : MeetsFaces (2 * n) 0 T)
    (h : T.toTangleB.Admits (pairColours (Fin.val : Fin n → ℕ)) ([] : List ℕ)) :
    ∃ (T' : FramedTangleB n 0) (hT' : MeetsFaces (2 * n) 0 T'),
      T'.toTangleB.IsBottom ∧ mk T hT = mk T' hT' := by
  obtain ⟨σ, d, h₀, h₁, h₂⟩ := h.exists_perm
  obtain ⟨s, hs⟩ : ∃ s : Fin n → Bool, ∀ i, s (σ i) = !d i := ⟨fun k => !d (σ.symm k), by simp⟩
  let r : Fin 0 → Bool := fun _ => false
  obtain ⟨X, hX, hw, hh, harc⟩ := (T.reverse s r).toTangleB.exists_isReparam_arc_eq σ
  obtain ⟨T', rfl, hR⟩ := (T.reverse s r).exists_isReparam_toTangle_eq hX
  have hzero (i) : T'.arc i 0 = T.endPoint (σ i, !d i) := by
    rw [harc]
    show T.arc (σ i) (TangleB.revParam (s (σ i)) 0) = _
    rw [hs]
    cases d i <;> simp [TangleB.revParam, TangleB.endPoint]
  have hone (i) : T'.arc i 1 = T.endPoint (σ i, d i) := by
    rw [harc]
    show T.arc (σ i) (TangleB.revParam (s (σ i)) 1) = _
    rw [hs]
    cases d i <;> simp [TangleB.revParam, TangleB.endPoint]
  refine ⟨T', ⟨?_, ?_, fun i => ?_⟩, ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩,
    Quot.sound ⟨n, 0, _, _, rfl, rfl, .inr ⟨hw.symm, hh.symm, ?_⟩⟩⟩
  · exact (congrArg List.length hX.botWord_eq.symm).trans
      ((T.toTangleB.length_faceWord_reverse s r false).trans hT.1)
  · exact (congrArg List.length hX.topWord_eq.symm).trans
      ((T.toTangleB.length_faceWord_reverse s r true).trans hT.2.1)
  · rw [harc]
    exact transversalEnds_reverse hT.2.2 s r (σ i)
  · rw [hzero, hone]
    exact ⟨h₀ _, h₀ _⟩
  · rw [hzero, hone]
    exact h₁ i
  · rw [hzero, hone]
    exact h₂ i j hij
  · exact (T.framing_reverse s r).symm.trans hR.framing_eq

/-- **A word of a bottom tangle draws a bottom tangle in a box.** -/
theorem exists_ofRows_eq_mk (hw : IsBottomTangle w n) :
    ∃ (T : FramedTangleB n 0) (hT : MeetsFaces (2 * n) 0 T),
      T.toTangleB.IsBottom ∧ ofRows w hw.1 = mk T hT := by
  obtain ⟨W, h, K, hW, hn, hA, -⟩ :=
    Lyubashenko.Contraction.exists_isCutTangle_bottomTangle hw.toDiagram
  have hl := Lyubashenko.Contraction.length_cutWord n
  have e := ofRows_eq hw.1 ((Hopf.map_slabPicture_eq_map_slicePicture hw.toDiagram.diagram.isPath h
    (by simp [hl, Nat.mul_comm]) hW).trans (Hopf.map_slicePicture_wordPieces _ 0 w)) h hl rfl
  obtain ⟨a, c, T, hT, hm⟩ := exists_meetsFaces (stacking.wordClass W h) hl rfl
  obtain ⟨b, T₀, hT₀⟩ := hn
  obtain ⟨rfl, rfl⟩ := hT₀.components hT
  obtain rfl : n = b := by
    have h₁ := T.toTangleB.length_topWord_add_length_botWord
    have h₂ : T.topWord.length = 0 := hm.2.1
    have h₃ := hm.1
    omega
  obtain ⟨T', hT', hb, e'⟩ := exists_isBottom hm (by
    rw [← map_fst_pairEnds, Lyubashenko.Contraction.pairEnds_map_fst]
    exact hT.admits_iff.1 hA)
  exact ⟨T', hT', hb, e.trans ((ofClass_eq_mk hT hl rfl hm).trans e')⟩

/-! ### Colours of the strands of a word -/

/-- The pictures of a piece of a diagram: one, or none for a vertical strand. -/
def piecePictures (P : Piece) : List (ℕ × (Bool ⊕ Bool) × ℕ) :=
  (rowPictures [P.kind]).map (wider (simpleEnds P.left false) (simpleEnds P.right true))

/-- The pictures of a diagram are those of its pieces. -/
theorem flatMap_piecePictures (w : List (List Elementary)) :
    (wordPieces 0 w).flatMap piecePictures = pictures w := by
  rw [← Hopf.map_slicePicture_wordPieces (κ := Unit) (fun _ => ((), true)) 0 w, toSlices,
    List.map_flatMap]
  exact List.flatMap_congr fun P _ => (Hopf.map_slicePicture_slices _ P).symm

/-- Colours that are constant along the strands of a piece are admitted by its slab. -/
theorem admits_slabClass {x : Slab sig} {χ : ℕ × ℕ → S} (hχ : P.Constant χ)
    (hx : piecePictures P = [slabPicture x]) :
    (stacking.slabClass x).Admits (P.below.map χ) (P.above.map χ) := by
  have : Nonempty S := ⟨χ 0⟩
  refine (admits_slabClass_iff stacking x).2 ⟨P.leftPoints.map χ,
    ((List.range (P.kind.ends false)).map P.lowerPoint).map χ,
    ((List.range (P.kind.ends true)).map P.upperPoint).map χ, P.rightPoints.map χ,
    by simp [Piece.below], by simp [Piece.above], ?_⟩
  obtain ⟨j, s, e, t⟩ := P
  obtain ⟨y, g, z⟩ := x
  have h0 : simpleEnds [] true = 0 := rfl
  cases e <;> rcases g with ⟨p, b, c⟩ | b | b <;>
    simp [piecePictures, rowPictures, slabPicture, wider, Piece.Constant, h0, Piece.leftPoints,
      Piece.rightPoints, TangleB.RibbonCat.GenAdmits, Elementary.ends, List.range_succ] at hx hχ ⊢
  all_goals simp [hx, hχ]

/-- The colours above a vertical strand are those below it. -/
theorem map_above_eq {χ : ℕ × ℕ → S} (hP : P.kind = .id) (hχ : P.Constant χ) :
    P.above.map χ = P.below.map χ := by
  obtain ⟨j, s, e, t⟩ := P
  obtain rfl : e = .id := hP
  simp only [Piece.Constant] at hχ
  simp [Piece.above, Piece.below, Piece.leftPoints, Piece.rightPoints, Elementary.ends,
    List.range_succ, hχ]

/-- The first slab of a diagram that starts with a piece other than a vertical strand. -/
theorem exists_slab_cons (hP : P.kind ≠ .id)
    (e : W.map slabPicture = (P :: l).flatMap piecePictures) :
    ∃ x W', W = x :: W' ∧ piecePictures P = [slabPicture x] ∧
      W'.map slabPicture = l.flatMap piecePictures := by
  obtain ⟨y, hy⟩ : ∃ y, piecePictures P = [y] := by
    obtain ⟨j, s, k, t⟩ := P
    cases k
    exacts [absurd rfl hP, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
  rw [List.flatMap_cons, hy, List.singleton_append, List.map_eq_cons_iff] at e
  obtain ⟨x, W', rfl, rfl, e⟩ := e
  exact ⟨x, W', rfl, hy, e⟩

/-- **Colours that are constant along the strands of a diagram** are admitted by its tangle. -/
theorem admits_wordClass {χ : ℕ × ℕ → S} : ∀ {l : List Piece} {L : List (ℕ × ℕ)}
    {W : List (Slab sig)} {u : List Bool}, IsPieceChain L l L' → (∀ P ∈ l, P.Constant χ) →
      ∀ hW : IsPath u W v, u.length = L.length → W.map slabPicture = l.flatMap piecePictures →
        (stacking.wordClass W hW).Admits (L.map χ) (L'.map χ)
  | [], L, W, u, hl, _, hW, hu, e => by
    have : Nonempty S := ⟨χ 0⟩
    obtain rfl := List.map_eq_nil_iff.1 e
    obtain rfl : L = L' := hl
    obtain rfl : u = v := hW
    exact (FramedHom.admits_strands_iff u).2 ⟨rfl, by simp [hu]⟩
  | P :: l, _, W, u, ⟨rfl, hl⟩, hχ, hW, hu, e => by
    have hP := hχ P List.mem_cons_self
    have hχ' := fun Q hQ => hχ Q (List.mem_cons_of_mem P hQ)
    by_cases hk : P.kind = .id
    · have h := map_above_eq hk hP
      rw [← h]
      exact admits_wordClass hl hχ' hW (by simpa [hu] using (congrArg List.length h).symm)
        (by simpa [piecePictures, hk, rowPictures] using e)
    · obtain ⟨x, W, rfl, hx, e⟩ := exists_slab_cons hk e
      have h := admits_slabClass hP hx
      obtain ⟨rfl, hW⟩ := hW
      exact (stacking.admits_comp_iff _ _).2
        ⟨_, h, admits_wordClass hl hχ' hW (by simpa using h.length_eq.2.symm) e⟩

/-- In a diagram of a tangle without closed components, colours that are constant along the strands
are determined by those of the end points. -/
theorem eq_of_noCircles {χ χ' : ℕ × ℕ → S} : ∀ {l : List Piece} {L : List (ℕ × ℕ)}
    {W : List (Slab sig)} {u : List Bool}, IsPieceChain L l L' → (∀ P ∈ l, P.Constant χ) →
      (∀ P ∈ l, P.Constant χ') → ∀ hW : IsPath u W v, u.length = L.length →
        W.map slabPicture = l.flatMap piecePictures → (stacking.wordClass W hW).NoCircles →
          L.map χ = L.map χ' → L'.map χ = L'.map χ' →
            ∀ P ∈ l, ∀ x ∈ P.below ++ P.above, χ x = χ' x
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => fun _ hP => absurd hP List.not_mem_nil
  | P :: l, _, W, u, ⟨rfl, hl⟩, hχ, hχ', hW, hu, e, hn, hb, ht => by
    have hP := hχ P List.mem_cons_self
    have hP' := hχ' P List.mem_cons_self
    have h₁ := fun Q hQ => hχ Q (List.mem_cons_of_mem P hQ)
    have h₁' := fun Q hQ => hχ' Q (List.mem_cons_of_mem P hQ)
    obtain ⟨ha, h⟩ : P.above.map χ = P.above.map χ' ∧
        ∀ Q ∈ l, ∀ x ∈ Q.below ++ Q.above, χ x = χ' x := by
      by_cases hk : P.kind = .id
      · have h := map_above_eq hk hP
        have ha := h.trans (hb.trans (map_above_eq hk hP').symm)
        exact ⟨ha, eq_of_noCircles hl h₁ h₁' hW
          (by simpa [hu] using (congrArg List.length h).symm)
          (by simpa [piecePictures, hk, rowPictures] using e) hn ha ht⟩
      · obtain ⟨x, W, rfl, hx, e⟩ := exists_slab_cons hk e
        have h := admits_slabClass hP hx
        have h' := admits_slabClass hP' hx
        obtain ⟨rfl, hW⟩ := hW
        have hu' : x.tgt.length = P.above.length := by simpa using h.length_eq.2.symm
        have ha := stacking.admits_comp_mid_unique hn h (admits_wordClass hl h₁ hW hu' e) (hb ▸ h')
          (ht ▸ admits_wordClass hl h₁' hW hu' e)
        exact ⟨ha, eq_of_noCircles hl h₁ h₁' hW hu' e (stacking.noCircles_comp hn).2 ha ht⟩
    intro Q hQ x hx
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact (List.mem_append.1 hx).elim (List.map_inj_left.1 hb x) (List.map_inj_left.1 ha x)
    · exact h Q hQ x hx

/-- Ends of pieces at one point lie on one component. -/
theorem joined_of_endPoint_eq {b : ℕ} (h : IsSliced w b 0) {y z : ℕ × Bool × ℕ} (hy : IsEnd w y)
    (hz : IsEnd w z) (e : endPoint y = endPoint z) : Joined w y z := by
  have key {y z : ℕ × Bool × ℕ} (hy : IsEnd w y) (hz : IsEnd w z) (e : y = Sliced.cross z) :
      Joined w z y := by
    refine .rel _ _ ⟨hz, .inr ⟨?_, e⟩⟩
    have h₁ := lt_length_of_lt_simpleEnds hy
    obtain ⟨r, s, q⟩ := z
    cases s
    · simp [e, Sliced.cross] at h₁
      simp [isOuter]
      omega
    · have := hz.one_le_of_top h
      simp [isOuter]
      omega
  obtain rfl | e | e := eq_or_eq_cross_of_endPoint e
  exacts [.refl _, (key hy hz e).symm, key hz hy e]

/-- **A word is one of a bottom tangle** if colours that are constant along its strands agree at the
two end points `2i` and `2i + 1`, and are constant when they are constant on the end points. -/
theorem isBottomTangle_of_colours (h : IsSliced w (2 * n) 0)
    (H : ∀ χ : ℕ × ℕ → Bool, (∀ P ∈ wordPieces 0 w, P.Constant χ) →
      (∀ i < n, χ (w.length, 2 * i) = χ (w.length, 2 * i + 1)) ∧
        ((∀ q < 2 * n, χ (w.length, q) = false) →
          ∀ P ∈ wordPieces 0 w, ∀ x ∈ P.below ++ P.above, χ x = false)) :
    IsBottomTangle w n := by
  classical
  let χ (g : ℕ × Bool × ℕ) (x : ℕ × ℕ) : Bool :=
    decide (∃ z, IsEnd w z ∧ endPoint z = x ∧ Joined w g z)
  have hχ {g z} (hz : IsEnd w z) : χ g (endPoint z) = true ↔ Joined w g z :=
    decide_eq_true_iff.trans
      ⟨fun ⟨y, hy, e, hg⟩ => hg.trans _ _ _ (joined_of_endPoint_eq h hy hz e),
        fun hg => ⟨z, hz, rfl, hg⟩⟩
  have hc (g) : ∀ P ∈ wordPieces 0 w, P.Constant (χ g) := fun P hP =>
    (mem_of_mem_wordPieces hP).constant fun z hz => Bool.eq_iff_iff.2 <| by
      have : Joined w z (exit w z) := .rel _ _ ⟨hz, .inl rfl⟩
      rw [hχ hz, hχ hz.exit]
      exact ⟨fun hg => hg.trans _ _ _ this.symm, fun hg => hg.trans _ _ _ this⟩
  have hlen {q : ℕ} (hq : q < 2 * n) : w.length - 1 + 1 = w.length := by
    cases w with
    | nil => exact absurd (show 2 * n = 0 from h) (by omega)
    | cons => simp
  have hb {q : ℕ} (hq : q < 2 * n) : IsEnd w (w.length - 1, false, q) ∧
      endPoint (w.length - 1, false, q) = (w.length, q) := by
    refine ⟨?_, by simp [endPoint, hlen hq]⟩
    rw [IsEnd, simpleEnds_layer_last_eq h (hlen hq)]
    exact hq
  have ha (i) (hi : i < n) :
      Joined w (w.length - 1, false, 2 * i) (w.length - 1, false, 2 * i + 1) := by
    obtain ⟨h₁, e₁⟩ := hb (q := 2 * i) (by omega)
    obtain ⟨h₂, e₂⟩ := hb (q := 2 * i + 1) (by omega)
    rw [← hχ h₂, e₂, ← (H _ (hc _)).1 i hi, ← e₁, hχ h₁]
    exact .refl _
  refine (Checks.BottomTangleArcs.isBottomTangle_iff w n).2 ⟨h, ha, fun z hz => ?_⟩
  by_contra! hn
  obtain ⟨P, side, loc, hP, hl, rfl⟩ := hz.exists_piece_endOf
  have h₁ := (H _ (hc (P.endOf side loc))).2 (fun q hq => ?_) P
    (by simpa using mem_wordPieces_of_getElem? (j := 0) hP) _ (P.pointOf_mem hl)
  · rw [← endPoint_endOf, ← Bool.not_eq_true, hχ hz] at h₁
    exact h₁ (.refl _)
  · rw [← (hb hq).2, ← Bool.not_eq_true, hχ (hb hq).1]
    intro hJ
    refine hn (q / 2) (by omega) ?_
    obtain hq' | hq' := Nat.mod_two_eq_zero_or_one q
    · rw [show 2 * (q / 2) = q by omega]
      exact hJ.symm
    · refine (ha (q / 2) (by omega)).trans _ _ _ ?_
      rw [show 2 * (q / 2) + 1 = q by omega]
      exact hJ.symm

/-! ### Bottom tangles are drawn by words -/

/-- **A word that draws a bottom tangle** in a box is one of a bottom tangle. -/
theorem isBottomTangle_of_ofRows_eq_mk (h : IsSliced w (2 * n) 0) {T : FramedTangleB n 0}
    (hT : MeetsFaces (2 * n) 0 T) (hb : T.toTangleB.IsBottom) (e : ofRows w h = mk T hT) :
    IsBottomTangle w n := by
  obtain ⟨u, v, W, hW, hp, hu, hv⟩ := exists_slabs h
  obtain rfl := List.eq_nil_of_length_eq_zero hv
  have hm := FramedHom.isClassOf_mk T ⟨rfl, rfl⟩
  rw [ofRows_eq h hp hW hu hv, ← ofClass_eq_mk hm hT.1 hT.2.1 hT, ofClass_eq_iff] at e
  obtain ⟨s, r, hr⟩ := e.symm.exists_isClassOf_reverse hm
  have hl := isPieceChain_wordPieces w 0 (2 * n) 0 h
  rw [Nat.zero_add] at hl
  rw [← flatMap_piecePictures] at hp
  replace hu : u.length = (linePoints w.length (2 * n)).length := by simpa [linePoints] using hu
  refine isBottomTangle_of_colours h fun χ hχ => ⟨fun i hi => ?_, fun hq => ?_⟩
  · obtain ⟨c, hc⟩ := hb.exists_pairColours (hr.admits_iff.1 (admits_wordClass hl hχ hW hu hp))
    have key (q) (hq : q < 2 * n) : χ (w.length, q) = c ⟨q / 2, by omega⟩ := by
      have := List.getElem_of_eq hc (i := q) (by simpa [linePoints] using hq)
      rw [getElem_pairColours _ _ _ (by omega)] at this
      simpa [linePoints] using this
    rw [key _ (by omega), key _ (by omega)]
    congr 2
    omega
  · refine eq_of_noCircles (χ' := fun _ => false) hl hχ (fun P _ => ?_) hW hu hp ⟨n, _, hr⟩ ?_ rfl
    · obtain ⟨j, s, e, t⟩ := P
      cases e <;> simp [Piece.Constant]
    · exact List.map_congr_left fun x hx => by
        obtain ⟨q, h, rfl⟩ := List.mem_map.1 hx
        exact hq q (List.mem_range.1 h)

/-- **Words of bottom tangles are the diagrams in rows of the bottom tangles in a box.** -/
theorem isBottomTangle_iff (h : IsSliced w (2 * n) 0) :
    IsBottomTangle w n ↔ ∃ (T : FramedTangleB n 0) (hT : MeetsFaces (2 * n) 0 T),
      T.toTangleB.IsBottom ∧ ofRows w h = mk T hT :=
  ⟨exists_ofRows_eq_mk, fun ⟨_, hT, hb, e⟩ => isBottomTangle_of_ofRows_eq_mk h hT hb e⟩

/-- **Every bottom tangle** in a box is drawn by a word of a bottom tangle. -/
theorem exists_isBottomTangle (hT : MeetsFaces (2 * n) 0 T) (hb : T.toTangleB.IsBottom) :
    ∃ (w : List (List Elementary)) (hw : IsBottomTangle w n), ofRows w hw.1 = mk T hT := by
  obtain ⟨w, h, e⟩ := exists_ofRows (mk T hT)
  exact ⟨w, isBottomTangle_of_ofRows_eq_mk h hT hb e, e⟩

/-- **Bottom tangles are isotopic exactly when their words differ by framed Turaev moves.** -/
theorem freeEndIsotopic_iff_sameFramed {h : IsSliced w (2 * n) 0} {h' : IsSliced w' (2 * n) 0}
    {hT : MeetsFaces (2 * n) 0 T} {hT' : MeetsFaces (2 * n) 0 T'} (hb : T.toTangleB.IsBottom)
    (hb' : T'.toTangleB.IsBottom) (e : ofRows w h = mk T hT) (e' : ofRows w' h' = mk T' hT') :
    T.FreeEndIsotopic T' ↔ SameFramed (2 * n) 0 w w' := by
  constructor
  · exact fun hi => sameFramed_of_ofRows_eq (e.trans ((Quot.sound
      ⟨n, 0, T, T', rfl, rfl, .inl hi⟩ : mk T hT = mk T' hT').trans e'.symm))
  · rintro ⟨_, _, hs⟩
    have hm := FramedHom.isClassOf_mk T ⟨hb.botWord_eq, hb.topWord_eq⟩
    have hm' := FramedHom.isClassOf_mk T' ⟨hb'.botWord_eq, hb'.topWord_eq⟩
    have hc := congrArg (framedEquiv (2 * n) 0) (Quotient.sound hs)
    have hl : ((List.finRange n).flatMap fun _ => [true, false]).length = 2 * n := by
      rw [← hb.botWord_eq]
      exact hT.1
    have := ofClass_eq_iff.1 ((ofClass_eq_mk hm hl rfl hT).trans
      ((e.symm.trans (hc.trans e')).trans (ofClass_eq_mk hm' hl rfl hT').symm))
    exact hm.freeEndIsotopic (this.eq_of_noCircles ⟨n, T, hm⟩ ▸ hm')

end FurtherNotions.UndirectedTangle
