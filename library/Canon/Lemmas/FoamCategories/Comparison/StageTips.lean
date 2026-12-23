/-
Where the strands of a stage begin and end.
-/
import Canon.Lemmas.FoamCategories.Comparison.StageMarks

/-!
# Where the strands of a stage begin and end

No mark is the top of two straight strands or at the top of one and born, and with crossings of
forward strands only, a backward strand leaves a layer straight or is born there; dually at the
bottom.

* `FoamCat.map_stageMarkPairs`: a component of the pairs of marks.
* `FoamCat.nodup_layerMarks`: places on one side of their layers have different marks.
* `FoamCat.nodup_tops`, `FoamCat.nodup_bottoms`: **the ends of straight strands and turns**.
* `FoamCat.mem_tops`, `FoamCat.mem_bottoms`: **every backward mark is one of them**.
-/

namespace FoamCat

open Diagram.Layered

variable {n : ℕ}

namespace TokenLayer

/-- A piece at a place of the top or of the bottom is straight or the middle. -/
theorem exists_pieceEnd (l : TokenLayer n) (e : End l) :
    ∃ (j : Index l) (b : Fin (pieceEnds l j)), pieceEnd l j b = e :=
  ⟨_, _, ((bijective_pieceEnd l).2 e).choose_spec⟩

/-- The top ends of the straight strands and the backward strands born are different places at
the top. -/
theorem nodup_rightEnds (l : TokenLayer n) :
    ((straightEnds l).map Prod.fst ++ (splitEnds l).map Prod.snd).Nodup ∧
      ∀ e ∈ (straightEnds l).map Prod.fst ++ (splitEnds l).map Prod.snd, e.isRight := by
  obtain ⟨p, f | z | z | c, q⟩ := l
  · exact f.elim
  all_goals
    refine ⟨?_, ?_⟩
    · simp only [straightEnds, splitEnds, List.map_append, List.map_map, apply_ite (List.map _),
        List.map_cons, List.map_nil]
      (try split_ifs) <;> simp [List.nodup_append, pieceEnd, coreEnd, List.nodup_map_iff_inj_on,
        List.Nodup.filter _ (List.nodup_finRange _), Fin.ext_iff, tokensOut] <;> grind
    · simp only [straightEnds, splitEnds, List.map_append, List.map_map, apply_ite (List.map _),
        List.map_cons, List.map_nil]
      (try split_ifs) <;> simp [pieceEnd, coreEnd]

/-- The bottom ends of the straight strands and the backward strands that die are different places
at the bottom. -/
theorem nodup_leftEnds (l : TokenLayer n) :
    ((straightEnds l).map Prod.snd ++ (mergeEnds l).map Prod.snd).Nodup ∧
      ∀ e ∈ (straightEnds l).map Prod.snd ++ (mergeEnds l).map Prod.snd, e.isLeft := by
  obtain ⟨p, f | z | z | c, q⟩ := l
  · exact f.elim
  all_goals
    refine ⟨?_, ?_⟩
    · simp only [straightEnds, mergeEnds, List.map_append, List.map_map, apply_ite (List.map _),
        List.map_cons, List.map_nil]
      (try split_ifs) <;> simp [List.nodup_append, pieceEnd, coreEnd, List.nodup_map_iff_inj_on,
        List.Nodup.filter _ (List.nodup_finRange _), Fin.ext_iff, tokensIn] <;> grind
    · simp only [straightEnds, mergeEnds, List.map_append, List.map_map, apply_ite (List.map _),
        List.map_cons, List.map_nil]
      (try split_ifs) <;> simp [pieceEnd, coreEnd]

/-- A backward strand at the top is straight or born there. -/
theorem mem_rightEnds (l : TokenLayer n)
    (hl : ∀ p x y o q, l = (p, Piece.cross x y o, q) → x.forward = true ∧ y.forward = true)
    {e : End l} {z : Strand n} (he : e.isRight) (hz : endToken l e = some z)
    (hb : z.forward = false) :
    e ∈ (straightEnds l).map Prod.fst ++ (splitEnds l).map Prod.snd := by
  obtain ⟨j, b, rfl⟩ := exists_pieceEnd l e
  rcases j with i | i | ⟨⟩
  · change Fin 2 at b
    fin_cases b <;> simp [pieceEnd] at he
    have hi : l.1[i] = some z := Eq.trans (by
      simp [pieceEnd, endToken, cod, List.getElem_append]) hz
    exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map.2
      ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, by simp [hi]⟩, rfl⟩), rfl⟩)
  · change Fin 2 at b
    fin_cases b <;> simp [pieceEnd] at he
    have hi : l.2.2[i] = some z := Eq.trans (by
      simp [pieceEnd, endToken, cod, List.getElem_append, Nat.add_assoc]) hz
    exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_append_right _ (List.mem_map.2
      ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, by simp [hi]⟩, rfl⟩), rfl⟩)
  · obtain ⟨p, f | w | w | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    · change Fin 3 at b
      fin_cases b <;> simp [pieceEnd, coreEnd, endToken, cod, tokensOut] at he hz
    · change Fin 3 at b
      cases hw : w.forward <;> fin_cases b <;>
        simp [pieceEnd, coreEnd, endToken, cod, tokensOut] at he hz <;> subst hz <;>
        simp [hw] at hb <;> simp [splitEnds, hw, coreEnd, pieceEnd]
    · obtain ⟨hx, hy⟩ := hl p x y o q rfl
      change Fin 4 at b
      fin_cases b <;> simp [pieceEnd, coreEnd, endToken, cod, tokensOut] at he hz <;> subst hz <;>
        simp [hx, hy] at hb

/-- A backward strand at the bottom is straight or dies there. -/
theorem mem_leftEnds (l : TokenLayer n)
    (hl : ∀ p x y o q, l = (p, Piece.cross x y o, q) → x.forward = true ∧ y.forward = true)
    {e : End l} {z : Strand n} (he : e.isLeft) (hz : endToken l e = some z)
    (hb : z.forward = false) :
    e ∈ (straightEnds l).map Prod.snd ++ (mergeEnds l).map Prod.snd := by
  obtain ⟨j, b, rfl⟩ := exists_pieceEnd l e
  rcases j with i | i | ⟨⟩
  · change Fin 2 at b
    fin_cases b <;> simp [pieceEnd] at he
    have hi : l.1[i] = some z := Eq.trans (by
      simp [pieceEnd, endToken, dom, List.getElem_append]) hz
    exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map.2
      ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, by simp [hi]⟩, rfl⟩), rfl⟩)
  · change Fin 2 at b
    fin_cases b <;> simp [pieceEnd] at he
    have hi : l.2.2[i] = some z := Eq.trans (by
      simp [pieceEnd, endToken, dom, List.getElem_append, Nat.add_assoc]) hz
    exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_append_right _ (List.mem_map.2
      ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, by simp [hi]⟩, rfl⟩), rfl⟩)
  · obtain ⟨p, f | w | w | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    · change Fin 3 at b
      cases hw : w.forward <;> fin_cases b <;>
        simp [pieceEnd, coreEnd, endToken, dom, tokensIn] at he hz <;> subst hz <;>
        simp [hw] at hb <;> simp [mergeEnds, hw, coreEnd, pieceEnd]
    · change Fin 3 at b
      fin_cases b <;> simp [pieceEnd, coreEnd, endToken, dom, tokensIn] at he hz
    · obtain ⟨hx, hy⟩ := hl p x y o q rfl
      change Fin 4 at b
      fin_cases b <;> simp [pieceEnd, coreEnd, endToken, dom, tokensIn] at he hz <;> subst hz <;>
        simp [hx, hy] at hb

end TokenLayer

variable {u v : List (Option (Strand n))} {ls : List (TokenLayer n)} (h : IsTokenPath u ls v)

/-- The marks of some places of each layer. -/
abbrev layerMarks (E : ∀ l : TokenLayer n, List (TokenLayer.End l)) : List (StageMark u ls) :=
  (List.finRange ls.length).flatMap fun i : Fin ls.length =>
    (E ls[(i : ℕ)]).map (layerMark h i)

/-- **Places on one side of their layers have different marks.** -/
theorem nodup_layerMarks {E : ∀ l : TokenLayer n, List (TokenLayer.End l)} (side : Bool)
    (hE : ∀ l, (E l).Nodup) (hside : ∀ l, ∀ e ∈ E l, e.isRight = side) :
    (layerMarks h E).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i _ => (List.nodup_map_iff_inj_on (hE _)).2 fun e he e' he' q =>
    ?_, ?_⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.1 (layerMark_injective h (x := ⟨i, e⟩) (y := ⟨i, e'⟩) q
      ((hside _ e he).trans (hside _ e' he').symm))).2
  · refine (List.nodup_finRange _).imp fun {i i'} hne x hx hx' => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e', he', q⟩ := List.mem_map.1 hx'
    exact hne (congrArg Sigma.fst (layerMark_injective h (x := ⟨i', e'⟩) (y := ⟨i, e⟩) q
      ((hside _ e' he').trans (hside _ e he).symm))).symm

variable {f : ∀ l : TokenLayer n, List (TokenLayer.End l × TokenLayer.End l)}

/-- A component of the pairs of marks. -/
theorem map_stageMarkPairs
    (hf : ∀ l, ∀ p ∈ f l, (TokenLayer.endToken l p.1).isSome ∧ (TokenLayer.endToken l p.2).isSome)
    (pr : ∀ {α : Type}, α × α → α)
    (hpr : ∀ {α β : Type} (g : α → β) (p : α × α), pr (Prod.map g g p) = g (pr p)) :
    ((stageMarkPairs h f).map pr).map Subtype.val =
      layerMarks h fun l => (f l).map pr := by
  rw [stageMarkPairs, List.map_map, List.map_filterMap]
  refine (List.filterMap_congr (g := fun p => some (pr p)) fun p hp => ?_).trans ?_
  · obtain ⟨i, -, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    simp only [markToken_layerMark, hf _ a ha, and_self, dif_pos, Option.map_some,
      Option.some.injEq]
    exact (hpr Subtype.val _).symm
  · rw [List.filterMap_eq_map', layerMarks, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun a _ => hpr _ a

/-- The ends of straight strands and of turns carry strands. -/
theorem isSome_pairEnds (l : TokenLayer n) :
    (∀ p ∈ TokenLayer.straightEnds l,
      (TokenLayer.endToken l p.1).isSome ∧ (TokenLayer.endToken l p.2).isSome) ∧
    (∀ p ∈ TokenLayer.splitEnds l,
      (TokenLayer.endToken l p.1).isSome ∧ (TokenLayer.endToken l p.2).isSome) ∧
    ∀ p ∈ TokenLayer.mergeEnds l,
      (TokenLayer.endToken l p.1).isSome ∧ (TokenLayer.endToken l p.2).isSome := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨z, h₁, h₂⟩ := TokenLayer.endToken_straightEnds hp
    simp [h₁, h₂]
  · obtain ⟨z, -, h₁, h₂⟩ := TokenLayer.endToken_splitEnds hp
    simp [h₁, h₂]
  · obtain ⟨z, -, h₁, h₂⟩ := TokenLayer.endToken_mergeEnds hp
    simp [h₁, h₂]

/-- **The tops of straight strands and the backward strands born are different marks.** -/
theorem nodup_tops : ((stageMarkPairs h TokenLayer.straightEnds).map Prod.fst ++
    (stageMarkPairs h TokenLayer.splitEnds).map Prod.snd).Nodup := by
  refine List.Nodup.of_map Subtype.val ?_
  rw [List.map_append,
    map_stageMarkPairs h (fun l => (isSome_pairEnds l).1) Prod.fst fun _ _ => rfl,
    map_stageMarkPairs h (fun l => (isSome_pairEnds l).2.1) Prod.snd fun _ _ => rfl]
  refine (List.flatMap_append_perm _ _ _).nodup_iff.2 ?_
  simp only [← List.map_append]
  exact nodup_layerMarks h true (fun l => (TokenLayer.nodup_rightEnds l).1)
    fun l e he => (TokenLayer.nodup_rightEnds l).2 e he

/-- **The bottoms of straight strands and the backward strands that die are different marks.** -/
theorem nodup_bottoms : ((stageMarkPairs h TokenLayer.straightEnds).map Prod.snd ++
    (stageMarkPairs h TokenLayer.mergeEnds).map Prod.snd).Nodup := by
  refine List.Nodup.of_map Subtype.val ?_
  rw [List.map_append,
    map_stageMarkPairs h (fun l => (isSome_pairEnds l).1) Prod.snd fun _ _ => rfl,
    map_stageMarkPairs h (fun l => (isSome_pairEnds l).2.2) Prod.snd fun _ _ => rfl]
  refine (List.flatMap_append_perm _ _ _).nodup_iff.2 ?_
  have := nodup_layerMarks h false
    (E := fun l => (TokenLayer.straightEnds l).map Prod.snd ++
      (TokenLayer.mergeEnds l).map Prod.snd)
    (fun l => (TokenLayer.nodup_leftEnds l).1) fun l e he => by
      have := (TokenLayer.nodup_leftEnds l).2 e he
      rcases e with e | e <;> simp at this ⊢
  simp only [layerMarks, List.map_append] at this
  exact this

variable (hfwd : ∀ p x y o q, ((p, Piece.cross x y o, q) : TokenLayer n) ∈ ls →
  x.forward = true ∧ y.forward = true)

include hfwd

/-- **A backward mark is the top of a straight strand or born**, if the first word has no
strands. -/
theorem mem_tops (hu : ∀ t ∈ u, t = none) {x : SomeMark u ls}
    (hx : (markStrand x).forward = false) :
    x ∈ (stageMarkPairs h TokenLayer.straightEnds).map Prod.fst ++
      (stageMarkPairs h TokenLayer.splitEnds).map Prod.snd := by
  refine (List.mem_map_of_injective Subtype.val_injective).1 ?_
  rw [List.map_append,
    map_stageMarkPairs h (fun l => (isSome_pairEnds l).1) Prod.fst fun _ _ => rfl,
    map_stageMarkPairs h (fun l => (isSome_pairEnds l).2.1) Prod.snd fun _ _ => rfl]
  refine (List.flatMap_append_perm _ _ _).mem_iff.2 ?_
  obtain ⟨⟨i, e⟩, he, hxe⟩ := (exists_isRight_iff h x.1).2 fun h0 => by
    have hs := x.2
    obtain ⟨⟨r, a⟩, hh⟩ := x
    obtain rfl : r = 0 := Fin.ext h0
    have hnone := hu (markToken (⟨0, a⟩ : StageMark u ls)) (by
      simp [markToken, tokensAt]; exact List.getElem_mem _)
    simp [hnone] at hs
  refine List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩
  rw [← List.map_append]
  refine List.mem_map.2 ⟨e, TokenLayer.mem_rightEnds _ (fun p x y o q hl => hfwd p x y o q
    (hl ▸ List.getElem_mem _)) he (z := markStrand x) ?_ hx, hxe⟩
  rw [← markToken_layerMark h i e, show layerMark h i e = x.1 from hxe]
  exact markToken_eq x

/-- **A backward mark is the bottom of a straight strand or dies**, if the last word has no
strands. -/
theorem mem_bottoms (hv : ∀ t ∈ v, t = none) {x : SomeMark u ls}
    (hx : (markStrand x).forward = false) :
    x ∈ (stageMarkPairs h TokenLayer.straightEnds).map Prod.snd ++
      (stageMarkPairs h TokenLayer.mergeEnds).map Prod.snd := by
  refine (List.mem_map_of_injective Subtype.val_injective).1 ?_
  rw [List.map_append,
    map_stageMarkPairs h (fun l => (isSome_pairEnds l).1) Prod.snd fun _ _ => rfl,
    map_stageMarkPairs h (fun l => (isSome_pairEnds l).2.2) Prod.snd fun _ _ => rfl]
  refine (List.flatMap_append_perm _ _ _).mem_iff.2 ?_
  obtain ⟨⟨i, e⟩, he, hxe⟩ := (exists_isLeft_iff h x.1).2 fun h0 => by
    have hs := x.2
    obtain ⟨⟨r, a⟩, hh⟩ := x
    obtain rfl : r = Fin.last _ := Fin.ext h0
    have hnone := hv (markToken (⟨Fin.last _, a⟩ : StageMark u ls)) (by
      simp [markToken, tokensAt_length h, List.getElem_mem])
    simp [hnone] at hs
  refine List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩
  rw [← List.map_append]
  refine List.mem_map.2 ⟨e, TokenLayer.mem_leftEnds _ (fun p x y o q hl => hfwd p x y o q
    (hl ▸ List.getElem_mem _)) he (z := markStrand x) ?_ hx, hxe⟩
  rw [← markToken_layerMark h i e, show layerMark h i e = x.1 from hxe]
  exact markToken_eq x

end FoamCat
