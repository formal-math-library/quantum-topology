/-
The official handle slides between the trisection data of markings are the slides of the markings.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.Slide
import Canon.Lemmas.HandleCalculus.CCC.Marking.Value
import Canon.Lemmas.Links2.Proofs.Trisection.MarkingBigon

/-!
# Slides of markings and of trisection data

In a slide of a marking `HandleCalculus.Marking` a curve gets a further crossing beside each
crossing of another curve of its colour, in one block and in the same order. In the lists of a
trisection datum, which are compared up to rotation, the block may come last, and an official handle
slide may run along the other curve in either direction. The official handle slides between the
trisection data of two markings are therefore the slides of the markings, their curves being read
from suitable points and the curve over which is slid in a suitable direction.

## Main results

* `Published2.Links.Trisection.isHandleSlide_markingCode_iff`: the slides agree.
-/

open HandleCalculus Published2.TrisectionCode

noncomputable section

namespace Published2.Links.Trisection

variable {I : Type*} {col : I → Fin 3} {X Y : Type} {g : ℕ}

/-- A bijection keeps and reflects rotations. -/
private theorem isRotated_map_iff (f : X ≃ Y) {l l' : List X} :
    (l.map f).IsRotated (l'.map f) ↔ l.IsRotated l' := by
  refine ⟨fun ⟨n, h⟩ => ⟨n, ?_⟩, fun h => h.map f⟩
  rw [← List.map_rotate] at h
  exact List.map_injective_iff.2 f.injective h

/-- Rotated lists stay so when their entries are replaced by lists. -/
private theorem isRotated_flatMap {l l' : List X} (h : l.IsRotated l') (f : X → List Y) :
    (l.flatMap f).IsRotated (l'.flatMap f) := by
  obtain ⟨n, rfl⟩ := h
  conv_lhs => rw [← List.take_append_drop (n % l.length) l, List.flatMap_append]
  rw [List.rotate_eq_drop_append_take_mod, List.flatMap_append]
  exact List.isRotated_append

open Classical in
/-- An old crossing and, if it lies on the curve over which is slid, the new one beside it. -/
private def beside (M : Marking col X) (old new : X → Y) (v : List X) (ε : ℤˣ) (x : X) : List Y :=
  if x ∈ v then if M.sign x = ε then [old x, new x] else [new x, old x] else [old x]

private theorem mem_beside {M : Marking col X} {old new : X → Y} {v : List X} {ε : ℤˣ} {x : X}
    {y : Y} : y ∈ beside M old new v ε x ↔ y = old x ∨ x ∈ v ∧ y = new x := by
  unfold beside
  split_ifs with h1 h2 <;> simp [h1, or_comm]

private theorem flip_flip (M : Marking col X) (j : I) : (M.flip j).flip j = M := by
  refine (Marking.mk.injEq ..).mpr ⟨rfl, rfl, funext₂ fun x c => ?_, funext fun x => ?_⟩
  · by_cases h : M.curve x c = j
    · exact (if_pos h).trans ((congrArg Neg.neg (if_pos h)).trans (neg_neg _))
    · exact (if_neg h).trans (if_neg h)
  · by_cases h : M.On x j
    · exact (if_pos h).trans ((congrArg Neg.neg (if_pos h)).trans (neg_neg _))
    · exact (if_neg h).trans (if_neg h)

variable [Finite X] [Finite Y]

/-- The conditions of the official handle slides on the lists of two markings. -/
@[mk_iff]
private structure SlideLists (M : Marking col X) (N : Marking col Y) (i j : I) (δ ε : ℤˣ)
    (u v : List X) (old new : X → Y) : Prop where
  sign_old : ∀ x, N.sign (old x) = M.sign x
  sign_new : ∀ x ∈ v, N.sign (new x) = δ * M.sign x
  left : (M.curveList i).IsRotated u
  right : (M.curveList j).IsRotated v
  slid : (N.curveList i).IsRotated (u.map old ++ (if δ = 1 then v else v.reverse).map new)
  same : ∀ k, col k = col i → k ≠ i → (N.curveList k).IsRotated ((M.curveList k).map old)
  other : ∀ k, col k ≠ col i → (N.curveList k).IsRotated ((M.curveList k).flatMap
    (beside M old new v (if col k = col i + 1 then ε else -ε)))

/-- The official handle slides of the data of markings, in terms of the lists of the markings. -/
private theorem isHandleSlide_iff_lists (M : Marking col X) (N : Marking col Y)
    (e : ∀ c, {i // col i = c} ↪ Fin g) {c : Fin 3} (i j : {i // col i = c}) :
    TrisectionCode.IsHandleSlide (markingCode M e) (markingCode N e) c (e c i) (e c j) ↔
      i ≠ j ∧ ∃ δ ε u v old new, SlideLists M N i.1 j.1 δ ε u v old new := by
  set p := codeCrossing M e
  set q := codeCrossing N e
  have hM : ∀ {c} (k : {i // col i = c}),
      M.curveList k = (crossings (markingCode M e) c (e c k)).map p := fun k =>
    (map_crossings M e k).symm
  have hN : ∀ {c} (k : {i // col i = c}),
      N.curveList k = (crossings (markingCode N e) c (e c k)).map q := fun k =>
    (map_crossings N e k).symm
  have key : ∀ {d : Fin 3} (R : Fin g → Prop)
      (F : List (Crossing (markingCode M e)) → List (Crossing (markingCode N e)))
      (F' : List X → List Y), F [] = [] → (∀ l, F' (l.map p) = (F l).map q) →
      ((∀ k, R k → (crossings (markingCode N e) d k).IsRotated
          (F (crossings (markingCode M e) d k))) ↔
        ∀ k (hk : col k = d), R (e d ⟨k, hk⟩) →
          (N.curveList k).IsRotated (F' (M.curveList k))) := by
    intro d R F F' h0 hF
    constructor
    · intro h k hk hR
      rw [hN ⟨k, hk⟩, hM ⟨k, hk⟩, hF]
      exact (h _ hR).map q
    · intro h k hR
      by_cases hk : ∃ k', e d k' = k
      · obtain ⟨⟨k', hk'⟩, rfl⟩ := hk
        have := h k' hk' hR
        rwa [hN ⟨k', hk'⟩, hM ⟨k', hk'⟩, hF, isRotated_map_iff] at this
      · rw [crossings_eq_nil N e hk, crossings_eq_nil M e hk, h0]
  refine and_congr (e c).injective.ne_iff (exists_congr fun δ => exists_congr fun ε => ?_)
  rw [(List.map_surjective_iff.2 p.surjective).exists]
  refine exists_congr fun u => ?_
  rw [(List.map_surjective_iff.2 p.surjective).exists]
  refine exists_congr fun v => ?_
  rw [(p.arrowCongr q).surjective.exists]
  refine exists_congr fun old => ?_
  rw [(p.arrowCongr q).surjective.exists]
  refine exists_congr fun new => ?_
  rw [slideLists_iff]
  have hmap : ∀ (f : Crossing (markingCode M e) → Crossing (markingCode N e))
      (l : List (Crossing (markingCode M e))),
      (l.map p).map (p.arrowCongr q f) = (l.map f).map q := fun f l => by
    simp [List.map_map, Function.comp_def]
  refine and_congr ?_ <| and_congr ?_ <| and_congr ?_ <| and_congr ?_ <| and_congr ?_ <|
    and_congr ?_ ?_
  · exact p.forall_congr fun x => by simp [sign_markingCode, p, q]
  · rw [List.forall_mem_map]
    exact forall₂_congr fun x _ => by simp [sign_markingCode, p, q]
  · rw [hM i, isRotated_map_iff]
  · rw [hM j, isRotated_map_iff]
  · rw [hN i, hmap, ← List.map_reverse, ← apply_ite (List.map p), hmap, ← List.map_append,
      isRotated_map_iff]
  · refine (key _ (List.map old) _ rfl (hmap old)).trans (forall_congr' fun k => ?_)
    simp [i.2, Subtype.ext_iff]
  · have hside : ∀ ε (l : List (Crossing (markingCode M e))), (l.map p).flatMap
        (beside M (p.arrowCongr q old) (p.arrowCongr q new) (v.map p) ε) =
          (l.flatMap (doubled old new v ε)).map q := fun ε l => by
      rw [List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun x _ => ?_
      rw [beside, doubled, sign_markingCode]
      have hx : p x ∈ v.map p ↔ x ∈ v := List.mem_map_of_injective p.injective
      by_cases h : x ∈ v
      · rw [if_pos (hx.2 h), if_pos h, apply_ite (List.map q)]
        simp [p]
      · rw [if_neg (mt hx.1 h), if_neg h]
        simp
    have key' := fun d ε => key (d := d) (fun _ => True) _ _ rfl (hside ε)
    simp only [forall_true_left] at key'
    rw [key', key']
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rw [i.2] at hk ⊢
      have h : col k = c + 1 ∨ col k = c + 2 := by omega
      rcases h with h | h
      · rw [if_pos h]
        exact h1 k h
      · rw [if_neg fun h' => ?_]
        · exact h2 k h
        · omega
    · refine fun h => ⟨fun k hk => ?_, fun k hk => ?_⟩
      · have := h k (by rw [i.2]; omega)
        rwa [if_pos (by rw [i.2]; omega)] at this
      · have := h k (by rw [i.2]; omega)
        rwa [if_neg (by rw [i.2]; omega)] at this

namespace SlideLists

variable {M : Marking col X} {N : Marking col Y} {i j : I} {δ ε : ℤˣ} {u v : List X}
  {old new : X → Y}

private theorem on_old_of (h : SlideLists M N i j δ ε u v old new) {x : X} {k : I}
    (hx : M.On x k) : N.On (old x) k := by
  rw [← Marking.mem_curveList] at hx ⊢
  by_cases hk : k = i
  · subst hk
    rw [h.slid.mem_iff]
    exact List.mem_append_left _ (List.mem_map_of_mem (h.left.mem_iff.1 hx))
  by_cases hc : col k = col i
  · rw [(h.same k hc hk).mem_iff]
    exact List.mem_map_of_mem hx
  · rw [(h.other k hc).mem_iff]
    exact List.mem_flatMap.2 ⟨x, hx, mem_beside.2 (.inl rfl)⟩

private theorem on_new_of (h : SlideLists M N i j δ ε u v old new) {x : X} (hx : M.On x j) :
    N.On (new x) i ∧ ∀ k, M.On x k → col k ≠ col i → N.On (new x) k := by
  have hv := h.right.mem_iff.1 (Marking.mem_curveList.2 hx)
  refine ⟨?_, fun k hk hc => ?_⟩
  · rw [← Marking.mem_curveList, h.slid.mem_iff]
    refine List.mem_append_right _ (List.mem_map_of_mem ?_)
    split_ifs
    exacts [hv, List.mem_reverse.2 hv]
  · rw [← Marking.mem_curveList, (h.other k hc).mem_iff]
    exact List.mem_flatMap.2 ⟨x, Marking.mem_curveList.2 hk, mem_beside.2 (.inr ⟨hv, rfl⟩)⟩

private theorem miss_old (h : SlideLists M N i j δ ε u v old new) (x : X) :
    N.miss (old x) = M.miss x := by
  by_contra hne
  have := (h.on_old_of (Marking.on_curve hne)).1
  rw [M.col_curve _ _ hne] at this
  exact this rfl

private theorem curve_old (h : SlideLists M N i j δ ε u v old new) {x : X} {d : Fin 3}
    (hd : d ≠ M.miss x) : N.curve (old x) d = M.curve x d := by
  have := (h.on_old_of (Marking.on_curve hd)).2
  rwa [M.col_curve _ _ hd] at this

private theorem on_old (h : SlideLists M N i j δ ε u v old new) {x : X} {k : I} :
    N.On (old x) k ↔ M.On x k := by
  simp only [Marking.On, h.miss_old]
  exact and_congr_right fun hc => by rw [h.curve_old hc]

private theorem miss_new (h : SlideLists M N i j δ ε u v old new) {x : X} (hx : M.On x j) :
    N.miss (new x) = M.miss x := by
  by_contra hne
  obtain ⟨h1, h2⟩ := h.on_new_of hx
  by_cases hi : N.miss (new x) = col i
  · exact h1.1 hi.symm
  · have := (h2 _ (Marking.on_curve hne) (by rwa [M.col_curve _ _ hne])).1
    rw [M.col_curve _ _ hne] at this
    exact this rfl

/-- What holds along the list of a curve holds for crossings that follow one another on it. -/
private theorem of_pairwise {R : X → X → Prop} {k : I} (h : (M.curveList k).Pairwise R) {x y : X}
    (hx : M.On x k) (hy : M.On y k) (hxy : M.pos x k < M.pos y k) : R x y := by
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (Marking.mem_curveList.2 hx)
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem (Marking.mem_curveList.2 hy)
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact List.pairwise_iff_getElem.1 h a b ha hb hab
  · exact absurd hxy (lt_irrefl _)
  · exact absurd hxy
      (List.pairwise_iff_getElem.1 Marking.pairwise_curveList b a hb ha hab).not_gt

/-- The order of an old and a new crossing on a curve of another colour. -/
private theorem side_iff {s ε : ℤˣ} {m a b : Fin 3} (ham : a ≠ m) (hbm : b ≠ m) (hba : b ≠ a) :
    ((decide (ε = 1) = decide (s = 1)) ↔ a = m + 1) ↔ s = if b = a + 1 then ε else -ε := by
  have h : a = m + 1 ↔ b = a + 1 := by omega
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl <;>
    by_cases hb : b = a + 1 <;> simp [h, hb]

/-- Markings whose lists differ as in an official slide are related by a slide after a change of
the points from which the curves are read. -/
private theorem exists_isSlide (h : SlideLists M N i j 1 ε u v old new) (hij : i ≠ j)
    (hcol : col i = col j) : ∃ M' N', IsRebased M M' ∧ IsRebased N N' ∧
      M'.IsSlide N' i j (decide (ε = 1)) old new := by
  classical
  obtain ⟨M', hM, hML⟩ := exists_isRebased M
    (L := fun k => if k = i then u else if k = j then v else M.curveList k) fun k => by
      split_ifs with h1 h2
      exacts [h1 ▸ h.left.symm, h2 ▸ h.right.symm, .refl _]
  have hMi : M'.curveList i = u := (hML i).trans (if_pos rfl)
  have hMj : M'.curveList j = v := ((hML j).trans (if_neg hij.symm)).trans (if_pos rfl)
  have hMk : ∀ k, col k ≠ col i → M'.curveList k = M.curveList k := fun k hk => by
    rw [hML, if_neg (by rintro rfl; exact hk rfl), if_neg (by rintro rfl; exact hk hcol.symm)]
  obtain ⟨N', hN, hNL⟩ := exists_isRebased N
    (L := fun k => if k = i then u.map old ++ v.map new else if col k = col i then
      (M'.curveList k).map old else (M'.curveList k).flatMap
        (beside M old new v (if col k = col i + 1 then ε else -ε))) fun k => by
      by_cases h1 : k = i
      · subst h1
        simpa using h.slid.symm
      by_cases h2 : col k = col i
      · rw [if_neg h1, if_pos h2]
        exact ((hM.isRotated k).map old).trans (h.same k h2 h1).symm
      · rw [if_neg h1, if_neg h2, hMk k h2]
        exact (h.other k h2).symm
  have hMon : ∀ {x k}, M'.On x k ↔ M.On x k := by
    simp [Marking.On, hM.miss_eq, hM.curve_eq]
  have hNon : ∀ {x k}, N'.On x k ↔ N.On x k := by
    simp [Marking.On, hN.miss_eq, hN.curve_eq]
  have hpi := Marking.pairwise_curveList (M := N') (i := i)
  rw [hNL, if_pos rfl, List.pairwise_append, List.pairwise_map, List.pairwise_map, ← hMi, ← hMj]
    at hpi
  have hpos : ∀ k x y, M'.On x k → M'.On y k → M'.pos x k < M'.pos y k →
      N'.pos (old x) k < N'.pos (old y) k := fun k x y hx hy hxy => by
    have hp := Marking.pairwise_curveList (M := N') (i := k)
    by_cases h1 : k = i
    · subst h1
      exact of_pairwise hpi.1 hx hy hxy
    by_cases h2 : col k = col i
    · rw [hNL, if_neg h1, if_pos h2, List.pairwise_map] at hp
      exact of_pairwise hp hx hy hxy
    · rw [hNL, if_neg h1, if_neg h2, List.pairwise_flatMap] at hp
      exact of_pairwise hp.2 hx hy hxy _ (mem_beside.2 (.inl rfl)) _ (mem_beside.2 (.inl rfl))
  have hnew : ∀ p q, M'.On p j → M'.On q j → M'.pos p j < M'.pos q j →
      N'.pos (new p) i < N'.pos (new q) i := fun p q => of_pairwise hpi.2.1
  have hbefore : ∀ x q, M'.On x i → M'.On q j → N'.pos (old x) i < N'.pos (new q) i :=
    fun x q hx hq => hpi.2.2 _ (List.mem_map_of_mem (Marking.mem_curveList.2 hx)) _
      (List.mem_map_of_mem (Marking.mem_curveList.2 hq))
  have hside : ∀ q d, M'.On q j → d ≠ M'.miss q → d ≠ col i →
      N'.Adjacent (old q) (new q) (M'.curve q d) ∧ (N'.time (old q) d < N'.time (new q) d ↔
        ((decide (ε = 1) = decide (M'.sign q = 1)) ↔ col i = M'.miss q + 1)) := by
    intro q d hq hd hdi
    have hk := M'.col_curve q d hd
    have hqk := Marking.mem_curveList.2 (Marking.on_curve hd)
    have hp := Marking.pairwise_curveList (M := N') (i := M'.curve q d)
    have hl := hNL (M'.curve q d)
    obtain ⟨a, b, hab⟩ := List.append_of_mem hqk
    have hqv : q ∈ v := hMj ▸ Marking.mem_curveList.2 hq
    rw [if_neg (by rintro e; exact hdi (by rw [← hk, e])), hk, if_neg hdi, hab, List.flatMap_append,
      List.flatMap_cons, beside, if_pos hqv, ← hM.sign_eq] at hl
    rw [side_iff (hcol ▸ hq.1) hd hdi]
    by_cases hs : M'.sign q = if d = col i + 1 then ε else -ε
    · rw [if_pos hs] at hl
      refine ⟨adjacent_of_curveList hl, iff_of_true ?_ hs⟩
      simpa [Marking.pos, hk] using pos_lt_of_curveList hl
    · rw [if_neg hs] at hl
      refine ⟨fun z hz => (adjacent_of_curveList hl z hz).symm, iff_of_false ?_ hs⟩
      simpa [Marking.pos, hk] using (pos_lt_of_curveList hl).le
  have hold : ∀ {x k}, N'.On (old x) k ↔ M'.On x k := hNon.trans (h.on_old.trans hMon.symm)
  have hnewOn : ∀ {q}, M'.On q j → N'.On (new q) i := fun hq =>
    hNon.2 (h.on_new_of (hMon.1 hq)).1
  have hsucc : ∀ m : Fin 3, m + 1 ≠ m := by decide
  have hne : ∀ {x q}, M'.On q j → old x ≠ new q := fun {x q} hq e =>
    (hbefore x q (hold.1 (e ▸ hnewOn hq)) hq).ne (by rw [e])
  refine ⟨M', N', hM, hN, hij, hcol, ⟨?_, fun y => ?_⟩, fun x => ?_, fun q hq => ?_, fun x => ?_,
    fun q hq => ?_, fun x d hd => ?_, fun q hq => ?_, fun q d hq hd hdi => ?_, hpos, hnew,
    fun x p q hx hp _ hlt => hlt.1.not_gt (hbefore x p hx hp),
    fun q d hq hd hdi => (hside q d hq hd hdi).1, fun q d hq hd hdi => (hside q d hq hd hdi).2⟩
  · rintro (x | ⟨q, hq⟩) (y | ⟨r, hr⟩) hxy
    · replace hxy : old x = old y := hxy
      have hx := Marking.on_curve (hsucc (M'.miss x))
      have hy := hold.1 (hxy ▸ hold.2 hx)
      by_contra hne
      rcases lt_or_gt_of_ne fun e => hne (congrArg Sum.inl (hx.pos_inj hy e)) with hlt | hlt
      · exact (hpos _ _ _ hx hy hlt).ne (by rw [hxy])
      · exact (hpos _ _ _ hy hx hlt).ne (by rw [hxy])
    · exact absurd hxy (hne hr)
    · exact absurd hxy.symm (hne hq)
    · replace hxy : new q = new r := hxy
      by_contra hne
      rcases lt_or_gt_of_ne fun e => hne (congrArg Sum.inr (Subtype.ext (hq.pos_inj hr e)))
        with hlt | hlt
      · exact (hnew _ _ hq hr hlt).ne (by rw [hxy])
      · exact (hnew _ _ hr hq hlt).ne (by rw [hxy])
  · have hy := Marking.mem_curveList.2 (Marking.on_curve (hsucc (N'.miss y)))
    have hq : ∀ {q}, q ∈ v → M'.On q j := fun hq => Marking.mem_curveList.1 (hMj ▸ hq)
    rw [hNL] at hy
    split_ifs at hy
    · rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exacts [⟨.inl x, rfl⟩, ⟨.inr ⟨x, hq hx⟩, rfl⟩]
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨.inl x, rfl⟩
    all_goals
      obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 hy
      rcases mem_beside.1 hx with rfl | ⟨hv, rfl⟩
      exacts [⟨.inl x, rfl⟩, ⟨.inr ⟨x, hq hv⟩, rfl⟩]
  · rw [hN.miss_eq, hM.miss_eq, h.miss_old]
  · rw [hN.miss_eq, hM.miss_eq, h.miss_new (hMon.1 hq)]
  · rw [hN.sign_eq, hM.sign_eq, h.sign_old]
  · rw [hN.sign_eq, hM.sign_eq, h.sign_new q (hMj ▸ Marking.mem_curveList.2 hq), one_mul]
  · rw [hN.curve_eq, hM.curve_eq]
    exact h.curve_old (hM.miss_eq ▸ hd)
  · exact (hnewOn hq).2
  · rw [hM.miss_eq] at hd
    rw [hN.curve_eq, hM.curve_eq]
    have := ((h.on_new_of (hMon.1 hq)).2 _ (Marking.on_curve hd) (by rwa [M.col_curve _ _ hd])).2
    rwa [M.col_curve _ _ hd] at this

/-- The lists of markings that are related by a slide, read from other points. -/
private theorem of_isSlide {M' : Marking col X} {N' : Marking col Y} (hM : IsRebased M M')
    (hN : IsRebased N N') {left : Bool} (h : M'.IsSlide N' i j left old new) :
    ∃ ε u v, SlideLists M N i j 1 ε u v old new := by
  classical
  obtain ⟨ε, rfl⟩ : ∃ ε : ℤˣ, decide (ε = 1) = left :=
    ⟨if left then 1 else -1, by cases left <;> decide⟩
  obtain ⟨a, b, hab, hl⟩ := h.exists_curveList_slid
  refine ⟨ε, b ++ a, M'.curveList j, fun x => ?_, fun x hx => ?_,
    (hM.isRotated i).symm.trans (hab ▸ List.isRotated_append), (hM.isRotated j).symm,
    (hN.isRotated i).symm.trans ?_, fun k hk hki => (hN.isRotated k).symm.trans ?_,
    fun k hk => (hN.isRotated k).symm.trans ?_⟩
  · rw [← hN.sign_eq, ← hM.sign_eq, h.sign_old]
  · rw [← hN.sign_eq, ← hM.sign_eq, h.sign_mate x (Marking.mem_curveList.1 hx), one_mul]
  · rw [hl, if_pos rfl, List.map_append, ← List.append_assoc, List.append_assoc (b.map old)]
    exact List.isRotated_append
  · rw [h.curveList_other hk hki]
    exact (hM.isRotated k).map old
  · rw [h.curveList_eq_flatMap hk]
    refine .trans ?_ (isRotated_flatMap (hM.isRotated k) _)
    rw [List.flatMap_congr fun x hx => ?_]
    have hx := Marking.mem_curveList.1 hx
    unfold Marking.IsSlide.pieces beside
    by_cases hj : M'.On x j
    · rw [if_pos hj, if_pos (Marking.mem_curveList.2 hj), ← hM.sign_eq]
      exact if_congr (side_iff (h.col_eq ▸ hj.1) hx.1 hk) rfl rfl
    · rw [if_neg hj, if_neg (mt Marking.mem_curveList.1 hj)]

/-- The lists after reversing the curve over which is slid. -/
private theorem flip (h : SlideLists M N i j δ ε u v old new) (hij : i ≠ j)
    (hcol : col i = col j) :
    SlideLists (M.flip j) (N.flip j) i j (-δ) (-ε) u v.reverse old new := by
  classical
  have hv : ∀ {x}, x ∈ v ↔ M.On x j := h.right.mem_iff.symm.trans Marking.mem_curveList
  refine ⟨fun x => ?_, fun x hx => ?_, ?_, ?_, ?_, fun k hk hki => ?_, fun k hk => ?_⟩
  · simp only [Marking.flip, h.on_old, h.sign_old]
  · have hx := hv.1 (List.mem_reverse.1 hx)
    have hi := (h.on_new_of hx).1
    have hj : ¬ N.On (new x) j := fun hj => hij (by rw [← hi.2, hcol, hj.2])
    simp only [Marking.flip, if_pos hx, if_neg hj, h.sign_new x (hv.2 hx), neg_mul_neg]
  · rw [Marking.curveList_flip, if_neg hij]
    exact h.left
  · rw [Marking.curveList_flip, if_pos rfl]
    exact h.right.reverse
  · have e : (if -δ = 1 then v.reverse else v.reverse.reverse) =
        if δ = 1 then v else v.reverse := by
      rcases Int.units_eq_one_or δ with rfl | rfl <;> simp
    rw [Marking.curveList_flip, if_neg hij, e]
    exact h.slid
  · rw [Marking.curveList_flip, Marking.curveList_flip]
    split_ifs
    · rw [List.map_reverse]
      exact (h.same k hk hki).reverse
    · exact h.same k hk hki
  · have hkj : k ≠ j := by
      rintro rfl
      exact hk hcol.symm
    have e : beside (M.flip j) old new v.reverse (if col k = col i + 1 then -ε else - -ε) =
        beside M old new v (if col k = col i + 1 then ε else -ε) := by
      funext x
      by_cases hx : x ∈ v
      · have hs : (M.flip j).sign x = -M.sign x := if_pos (hv.1 hx)
        simp only [beside, List.mem_reverse, hx, hs, if_true]
        rw [← apply_ite Neg.neg]
        exact if_congr neg_inj rfl rfl
      · simp [beside, hx]
    rw [Marking.curveList_flip, Marking.curveList_flip, if_neg hkj, if_neg hkj, e]
    exact h.other k hk

end SlideLists

/-- **Slides.**  The trisection datum of a marking `N` arises from that of `M` by an official handle
slide exactly when `N` is `M` with one curve slid over another one, the curves being read from
suitable points and the curve over which is slid in a suitable direction. -/
theorem isHandleSlide_markingCode_iff (M : Marking col X) (N : Marking col Y)
    (e : ∀ c, {i // col i = c} ↪ Fin g) {c : Fin 3} (i j : {i // col i = c}) :
    TrisectionCode.IsHandleSlide (markingCode M e) (markingCode N e) c (e c i) (e c j) ↔
      ∃ M' N' left old mate, (IsRebased M M' ∧ IsRebased N N' ∨
        IsRebased (M.flip j) M' ∧ IsRebased (N.flip j) N') ∧
          M'.IsSlide N' i j left old mate := by
  have hcol : col i = col j := i.2.trans j.2.symm
  rw [isHandleSlide_iff_lists]
  constructor
  · rintro ⟨hij, δ, ε, u, v, old, new, h⟩
    have hij := Subtype.coe_injective.ne hij
    rcases Int.units_eq_one_or δ with rfl | rfl
    · obtain ⟨M', N', hM, hN, hs⟩ := h.exists_isSlide hij hcol
      exact ⟨M', N', _, _, _, .inl ⟨hM, hN⟩, hs⟩
    · have h := h.flip hij hcol
      rw [neg_neg] at h
      obtain ⟨M', N', hM, hN, hs⟩ := h.exists_isSlide hij hcol
      exact ⟨M', N', _, _, _, .inr ⟨hM, hN⟩, hs⟩
  · rintro ⟨M', N', left, old, mate, ⟨hM, hN⟩ | ⟨hM, hN⟩, hs⟩ <;>
      obtain ⟨ε, u, v, h⟩ := SlideLists.of_isSlide hM hN hs <;>
      refine ⟨fun e => hs.ne (congrArg _ e), ?_⟩
    · exact ⟨_, _, _, _, _, _, h⟩
    · have h := h.flip hs.ne hcol
      rw [flip_flip, flip_flip] at h
      exact ⟨_, _, _, _, _, _, h⟩

end Published2.Links.Trisection
