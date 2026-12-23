/-
The numbers of crossings with a given oriented resolution under the moves of tangle codes.
-/
import Canon.Lemmas.Tangle.CodeMoves
import Canon.Lemmas.Tangle.Raw.KauffmanBracket
import Mathlib.Data.Finset.Card

/-!
# The counts of crossings under the moves of oriented tangle codes

The shifts of the complex of an oriented tangle code are made of the numbers `x` and `y` of the
crossings whose `1`-resolution, respectively `0`-resolution, respects the directions.  Whether a
resolution respects them at a crossing is read off the directions and the strand in front at that
crossing alone, so a relabelling and the flip of a triangle keep both numbers.  The crossing of a
curl at the end `d` adds one to `x` when `d` is in front and one to `y` otherwise, and the two
crossings of a bigon add one to each.

## Main results

* `TangleB.RawPD.xCount_eq_of_isoCarrying`, `TangleB.RawPD.yCount_eq_of_isoCarrying`;
* `TangleB.RawPD.xCount_eq_of_curl`, `TangleB.RawPD.yCount_eq_of_curl`;
* `TangleB.RawPD.xCount_eq_of_bigon`, `TangleB.RawPD.yCount_eq_of_bigon`;
* `TangleB.RawPD.xCount_eq_of_flipTriangle`, `TangleB.RawPD.yCount_eq_of_flipTriangle`.
-/

namespace TangleB

namespace RawPD

variable {a b : ℕ} {D D' : RawPD a b}

/-- Whether a resolution respects the directions at a crossing can be read at any one end `x` of
it: the directions at `x` and at the next end differ when `x` is resolved towards that end, and
agree otherwise. -/
theorem Orientation.out_smooth_iff (o : D.Orientation) (x : D.Crossing × ZMod 4) (r : Bool) :
    (∀ i : ZMod 4, o.out (Sum.inl (D.smooth (fun _ => r) (x.1, i))) =
        !o.out (Sum.inl (x.1, i))) ↔
      if D.isOver x = r then o.out (Sum.inl (D.rot x)) = !o.out (Sum.inl x)
      else o.out (Sum.inl (D.rot x)) = o.out (Sum.inl x) := by
  have key : ∀ (f : ZMod 4 → Bool) (u r : Bool) (j : ZMod 4), (∀ i, f (i + 2) = !f i) →
      ((∀ i : ZMod 4,
          f (if (decide (i = 1 ∨ i = 3) == u) = r then i + 1 else i - 1) = !f i) ↔
        if (decide (j = 1 ∨ j = 3) == u) = r then f (j + 1) = !f j else f (j + 1) = f j) := by
    decide +kernel
  refine Iff.trans (forall_congr' fun i => ?_)
    (key (fun j => o.out (Sum.inl (x.1, j))) (D.oddOver x.1) r x.2 fun i => o.out_opp (x.1, i))
  have e : D.smooth (fun _ => r) (x.1, i) =
      if (decide (i = 1 ∨ i = 3) == D.oddOver x.1) = r then (x.1, i + 1) else (x.1, i - 1) := rfl
  rw [e]
  by_cases h : (decide (i = 1 ∨ i = 3) == D.oddOver x.1) = r
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-- A crossing and its image under a relabelling that keeps strands in front and directions have
the same resolution respecting the directions. -/
theorem Orientation.out_smooth_map_iff (o : D.Orientation) (o' : D'.Orientation)
    {f : D.Crossing → D'.Crossing} {t : D.Crossing → ZMod 4}
    (hover : ∀ x : D.Crossing × ZMod 4, D'.isOver (f x.1, x.2 + t x.1) = D.isOver x)
    (hout : ∀ x : D.Crossing × ZMod 4,
      o'.out (Sum.inl (f x.1, x.2 + t x.1)) = o.out (Sum.inl x)) (c : D.Crossing) (r : Bool) :
    (∀ i : ZMod 4, o'.out (Sum.inl (D'.smooth (fun _ => r) (f c, i))) =
        !o'.out (Sum.inl (f c, i))) ↔
      ∀ i : ZMod 4, o.out (Sum.inl (D.smooth (fun _ => r) (c, i))) =
        !o.out (Sum.inl (c, i)) := by
  rw [o.out_smooth_iff (c, 0) r, o'.out_smooth_iff (f c, 0 + t c) r]
  rw [hover (c, 0), hout (c, 0),
    show D'.rot (f c, 0 + t c) = (f (D.rot (c, 0)).1, (D.rot (c, 0)).2 + t (D.rot (c, 0)).1) from
      Prod.ext rfl (by simp [rot, add_comm]),
    hout (D.rot (c, 0))]

/-- The crossings whose resolution `r` respects the directions are those of the code with some
crossings erased and those erased. -/
theorem card_filter_smooth_eq_add (o : D.Orientation) (o' : D'.Orientation)
    {f : D.Crossing → D'.Crossing} {t : D.Crossing → ZMod 4} (hf : Function.Injective f)
    {cs : List D'.Crossing} (hcs : ∀ c, c ∈ cs ↔ ∀ x, f x ≠ c)
    (hover : ∀ x : D.Crossing × ZMod 4, D'.isOver (f x.1, x.2 + t x.1) = D.isOver x)
    (hout : ∀ x : D.Crossing × ZMod 4,
      o'.out (Sum.inl (f x.1, x.2 + t x.1)) = o.out (Sum.inl x)) (r : Bool) :
    (Finset.univ.filter fun c : D'.Crossing => ∀ i : ZMod 4,
        o'.out (Sum.inl (D'.smooth (fun _ => r) (c, i))) = !o'.out (Sum.inl (c, i))).card =
      (Finset.univ.filter fun c : D.Crossing => ∀ i : ZMod 4,
          o.out (Sum.inl (D.smooth (fun _ => r) (c, i))) = !o.out (Sum.inl (c, i))).card +
        (cs.toFinset.filter fun c : D'.Crossing => ∀ i : ZMod 4,
          o'.out (Sum.inl (D'.smooth (fun _ => r) (c, i))) = !o'.out (Sum.inl (c, i))).card := by
  have hdisj : Disjoint (Finset.univ.image f) cs.toFinset := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
    exact (hcs _).1 (List.mem_toFinset.1 hc') x rfl
  have huniv : (Finset.univ : Finset D'.Crossing) = Finset.univ.image f ∪ cs.toFinset := by
    refine (Finset.eq_univ_of_forall fun c => ?_).symm
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
      hcs c]
    exact (Classical.em (∃ x, f x = c)).imp_right fun h x hx => h ⟨x, hx⟩
  rw [huniv, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), Finset.filter_image,
    Finset.card_image_of_injective _ hf]
  congr 1
  exact congrArg Finset.card
    (Finset.filter_congr fun c _ => o.out_smooth_map_iff o' hover hout c r)

/-- The counts are carried by a bijection that keeps strands in front and directions. -/
theorem card_filter_smooth_eq (o : D.Orientation) (o' : D'.Orientation)
    (e : D.Crossing ≃ D'.Crossing) {t : D.Crossing → ZMod 4}
    (hover : ∀ x : D.Crossing × ZMod 4, D'.isOver (e x.1, x.2 + t x.1) = D.isOver x)
    (hout : ∀ x : D.Crossing × ZMod 4,
      o'.out (Sum.inl (e x.1, x.2 + t x.1)) = o.out (Sum.inl x)) (r : Bool) :
    (Finset.univ.filter fun c : D'.Crossing => ∀ i : ZMod 4,
        o'.out (Sum.inl (D'.smooth (fun _ => r) (c, i))) = !o'.out (Sum.inl (c, i))).card =
      (Finset.univ.filter fun c : D.Crossing => ∀ i : ZMod 4,
        o.out (Sum.inl (D.smooth (fun _ => r) (c, i))) = !o.out (Sum.inl (c, i))).card := by
  rw [card_filter_smooth_eq_add o o' (f := e) e.injective (cs := [])
    (fun c => iff_of_false (List.not_mem_nil) fun h => h (e.symm c) (e.apply_symm_apply c))
    hover hout r]
  simp

/-- A relabelling keeps the number of crossings whose `1`-resolution respects the directions. -/
theorem xCount_eq_of_isoCarrying {o : D.Orientation} {o' : D'.Orientation}
    (h : IsoCarrying D D' o.out o'.out) : D'.xCount o' = D.xCount o := by
  obtain ⟨-, e, t, -, hover, hout⟩ := h
  exact card_filter_smooth_eq o o' e hover (fun x => hout (Sum.inl x)) true

/-- A relabelling keeps the number of crossings whose `0`-resolution respects the directions. -/
theorem yCount_eq_of_isoCarrying {o : D.Orientation} {o' : D'.Orientation}
    (h : IsoCarrying D D' o.out o'.out) : D'.yCount o' = D.yCount o := by
  obtain ⟨-, e, t, -, hover, hout⟩ := h
  exact card_filter_smooth_eq o o' e hover (fun x => hout (Sum.inl x)) false

/-- Moving a strand across a triangle keeps the number of crossings whose `1`-resolution respects
the directions. -/
theorem xCount_eq_of_flipTriangle {o : D.Orientation} {o' : D'.Orientation}
    {p q s : D.Crossing × ZMod 4} (h : IsoCarrying (D.flipTriangle p q s) D' o.out o'.out) :
    D'.xCount o' = D.xCount o := by
  obtain ⟨-, e, t, -, hover, hout⟩ := h
  exact card_filter_smooth_eq o o' e hover (fun x => hout (Sum.inl x)) true

/-- Moving a strand across a triangle keeps the number of crossings whose `0`-resolution respects
the directions. -/
theorem yCount_eq_of_flipTriangle {o : D.Orientation} {o' : D'.Orientation}
    {p q s : D.Crossing × ZMod 4} (h : IsoCarrying (D.flipTriangle p q s) D' o.out o'.out) :
    D'.yCount o' = D.yCount o := by
  obtain ⟨-, e, t, -, hover, hout⟩ := h
  exact card_filter_smooth_eq o o' e hover (fun x => hout (Sum.inl x)) false

variable {o : D.Orientation} {o' : D'.Orientation} {f : D.Crossing → D'.Crossing}
  {t : D.Crossing → ZMod 4}

/-- At a curl the resolution that cuts off the small circle is the one respecting the
directions. -/
theorem Orientation.out_smooth_curl_iff (o : D.Orientation) {d : D.Crossing × ZMod 4}
    (hd : D.edge (Sum.inl d) = Sum.inl (D.rot d)) (r : Bool) :
    (∀ i : ZMod 4, o.out (Sum.inl (D.smooth (fun _ => r) (d.1, i))) =
        !o.out (Sum.inl (d.1, i))) ↔
      D.isOver d = r := by
  have h := o.out_edge (Sum.inl d)
  rw [hd] at h
  rw [o.out_smooth_iff d r, h]
  split_ifs with hr
  · simp [hr]
  · simp [hr]

/-- A curl at the end `d` adds one crossing to `x` when `d` is in front. -/
theorem xCount_eq_of_curl {d : D'.Crossing × ZMod 4}
    (hd : D'.edge (Sum.inl d) = Sum.inl (D'.rot d)) (he : D'.ErasesVia [d.1] D f t)
    (hdir : ∀ x, o'.out (dartMap f t x) = o.out x) :
    D'.xCount o' = D.xCount o + if D'.isOver d = true then 1 else 0 := by
  rw [xCount, card_filter_smooth_eq_add o o' he.2.1 he.2.2.1 he.2.2.2.2
    (fun x => hdir (Sum.inl x)) true, ← xCount]
  simp [Finset.filter_singleton, apply_ite Finset.card, o'.out_smooth_curl_iff hd]

/-- A curl at the end `d` adds one crossing to `y` when `d` is behind. -/
theorem yCount_eq_of_curl {d : D'.Crossing × ZMod 4}
    (hd : D'.edge (Sum.inl d) = Sum.inl (D'.rot d)) (he : D'.ErasesVia [d.1] D f t)
    (hdir : ∀ x, o'.out (dartMap f t x) = o.out x) :
    D'.yCount o' = D.yCount o + if D'.isOver d = true then 0 else 1 := by
  rw [yCount, card_filter_smooth_eq_add o o' he.2.1 he.2.2.1 he.2.2.2.2
    (fun x => hdir (Sum.inl x)) false, ← yCount]
  simp [Finset.filter_singleton, apply_ite Finset.card, o'.out_smooth_curl_iff hd]
  cases D'.isOver d <;> rfl

/-- At a bigon the two crossings have different resolutions respecting the directions. -/
theorem Orientation.out_smooth_bigon_iff (o : D.Orientation) {p q : D.Crossing × ZMod 4}
    (h₁ : D.edge (Sum.inl (D.rot p)) = Sum.inl q) (h₂ : D.edge (Sum.inl (D.rot q)) = Sum.inl p)
    (hp : D.isOver p = true) (hq : D.isOver q = false) (r : Bool) :
    (∀ i : ZMod 4, o.out (Sum.inl (D.smooth (fun _ => r) (q.1, i))) =
        !o.out (Sum.inl (q.1, i))) ↔
      ¬∀ i : ZMod 4, o.out (Sum.inl (D.smooth (fun _ => r) (p.1, i))) =
        !o.out (Sum.inl (p.1, i)) := by
  have e₁ := o.out_edge (Sum.inl (D.rot p))
  rw [h₁] at e₁
  have e₂ := o.out_edge (Sum.inl (D.rot q))
  rw [h₂] at e₂
  rw [o.out_smooth_iff p r, o.out_smooth_iff q r, hp, hq, e₁, e₂]
  cases r <;> cases o.out (Sum.inl (D.rot p)) <;> cases o.out (Sum.inl (D.rot q)) <;> decide

/-- The two crossings of a bigon add one to the count of either resolution. -/
theorem card_filter_smooth_bigon (o : D.Orientation) {p q : D.Crossing × ZMod 4}
    (h₁ : D.edge (Sum.inl (D.rot p)) = Sum.inl q)
    (h₂ : D.edge (Sum.inl (D.rot q)) = Sum.inl p) (hp : D.isOver p = true)
    (hq : D.isOver q = false) (r : Bool) :
    (([p.1, q.1] : List D.Crossing).toFinset.filter fun c => ∀ i : ZMod 4,
      o.out (Sum.inl (D.smooth (fun _ => r) (c, i))) = !o.out (Sum.inl (c, i))).card = 1 := by
  have h := o.out_smooth_bigon_iff h₁ h₂ hp hq r
  rw [show ([p.1, q.1] : List D.Crossing).toFinset = {p.1, q.1} by simp, Finset.card_eq_one]
  by_cases hP : ∀ i : ZMod 4, o.out (Sum.inl (D.smooth (fun _ => r) (p.1, i))) =
      !o.out (Sum.inl (p.1, i))
  · refine ⟨p.1, ?_⟩
    rw [Finset.filter_insert, if_pos hP, Finset.filter_singleton, if_neg (fun hQ => h.1 hQ hP)]
    rfl
  · refine ⟨q.1, ?_⟩
    rw [Finset.filter_insert, if_neg hP, Finset.filter_singleton, if_pos (h.2 hP)]

/-- A bigon adds one crossing to `x`. -/
theorem xCount_eq_of_bigon {p q : D'.Crossing × ZMod 4}
    (h₁ : D'.edge (Sum.inl (D'.rot p)) = Sum.inl q)
    (h₂ : D'.edge (Sum.inl (D'.rot q)) = Sum.inl p) (hp : D'.isOver p = true)
    (hq : D'.isOver q = false) (he : D'.ErasesVia [p.1, q.1] D f t)
    (hdir : ∀ x, o'.out (dartMap f t x) = o.out x) :
    D'.xCount o' = D.xCount o + 1 := by
  rw [xCount, card_filter_smooth_eq_add o o' he.2.1 he.2.2.1 he.2.2.2.2
    (fun x => hdir (Sum.inl x)) true, ← xCount, card_filter_smooth_bigon o' h₁ h₂ hp hq]

/-- A bigon adds one crossing to `y`. -/
theorem yCount_eq_of_bigon {p q : D'.Crossing × ZMod 4}
    (h₁ : D'.edge (Sum.inl (D'.rot p)) = Sum.inl q)
    (h₂ : D'.edge (Sum.inl (D'.rot q)) = Sum.inl p) (hp : D'.isOver p = true)
    (hq : D'.isOver q = false) (he : D'.ErasesVia [p.1, q.1] D f t)
    (hdir : ∀ x, o'.out (dartMap f t x) = o.out x) :
    D'.yCount o' = D.yCount o + 1 := by
  rw [yCount, card_filter_smooth_eq_add o o' he.2.1 he.2.2.1 he.2.2.2.2
    (fun x => hdir (Sum.inl x)) false, ← yCount, card_filter_smooth_bigon o' h₁ h₂ hp hq]

end RawPD

end TangleB
