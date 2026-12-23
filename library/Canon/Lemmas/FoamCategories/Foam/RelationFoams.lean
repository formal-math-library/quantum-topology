/-
The relations of sl_n foams are relations between foams.
-/
import Canon.Lemmas.FoamCategories.Foamation.NestedBlisters
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.BraidDown
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.TripleTerms

/-!
# The relations of `sl_n` foams are relations between foams

A member of `foamRel` between two webs counts only if it is a span of foams between them. Out of
a sequence with labels at most `n` and between webs that do not lead to the zero object every
member is one, whatever sheets stand beside the foams of the relation.

* `FoamCat.isotopyRel_subset`, …, `FoamCat.pitchforkRel_subset`: the families.
* `FoamCat.foamRel_subset`: all relations.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

section Range

/-- The labels that a relation names in a sequence with labels at most `n`. -/
theorem le_of_mem_of_eraseZeros {s L A R : List ℕ} (hs : ∀ a ∈ s, a ≤ n)
    (h : some s = some (eraseZeros (L ++ A ++ R))) {a : ℕ} (ha : a ∈ A) : a ≤ n := by
  obtain rfl | h₀ := Nat.eq_zero_or_pos a
  · exact n.zero_le
  · exact hs a (by simp [Option.some.inj h, eraseZeros, ha, h₀.ne'])

/-- A web above a split. -/
theorem wordAct_ne_none_of_split {w : List WebStep} {o : Option (List ℕ)} (L : List ℕ) (a b : ℕ)
    (R : List ℕ) (ho : o = some (eraseZeros (L ++ [a + b] ++ R)))
    (h : wordAct (webAct n) (w ++ splitWord L a b) o ≠ none) :
    wordAct (webAct n) w (some (eraseZeros (L ++ [a, b] ++ R))) ≠ none := by
  rwa [wordAct_append, wordAct_splitWord' L a b R ho] at h

/-- The labels of a merge in a web that does not lead to the zero object add up to at most `n`. -/
theorem wordAct_ne_none_of_merge {w : List WebStep} {o : Option (List ℕ)} (L : List ℕ) {a b : ℕ}
    (R : List ℕ) (ho : o = some (eraseZeros (L ++ [a, b] ++ R))) (ha : a ≤ n) (hb : b ≤ n)
    (h : wordAct (webAct n) (w ++ mergeWord L a b) o ≠ none) :
    a + b ≤ n ∧ wordAct (webAct n) w (some (eraseZeros (L ++ [a + b] ++ R))) ≠ none := by
  suffices hab : a + b ≤ n by
    rw [wordAct_append, wordAct_mergeWord' L a b R ho hab] at h
    exact ⟨hab, h⟩
  by_cases h₀ : a = 0 ∨ b = 0
  · omega
  · rw [wordAct_append] at h
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1
      (show wordAct (webAct n) (mergeWord L a b) o ≠ none from fun e => h (by simp [e]))
    obtain ⟨ha₀, hb₀⟩ := not_or.1 h₀
    exact (Vertex.fits_of_act (n := n) (.merge a b) (A := eraseZeros L) (B := eraseZeros R)
      (t := t) (by simpa [ho, mergeWord, h₀, Vertex.step, Vertex.input, eraseZeros_cons, ha₀, hb₀,
        eraseZeros_append] using ht)).1.2.2

/-- The labels of two merges, the right one first. -/
theorem add_le_of_mergeRight {o : Option (List ℕ)} {L : List ℕ} {a b c : ℕ} {R : List ℕ}
    (ho : o = some (eraseZeros (L ++ [a, b, c] ++ R))) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (h : wordAct (webAct n) (mergeRight L a b c) o ≠ none) : a + b + c ≤ n := by
  have h₁ := wordAct_ne_none_of_merge (L ++ [a]) R (by simpa using ho) hb hc h
  have h₂ := wordAct_ne_none_of_merge (w := []) L R (by simp) ha h₁.1 h₁.2
  omega

/-- The labels of two merges, the left one first. -/
theorem add_le_of_mergeLeft {o : Option (List ℕ)} {L : List ℕ} {a b c : ℕ} {R : List ℕ}
    (ho : o = some (eraseZeros (L ++ [a, b, c] ++ R))) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (h : wordAct (webAct n) (mergeLeft L a b c) o ≠ none) : a + b + c ≤ n := by
  have h₁ := wordAct_ne_none_of_merge L (c :: R) (by simpa using ho) ha hb h
  exact (wordAct_ne_none_of_merge (w := []) L R (by simp) h₁.1 hc h₁.2).1

end Range

section Isotopy

/-- Two vertices on distant edges fit when their web does not lead to the zero object. -/
theorem fits_of_interchange {u v : Vertex} {M p : List ℕ}
    (h : wordAct (webAct n) (FoamPiece.interchange u M v).bottom
      (some (FoamPiece.interchange u M v).source) = some p) :
    u.Fits n ∧ v.Fits n ∧ p = u.output ++ M ++ v.output := by
  obtain ⟨hv, h'⟩ := Vertex.fits_of_acts (n := n) (v := v) (l := u.step 0) (A := u.input ++ M)
    (B := []) (t := p) (by simpa [FoamPiece.bottom, FoamPiece.source] using h)
  obtain ⟨hu, hp⟩ := u.fits_of_act (n := n) (A := []) (B := M ++ v.output) (t := p)
    (by simpa using h')
  exact ⟨hu, hv, by simpa using hp⟩

/-- Two vertices on distant edges in the other order. -/
theorem fits_of_interchangeInv {u v : Vertex} {M p : List ℕ}
    (h : wordAct (webAct n) (FoamPiece.interchangeInv u M v).bottom
      (some (FoamPiece.interchangeInv u M v).source) = some p) :
    u.Fits n ∧ v.Fits n ∧ p = u.output ++ M ++ v.output := by
  obtain ⟨hu, h'⟩ := Vertex.fits_of_acts (n := n) (v := u)
    (l := v.step (u.output.length + M.length)) (A := []) (B := M ++ v.input) (t := p)
    (by simpa [FoamPiece.bottom, FoamPiece.source] using h)
  obtain ⟨hv, hp⟩ := v.fits_of_act (n := n) (A := u.output ++ M) (B := []) (t := p)
    (by simpa using h')
  exact ⟨hu, hv, by simpa using hp⟩

/-- The two webs of a piece end at the same labels when neither leads to the zero object. -/
theorem FoamPiece.act_bottom_eq_act_top (π : FoamPiece) {p q : List ℕ}
    (hp : wordAct (webAct n) π.bottom (some π.source) = some p)
    (hq : wordAct (webAct n) π.top (some π.source) = some q) : p = q := by
  cases π with
  | interchange u M v => rw [(fits_of_interchange hp).2.2, (fits_of_interchangeInv hq).2.2]
  | interchangeInv u M v => rw [(fits_of_interchange hq).2.2, (fits_of_interchangeInv hp).2.2]
  | _ =>
    simp [bottom, top, source, webAct, WebStep.apply, WebStep.mergeLabels, WebStep.splitLabels,
      Option.bind_eq_some_iff, ite_eq_iff] at hp hq
    grind

/-- A piece between identity sheets, given by the action of its two webs. -/
theorem gen_mem {π : FoamPiece} {p : List ℕ}
    (hb : wordAct (webAct n) π.bottom (some π.source) = some p)
    (ht : wordAct (webAct n) π.top (some π.source) = some p) (L R : List ℕ) :
    FreeAlgebra.ι k ([], (⟨L, π, R⟩ : FoamGen), []) ∈ foamCells k n (some (L ++ π.source ++ R))
      (π.bottom.map (WebStep.shift L.length)) (π.top.map (WebStep.shift L.length)) :=
  ι_mem_cells ⟨rfl, (wordAct_map_shift hb L R).trans (wordAct_map_shift ht L R).symm,
    by simp [FoamGen.dom], by simp [FoamGen.cod, isDiag_nil_iff]⟩

/-- The exchanges of two distant vertices cancel, as foams. -/
theorem interchange_cancel_mem (L M R : List ℕ) (u v : Vertex) :
    let g : FoamGen := ⟨L, .interchange u M v, R⟩
    let g' : FoamGen := ⟨L, .interchangeInv u M v, R⟩
    (wordAct (webAct n) g.dom g.reg ≠ none →
      FreeAlgebra.ι k ([], g, []) * FreeAlgebra.ι k ([], g', []) - 1 ∈
        foamCells k n g.reg g.dom g.dom) ∧
    (wordAct (webAct n) g.cod g.reg ≠ none →
      FreeAlgebra.ι k ([], g', []) * FreeAlgebra.ι k ([], g, []) - 1 ∈
        foamCells k n g.reg g.cod g.cod) := by
  intro g g'
  have key (hu : u.Fits n) (hv : v.Fits n) : FreeAlgebra.ι k ([], g, []) ∈
        foamCells k n g.reg g.dom g.cod ∧ FreeAlgebra.ι k ([], g', []) ∈
          foamCells k n g.reg g.cod g.dom := by
    simpa [FoamGen.reg, FoamGen.dom, FoamGen.cod, FoamPiece.source, FoamPiece.bottom,
      FoamPiece.top, Vertex.shift_step, g, g', Nat.add_assoc] using
      interchange_gen_mem (k := k) L M R (u.fits_iff.1 hu) (v.fits_iff.1 hv)
  constructor <;> intro h <;> obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h
  · obtain ⟨p, hp, -⟩ := g.piece.exists_local ht
    obtain ⟨hu, hv, -⟩ := fits_of_interchange hp
    exact sub_mem (mul_mem_cells (key hu hv).1 (key hu hv).2) (one_mem_cells _ _)
  · obtain ⟨p, hp, -⟩ := g.piece.exists_local_top ht
    obtain ⟨hu, hv, -⟩ := fits_of_interchangeInv hp
    exact sub_mem (mul_mem_cells (key hu hv).2 (key hu hv).1) (one_mem_cells _ _)

/-- A piece slides past a vertex on its left, as foams. -/
theorem slideLeft_sub_mem (L : List ℕ) (w : Vertex) (M : List ℕ) (π : FoamPiece) (R : List ℕ)
    (hx : wordAct (webAct n) (w.step L.length ::
        π.bottom.map (WebStep.shift (L.length + w.input.length + M.length)))
      (some (L ++ w.input ++ M ++ π.source ++ R)) ≠ none)
    (hy : wordAct (webAct n) (π.top.map (WebStep.shift (L.length + w.output.length + M.length)) ++
        [w.step L.length]) (some (L ++ w.input ++ M ++ π.source ++ R)) ≠ none) :
    FreeAlgebra.ι k ([w.step L.length], (⟨L ++ w.input ++ M, π, R⟩ : FoamGen), []) *
          slideLeftVertex k n L w M R π.top π.source -
        slideLeftVertex k n L w M R π.bottom π.source *
          FreeAlgebra.ι k ([], (⟨L ++ w.output ++ M, π, R⟩ : FoamGen), [w.step L.length]) ∈
      foamCells k n (some (L ++ w.input ++ M ++ π.source ++ R))
        (w.step L.length :: π.bottom.map (WebStep.shift (L.length + w.input.length + M.length)))
        (π.top.map (WebStep.shift (L.length + w.output.length + M.length)) ++
          [w.step L.length]) := by
  have e (l : List ℕ) : L.length + l.length + M.length = (L ++ l ++ M).length := by
    simp [Nat.add_assoc]
  simp only [e] at hx hy ⊢
  obtain ⟨t', hx⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨t, ht, ht'⟩ := exists_of_wordAct_cons hx
  obtain ⟨p, hp, rfl⟩ := π.exists_local ht
  have hw : w.Fits n := (w.fits_of_act (A := L) (B := M ++ p ++ R) (by simpa using ht')).1
  have act (r : List ℕ) : webAct n (w.step L.length) (some (L ++ w.input ++ M ++ r ++ R)) =
      some (L ++ w.output ++ M ++ r ++ R) := by
    simpa using hw.act L (M ++ r ++ R)
  obtain ⟨t₃, hy⟩ := Option.ne_none_iff_exists'.1 hy
  rw [wordAct_append, wordAct_cons, wordAct_nil, act] at hy
  obtain ⟨q, hq, rfl⟩ := π.exists_local_top hy
  obtain rfl := π.act_bottom_eq_act_top hp hq
  refine sub_mem (mul_mem_cells (y := w.step L.length ::
    π.top.map (WebStep.shift (L ++ w.input ++ M).length)) ?_ ?_) (mul_mem_cells
    (y := π.bottom.map (WebStep.shift (L ++ w.output ++ M).length) ++ [w.step L.length]) ?_ ?_)
  · simpa using whisk_mem [w.step L.length] [] (gen_mem hp hq (L ++ w.input ++ M) R) rfl rfl rfl
  · simpa [e] using slideLeftVertex_mem (k := k) L w M R hw hq
  · simpa [e] using slideLeftVertex_mem (k := k) L w M R hw hp
  · simpa using whisk_mem [] [w.step L.length] (gen_mem hp hq (L ++ w.output ++ M) R)
      (o := some (L ++ w.input ++ M ++ π.source ++ R)) (act π.source) rfl rfl

/-- A piece slides past a vertex on its right, as foams. -/
theorem slideRight_sub_mem (L : List ℕ) (π : FoamPiece) (M : List ℕ) (w : Vertex) (R : List ℕ)
    (hx : wordAct (webAct n)
        (w.step (L.length + (stateAfter n π.bottom π.source).length + M.length) ::
          π.bottom.map (WebStep.shift L.length))
      (some (L ++ π.source ++ M ++ w.input ++ R)) ≠ none)
    (hy : wordAct (webAct n) (π.top.map (WebStep.shift L.length) ++
        [w.step (L.length + π.source.length + M.length)])
      (some (L ++ π.source ++ M ++ w.input ++ R)) ≠ none) :
    FreeAlgebra.ι k ([w.step (L.length + (stateAfter n π.bottom π.source).length + M.length)],
            (⟨L, π, M ++ w.input ++ R⟩ : FoamGen), []) *
          slideRightVertex k n L M w R π.top π.source -
        slideRightVertex k n L M w R π.bottom π.source *
          FreeAlgebra.ι k ([], (⟨L, π, M ++ w.output ++ R⟩ : FoamGen),
            [w.step (L.length + π.source.length + M.length)]) ∈
      foamCells k n (some (L ++ π.source ++ M ++ w.input ++ R))
        (w.step (L.length + (stateAfter n π.bottom π.source).length + M.length) ::
          π.bottom.map (WebStep.shift L.length))
        (π.top.map (WebStep.shift L.length) ++
          [w.step (L.length + π.source.length + M.length)]) := by
  have e (l : List ℕ) : L.length + l.length + M.length = (L ++ l ++ M).length := by
    simp [Nat.add_assoc]
  simp only [e] at hx hy ⊢
  obtain ⟨t', hx⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨t, ht, ht'⟩ := exists_of_wordAct_cons hx
  obtain ⟨p, hp, rfl⟩ := π.exists_local (B := M ++ w.input ++ R) (by simpa using ht)
  rw [stateAfter_eq hp] at *
  have hw : w.Fits n := (w.fits_of_act (A := L ++ p ++ M) (B := R) (by simpa using ht')).1
  have act (r : List ℕ) : webAct n (w.step (L ++ r ++ M).length)
      (some (L ++ r ++ M ++ w.input ++ R)) = some (L ++ r ++ M ++ w.output ++ R) :=
    hw.act (L ++ r ++ M) R
  obtain ⟨t₃, hy⟩ := Option.ne_none_iff_exists'.1 hy
  rw [wordAct_append, wordAct_cons, wordAct_nil, act] at hy
  obtain ⟨q, hq, rfl⟩ := π.exists_local_top (B := M ++ w.output ++ R) (by simpa using hy)
  obtain rfl := π.act_bottom_eq_act_top hp hq
  refine sub_mem (mul_mem_cells (y := w.step (L ++ p ++ M).length ::
    π.top.map (WebStep.shift L.length)) ?_ ?_) (mul_mem_cells
    (y := π.bottom.map (WebStep.shift L.length) ++ [w.step (L ++ π.source ++ M).length]) ?_ ?_)
  · simpa using whisk_mem [w.step (L ++ p ++ M).length] [] (gen_mem hp hq L (M ++ w.input ++ R))
      rfl rfl rfl
  · simpa [e] using slideRightVertex_mem (k := k) L M w R hw hq
  · simpa [e] using slideRightVertex_mem (k := k) L M w R hw hp
  · simpa using whisk_mem [] [w.step (L ++ π.source ++ M).length]
      (gen_mem hp hq L (M ++ w.output ++ R))
      (o := some (L ++ π.source ++ M ++ w.input ++ R)) ((act π.source).trans (by simp)) rfl rfl

section

variable (L : List ℕ) (a b c : ℕ) (R : List ℕ)

/-- The other mate of a seam crossing of splits goes from the right merges to the left merges. -/
theorem mergeAssocAlt_mem (h : a + b + c ≤ n) :
    mergeAssocAlt k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b, c] ++ R)))
      (mergeRight L a b c) (mergeLeft L a b c) := by
  unfold mergeAssocAlt
  refine mul_mem_cells (y := mergeWord L a (b + c) ++ splitWord L a (b + c) ++ mergeLeft L a b c)
    (mul_mem_cells (y := mergeRight L a b c ++ splitRight L a b c ++ mergeLeft L a b c)
      (mul_mem_cells (y := mergeRight L a b c ++ splitLeft L a b c ++ mergeLeft L a b c)
        (mul_mem_cells (y := mergeRight L a b c ++ splitWord L a b ++ mergeWord L a b)
          ?_ ?_) ?_) ?_) ?_
  · exact placed_mem _ _ (pieceCell_zip_mem L a b (c :: R) (by omega))
      (o' := some (eraseZeros (L ++ [a, b] ++ (c :: R)))) (by simp) (by simp) (by simp)
  · exact placed_mem _ _ (pieceCell_zip_mem L (a + b) c R h)
      (wordAct_mergeWord' L a b (c :: R) (o := some (eraseZeros (L ++ [a, b, c] ++ R))) (by simp)
        (by omega) |>.trans (by simp))
      (by simp) (by simp [splitLeft, mergeLeft])
  · exact placed_mem _ _ (pieceCell_assoc_mem L a b c R) (wordAct_mergeLeft L a b c R h)
      (by simp) (by simp)
  · refine placed_mem _ _ (pieceCell_cap_mem (L ++ [a]) b c R (by omega)) ?_
      (by simp [mergeRight, splitRight]) (by simp)
    rw [wordAct_append, wordAct_mergeLeft L a b c R h, add_assoc, wordAct_splitWord]
    simp
  · exact placed_mem [] _ (pieceCell_cap_mem L a (b + c) R (by omega))
      ((wordAct_mergeLeft L a b c R h).trans (by simp [add_assoc])) (by simp) (by simp)

/-- The other mate of a reverse seam crossing of splits goes from the left merges to the right
merges. -/
theorem mergeCoassocAlt_mem (h : a + b + c ≤ n) :
    mergeCoassocAlt k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b, c] ++ R)))
      (mergeLeft L a b c) (mergeRight L a b c) := by
  unfold mergeCoassocAlt
  refine mul_mem_cells (y := mergeWord L (a + b) c ++ splitWord L (a + b) c ++ mergeRight L a b c)
    (mul_mem_cells (y := mergeLeft L a b c ++ splitLeft L a b c ++ mergeRight L a b c)
      (mul_mem_cells (y := mergeLeft L a b c ++ splitRight L a b c ++ mergeRight L a b c)
        (mul_mem_cells (y := mergeLeft L a b c ++ splitWord (L ++ [a]) b c ++
          mergeWord (L ++ [a]) b c) ?_ ?_) ?_) ?_) ?_
  · exact placed_mem _ _ (pieceCell_zip_mem (L ++ [a]) b c R (by omega))
      (o' := some (eraseZeros ((L ++ [a]) ++ [b, c] ++ R))) (by simp) (by simp) (by simp)
  · exact placed_mem _ _ (pieceCell_zip_mem L a (b + c) R (by omega))
      (wordAct_mergeWord' (L ++ [a]) b c R (o := some (eraseZeros (L ++ [a, b, c] ++ R))) (by simp)
        (by omega) |>.trans (by simp))
      (by simp) (by simp [splitRight, mergeRight])
  · exact placed_mem _ _ (pieceCell_coassoc_mem L a b c R) (wordAct_mergeRight L a b c R h)
      (by simp) (by simp)
  · refine placed_mem _ _ (pieceCell_cap_mem L a b (c :: R) (by omega)) ?_
      (by simp [mergeLeft, splitLeft]) (by simp)
    rw [wordAct_append, wordAct_mergeRight L a b c R h, wordAct_splitWord]
    simp
  · exact placed_mem [] _ (pieceCell_cap_mem L (a + b) c R h) (wordAct_mergeRight L a b c R h)
      (by simp) (by simp)

end

variable {s : List ℕ} {x y : List WebStep}

/-- The isotopies are relations between foams. -/
theorem isotopyRel_subset (hs : ∀ a ∈ s, a ≤ n) (hx : wordAct (webAct n) x (some s) ≠ none)
    (hy : wordAct (webAct n) y (some s) ≠ none) :
    isotopyRel k n (some s) x y ⊆ foamCells k n (some s) x y := by
  rintro ρ (⟨L, a, b, R, ho, rfl, rfl, h⟩ | ⟨L, a, b, R, ho, rfl, rfl, h⟩ |
    ⟨L, u, M, v, R, ho, h⟩ | ⟨L, w, M, π, R, ho, rfl, rfl, rfl⟩ |
    ⟨L, π, M, w, R, ho, rfl, rfl, rfl⟩ | ⟨L, a, b, c, R, ho, h⟩)
  · have hab : a + b ≤ n := (wordAct_ne_none_of_merge (w := []) L R ho
      (le_of_mem_of_eraseZeros hs ho (by simp)) (le_of_mem_of_eraseZeros hs ho (by simp)) hx).1
    have hm := wordAct_mergeWord' L a b R ho hab
    rcases h with rfl | rfl
    · exact sub_mem (mul_mem_cells
        (placed_mem (Y := mergeWord L a b ++ splitWord L a b ++ mergeWord L a b) [] _
          (pieceCell_cup_mem L a b R hab) hm (by simp) (by simp))
        (placed_mem _ [] (pieceCell_unzip_mem L a b R hab) ho (by simp) (by simp)))
        (one_mem_cells _ _)
    · exact sub_mem (mul_mem_cells
        (placed_mem (Y := mergeWord L a b ++ splitWord L a b ++ mergeWord L a b) _ []
          (pieceCell_zip_mem L a b R hab) ho (by simp) (by simp))
        (placed_mem [] _ (pieceCell_cap_mem L a b R hab) hm (by simp) (by simp)))
        (one_mem_cells _ _)
  · have hab : a + b ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
    have hm := wordAct_splitWord' (n := n) L a b R ho
    rcases h with rfl | rfl
    · exact sub_mem (mul_mem_cells
        (placed_mem (Y := splitWord L a b ++ mergeWord L a b ++ splitWord L a b) _ []
          (pieceCell_cup_mem L a b R hab) ho (by simp) (by simp))
        (placed_mem [] _ (pieceCell_unzip_mem L a b R hab) hm (by simp) (by simp)))
        (one_mem_cells _ _)
    · exact sub_mem (mul_mem_cells
        (placed_mem (Y := splitWord L a b ++ mergeWord L a b ++ splitWord L a b) [] _
          (pieceCell_zip_mem L a b R hab) hm (by simp) (by simp))
        (placed_mem _ [] (pieceCell_cap_mem L a b R hab) ho (by simp) (by simp)))
        (one_mem_cells _ _)
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ho ▸ (interchange_cancel_mem L M R u v).1 (ho ▸ hx)
    · exact ho ▸ (interchange_cancel_mem L M R u v).2 (ho ▸ hx)
  · exact ho ▸ slideLeft_sub_mem L w M π R (ho ▸ hx) (ho ▸ hy)
  · exact ho ▸ slideRight_sub_mem L π M w R (ho ▸ hx) (ho ▸ hy)
  · have ha : a ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
    have hb : b ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
    have hc : c ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have h := add_le_of_mergeRight ho ha hb hc hx
      exact ho ▸ sub_mem (mergeAssoc_mem L a b c R h) (mergeAssocAlt_mem L a b c R h)
    · have h := add_le_of_mergeLeft ho ha hb hc hx
      exact ho ▸ sub_mem (mergeCoassoc_mem L a b c R h) (mergeCoassocAlt_mem L a b c R h)

/-- The Matveev–Piergallini relations are relations between foams. -/
theorem seamRel_subset (hs : ∀ a ∈ s, a ≤ n) (hx : wordAct (webAct n) x (some s) ≠ none) :
    seamRel k (some s) x y ⊆ foamCells k n (some s) x y := by
  rintro ρ ⟨L, a, b, c, R, ho, h⟩
  have ha : a ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
  have hb : b ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
  have hc : c ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have h := add_le_of_mergeRight ho ha hb hc hx
    exact ho ▸ sub_mem (mul_mem_cells (mergeAssoc_mem L a b c R h) (mergeCoassoc_mem L a b c R h))
      (one_mem_cells _ _)
  · have h := add_le_of_mergeLeft ho ha hb hc hx
    exact ho ▸ sub_mem (mul_mem_cells (mergeCoassoc_mem L a b c R h) (mergeAssoc_mem L a b c R h))
      (one_mem_cells _ _)

end Isotopy

section Decorations

variable {s : List ℕ} {x y : List WebStep}

/-- Decorations of two facets side by side. -/
theorem twoDecor_mem (L : List ℕ) {a b : ℕ} (R : List ℕ) (P : MvPolynomial (Fin a) k)
    (Q : MvPolynomial (Fin b) k) :
    facetDecor k L a (b :: R) P ∈ foamCells k n (some (eraseZeros (L ++ [a, b] ++ R))) [] [] ∧
      facetDecor k (L ++ [a]) b R Q ∈
        foamCells k n (some (eraseZeros (L ++ [a, b] ++ R))) [] [] :=
  ⟨by simpa using facetDecor_mem (n := n) L a (b :: R) P,
    by simpa using facetDecor_mem (n := n) (L ++ [a]) b R Q⟩

/-- Dot migration and the blister relations are relations between foams. -/
theorem decorationRel_subset (hs : ∀ a ∈ s, a ≤ n) :
    decorationRel k (some s) x y ⊆ foamCells k n (some s) x y := by
  rintro ρ (⟨L, a, b, R, j, ho, rfl, rfl, rfl⟩ | ⟨L, b, R, α, hα, ho, rfl, rfl, rfl⟩ |
    ⟨L, a, b, R, f, g, hf, hg, ho, rfl, rfl, rfl⟩)
  · refine sub_mem (whisk_mem (splitWord L a b) [] (facetDecor_mem L (a + b) R _) ho (by simp)
      (by simp)) (Submodule.sum_mem _ fun i _ => ?_)
    exact whisk_mem [] (splitWord L a b) (mul_mem_cells (twoDecor_mem L R _ 0).1
      (twoDecor_mem L R 0 _).2) (wordAct_splitWord' L a b R ho) (by simp) (by simp)
  · have h := blisterFoam_mem (n := n) (le_of_mem_of_eraseZeros hs ho (by simp)) (mul_mem_cells
      (twoDecor_mem (k := k) (b := 1) L R 0 (MvPolynomial.X 0 ^ (b + α 0))).2
      (twoDecor_mem L R (columnSchur k b (colLengths (Fin.tail α) (α 0))) 0).1)
    exact ho ▸ sub_mem (facetDecor_mem L (b + 1) R _) (by simpa [blisterFoam, placed] using h)
  · have hab : a + b ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
    have h := blisterFoam_mem (n := n) hab (mul_mem_cells (twoDecor_mem L R f 0).1
      (twoDecor_mem L R 0 g).2)
    have h' := blisterFoam_mem (n := n) (by omega) (mul_mem_cells (twoDecor_mem L R g 0).1
      (twoDecor_mem L R 0 f).2)
    rw [Nat.add_comm b a] at h'
    exact ho ▸ sub_mem (by simpa [blisterFoam, placed] using h')
      (Submodule.smul_mem _ _ (by simpa [blisterFoam, placed] using h))

/-- A sum over a box of foams is one. -/
theorem boxSum_mem {a b : ℕ} {f : MvPolynomial (Fin a) k → MvPolynomial (Fin b) k → FoamCell k}
    {S : Submodule k (FoamCell k)} (h : ∀ P Q, f P Q ∈ S) : boxSum k a b f ∈ S :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (h _ _)

/-- The two ways of reordering the merges of four edges, as foams. -/
theorem mergeHexagon_mem (L : List ℕ) (a b c d : ℕ) (R : List ℕ) (h : a + b + c + d ≤ n) :
    whisk k [] (mergeWord (L ++ [a, b]) c d) (mergeAssoc k L a b (c + d) R) *
            placed k (mergeWord L (a + b) (c + d)) L
              (.interchange (.merge a b) [] (.merge c d)) R [] *
            whisk k [] (mergeWord L a b) (mergeAssoc k L (a + b) c d R) -
          whisk k (mergeWord L a (b + c + d)) [] (mergeAssoc k (L ++ [a]) b c d R) *
            whisk k [] (mergeWord (L ++ [a]) b c) (mergeAssoc k L a (b + c) d R) *
            whisk k (mergeWord L (a + b + c) d) [] (mergeAssoc k L a b c (d :: R)) ∈
      foamCells k n (some (eraseZeros (L ++ [a, b, c, d] ++ R)))
        (mergeRight L a b (c + d) ++ mergeWord (L ++ [a, b]) c d)
        (mergeLeft L (a + b) c d ++ mergeWord L a b) := by
  refine sub_mem (mul_mem_cells (mul_mem_cells
    (y := mergeLeft L a b (c + d) ++ mergeWord (L ++ [a, b]) c d) ?_ ?_)
    (y := mergeRight L (a + b) c d ++ mergeWord L a b) ?_)
    (mul_mem_cells (mul_mem_cells (y := mergeWord L a (b + c + d) ++ mergeLeft (L ++ [a]) b c d)
      ?_ ?_) (y := mergeLeft L a (b + c) d ++ mergeWord (L ++ [a]) b c) ?_)
  · exact whisk_mem _ _ (mergeAssoc_mem L a b (c + d) R (by omega))
      ((wordAct_mergeWord' (L ++ [a, b]) c d R (by simp) (by omega)).trans (by simp)) rfl rfl
  · refine placed_mem _ _ (pieceCell_interchange_mem L (.merge a b) [] (.merge c d) R
      (show a + b ≤ n by omega) (show c + d ≤ n by omega)).1 (by simp [Vertex.input]) ?_ ?_ <;>
      simp [Vertex.word, Vertex.input, Vertex.output, mergeLeft, mergeRight]
  · exact whisk_mem _ _ (mergeAssoc_mem L (a + b) c d R (by omega))
      ((wordAct_mergeWord' L a b (c :: d :: R) (by simp) (by omega)).trans (by simp)) rfl rfl
  · exact whisk_mem _ _ (mergeAssoc_mem (L ++ [a]) b c d R (by omega)) (by simp)
      (by simp [mergeRight, Nat.add_assoc]) (by simp)
  · exact whisk_mem _ _ (mergeAssoc_mem L a (b + c) d R (by omega))
      ((wordAct_mergeWord' (L ++ [a]) b c (d :: R) (by simp) (by omega)).trans (by simp))
      (by simp [mergeRight, mergeLeft]) rfl
  · exact whisk_mem _ _ (mergeAssoc_mem L a b c (d :: R) (by omega)) (by simp)
      (by simp [mergeRight, mergeLeft, Nat.add_assoc]) (by simp [mergeLeft])

/-- The thick nilHecke relations are relations between foams. -/
theorem nilHeckeFoamRel_subset (hs : ∀ a ∈ s, a ≤ n) (hx : wordAct (webAct n) x (some s) ≠ none) :
    nilHeckeFoamRel k (some s) x y ⊆ foamCells k n (some s) x y := by
  rintro ρ (⟨L, a, b, R, ho, rfl, rfl, rfl⟩ | ⟨L, a, b, c, d, R, ho, rfl, rfl, rfl⟩)
  · have hab : a + b ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
    refine sub_mem (one_mem_cells _ _) (boxSum_mem fun P Q => ?_)
    exact ho ▸ mul_mem_cells (mul_mem_cells (mul_mem_cells
      (digonDecor_mem (twoDecor_mem L R 0 P).2)
      (placed_mem (Y := []) [] [] (pieceCell_cap_mem L a b R hab) rfl (by simp) (by simp)))
      (placed_mem [] [] (pieceCell_cup_mem L a b R hab) rfl (by simp) (by simp)))
      (digonDecor_mem (twoDecor_mem L R Q 0).1)
  · have ha : a ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
    have hb : b ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
    have h₁ := wordAct_ne_none_of_merge (L ++ [a, b]) R (by simpa using ho)
      (le_of_mem_of_eraseZeros hs ho (by simp)) (le_of_mem_of_eraseZeros hs ho (by simp)) hx
    have h₂ := add_le_of_mergeRight (L := L) (R := R) (by simp) ha hb h₁.1 h₁.2
    exact ho ▸ mergeHexagon_mem L a b c d R (by omega)

end Decorations

section KLR

variable {s : List ℕ} {x y : List WebStep}

/-- The sum of decorations in the relations `R2KLR`. -/
theorem squareSum_mem {o : Option (List ℕ)} {L : List ℕ} {a b c d : ℕ} {R : List ℕ}
    {W : List WebStep} (ho : o = some (eraseZeros (L ++ [b, a] ++ R)))
    (hW : wordAct (webAct n) W o = some (eraseZeros (L ++ [c, d] ++ R))) :
    squareSum k L a b c d R W ∈ foamCells k n o W W :=
  boxSum_mem fun P Q => mul_mem_cells (y := W)
    (whisk_mem W [] (twoDecor_mem L R 0 P).2 ho (by simp) (by simp))
    (whisk_mem [] W (twoDecor_mem L R Q 0).1 hW (by simp) (by simp))

/-- The KLR relations are relations between foams. -/
theorem klrFoamRel_subset (hs : ∀ a ∈ s, a ≤ n) :
    klrFoamRel k n (some s) x y ⊆ foamCells k n (some s) x y := by
  rintro ρ ⟨hx, ⟨L, a, c, e, R, ha, hc, ho, rfl, rfl, rfl⟩ |
    ⟨L, a, b, c, d, R, ha, hbc, hd, ho, rfl, rfl, rfl⟩ |
    ⟨L, a, c, e, R, ha, hc, ho, rfl, rfl, rfl⟩ | ⟨L, e, R, ho, rfl, rfl, rfl⟩ |
    ⟨L, e, R, ho, rfl, rfl, rfl⟩⟩
  · have h := (wordAct_ne_none_of_merge L R ho (le_of_mem_of_eraseZeros hs ho (by simp))
      (le_of_mem_of_eraseZeros hs ho (by simp)) hx).1
    refine sub_mem (ho ▸ mul_mem_cells (squareToN_mem L a c e R (by omega))
      (squareToI_mem L a c e R (by omega))) (squareSum_mem ho ?_)
    rw [squareI, wordAct_append, wordAct_mergeWord' L (c + e) a R ho h,
      wordAct_splitWord' L c (a + e) R (by rw [show c + e + a = c + (a + e) by omega])]
  · have h := (wordAct_ne_none_of_merge L R ho (le_of_mem_of_eraseZeros hs ho (by simp))
      (le_of_mem_of_eraseZeros hs ho (by simp)) hx).1
    refine squareSum_mem ho ?_
    rw [wordAct_append, wordAct_mergeWord' L b a R ho h,
      wordAct_splitWord' L c d R (by rw [show b + a = c + d by omega])]
  · have hce : c + e ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
    have h := (wordAct_ne_none_of_merge (w := []) (L ++ [c]) R (by simp) (by omega)
      (le_of_mem_of_eraseZeros hs ho (by simp))
      (wordAct_ne_none_of_split L c e (a :: R) (by simpa using ho) hx)).1
    refine sub_mem ?_ (squareSum_mem ho ?_)
    · split_ifs with h'
      · exact ho ▸ mul_mem_cells (squareToI_mem L a c e R h') (squareToN_mem L a c e R h')
      · exact zero_mem _
    · rw [squareN, wordAct_append, wordAct_splitWord' L c e (a :: R) (by simpa using ho),
        wordAct_mergeWord' (L ++ [c]) e a R (by simp) h, Nat.add_comm e a]
      simp
  · have he : e + 1 ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
    refine ho ▸ sub_mem (sub_mem ?_ ?_) (one_mem_cells _ _)
    · refine tripleFirstA_mem ?_
      rcases e with _ | f
      · exact (wordAct_ne_none_of_merge (w := []) L R ho he he
          (by simpa [splitWord, mergeWord] using hx)).1
      · omega
    · cases e with
      | zero => exact zero_mem _
      | succ f => exact tripleSecondA_mem he
  · have he : e ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
    have h2 : 2 ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
    have he := (wordAct_ne_none_of_merge L (1 :: R) (by simp) he (by omega)
      (wordAct_ne_none_of_split (L ++ [e]) 1 1 R (by simpa using ho) hx)).1
    refine ho ▸ sub_mem (sub_mem tripleFirstB_mem ?_) (one_mem_cells _ _)
    cases e with
    | zero => exact zero_mem _
    | succ f => exact tripleSecondB_mem he

variable (L : List ℕ) (a b d e : ℕ) (R : List ℕ)

/-- The pitchforks with a merge, as foams. -/
theorem pitchforkMerge_mem (h : a + b + d + e ≤ n) :
    let lower := mergeWord (L ++ [d]) e (a + b) ++ mergeWord (L ++ [d, e]) b a ++ splitWord L d e
    let upper := splitWord L d (a + b + e) ++ mergeWord L (d + e + b) a ++ mergeWord L (d + e) b
    whisk k [] (splitWord L d e) (mergeAssoc k (L ++ [d]) e b a R) *
          whisk k (mergeWord (L ++ [d]) (e + b) a) [] (squareToI k L b d e (a :: R)) *
          whisk k [] (mergeWord L (d + e) b) (squareToI k L a d (e + b) R) -
        placed k (mergeWord (L ++ [d]) e (a + b)) L
          (.interchangeInv (.split d e) [] (.merge b a)) R [] *
          whisk k [] (mergeWord (L ++ [d + e]) b a) (squareToI k L (a + b) d e R) *
          whisk k (splitWord L d (a + b + e)) [] (mergeAssoc k L (d + e) b a R) ∈
      foamCells k n (some (eraseZeros (L ++ [d + e, b, a] ++ R))) lower upper ∧
    whisk k [] (mergeWord L (d + e) b) (squareToN k L a d (e + b) R) *
          whisk k (mergeWord (L ++ [d]) (e + b) a) [] (squareToN k L b d e (a :: R)) *
          whisk k [] (splitWord L d e) (mergeCoassoc k (L ++ [d]) e b a R) -
        whisk k (splitWord L d (a + b + e)) [] (mergeCoassoc k L (d + e) b a R) *
          whisk k [] (mergeWord (L ++ [d + e]) b a) (squareToN k L (a + b) d e R) *
          placed k (mergeWord (L ++ [d]) e (a + b)) L
            (.interchange (.split d e) [] (.merge b a)) R [] ∈
      foamCells k n (some (eraseZeros (L ++ [d + e, b, a] ++ R))) upper lower := by
  intro lower upper
  have h₁ : wordAct (webAct n) (splitWord L d e) (some (eraseZeros (L ++ [d + e, b, a] ++ R))) =
      some (eraseZeros (L ++ [d] ++ [e, b, a] ++ R)) := by
    rw [wordAct_splitWord' L d e (b :: a :: R) (by simp)]
    simp
  have h₂ : wordAct (webAct n) (mergeWord L (d + e) b)
      (some (eraseZeros (L ++ [d + e, b, a] ++ R))) =
        some (eraseZeros (L ++ [d + (e + b), a] ++ R)) := by
    rw [wordAct_mergeWord' L (d + e) b (a :: R) (by simp) (by omega), Nat.add_assoc]
    simp
  have h₃ : wordAct (webAct n) (mergeWord (L ++ [d + e]) b a)
      (some (eraseZeros (L ++ [d + e, b, a] ++ R))) =
        some (eraseZeros (L ++ [d + e, a + b] ++ R)) := by
    rw [wordAct_mergeWord' (L ++ [d + e]) b a R (by simp) (by omega), Nat.add_comm b a]
    simp
  have hi := pieceCell_interchange_mem (k := k) (n := n) L (.split d e) [] (.merge b a) R trivial
    (show b + a ≤ n by omega)
  constructor
  · refine sub_mem (mul_mem_cells (mul_mem_cells
      (whisk_mem (Y := mergeLeft (L ++ [d]) e b a ++ splitWord L d e) [] _
        (mergeAssoc_mem (L ++ [d]) e b a R (by omega)) h₁
        (by simp [lower, mergeRight, Nat.add_comm]) (by simp))
      (whisk_mem (Y := mergeWord (L ++ [d]) (e + b) a ++ splitWord L d (e + b) ++
          mergeWord L (d + e) b) _ [] (squareToI_mem L b d e (a :: R) (by omega)) (by simp)
        (by simp [squareN, mergeLeft]) (by simp [squareI, Nat.add_comm])))
      (whisk_mem [] _ (squareToI_mem L a d (e + b) R (by omega)) h₂ (by simp [squareN])
        (by simp [squareI, upper, Nat.add_comm, Nat.add_left_comm]))) (mul_mem_cells (mul_mem_cells
      (placed_mem (Y := mergeWord (L ++ [d]) e (a + b) ++ splitWord L d e ++
          mergeWord (L ++ [d + e]) b a) _ [] hi.2 (by simp [Vertex.input])
        (by simp [Vertex.word, Vertex.output, lower]) (by simp [Vertex.word, Vertex.input]))
      (whisk_mem (Y := splitWord L d (a + b + e) ++ mergeRight L (d + e) b a) [] _
        (squareToI_mem L (a + b) d e R (by omega)) h₃ (by simp [squareN])
        (by simp [squareI, mergeRight, Nat.add_comm])))
      (whisk_mem _ [] (mergeAssoc_mem L (d + e) b a R (by omega)) (by simp) (by simp)
        (by simp [upper, mergeLeft])))
  · refine sub_mem (mul_mem_cells (mul_mem_cells
      (whisk_mem (Y := mergeWord (L ++ [d]) (e + b) a ++ splitWord L d (e + b) ++
          mergeWord L (d + e) b) [] _ (squareToN_mem L a d (e + b) R (by omega)) h₂
        (by simp [squareI, upper, Nat.add_comm, Nat.add_left_comm]) (by simp [squareN]))
      (whisk_mem (Y := mergeLeft (L ++ [d]) e b a ++ splitWord L d e) _ []
        (squareToN_mem L b d e (a :: R) (by omega)) (by simp) (by simp [squareI, Nat.add_comm])
        (by simp [squareN, mergeLeft])))
      (whisk_mem [] _ (mergeCoassoc_mem (L ++ [d]) e b a R (by omega)) h₁ (by simp)
        (by simp [lower, mergeRight, Nat.add_comm]))) (mul_mem_cells (mul_mem_cells
      (whisk_mem (Y := splitWord L d (a + b + e) ++ mergeRight L (d + e) b a) _ []
        (mergeCoassoc_mem L (d + e) b a R (by omega)) (by simp) (by simp [upper, mergeLeft])
        (by simp))
      (whisk_mem (Y := mergeWord (L ++ [d]) e (a + b) ++ splitWord L d e ++
          mergeWord (L ++ [d + e]) b a) [] _ (squareToN_mem L (a + b) d e R (by omega)) h₃
        (by simp [squareI, mergeRight, Nat.add_comm]) (by simp [squareN])))
      (placed_mem _ [] hi.1 (by simp [Vertex.input]) (by simp [Vertex.word, Vertex.input])
        (by simp [Vertex.word, Vertex.output, lower])))

/-- The pitchforks with a split, as foams. -/
theorem pitchforkSplit_mem (h : a + b + e + d ≤ n) :
    let lower := mergeWord (L ++ [a, b]) e d ++ splitWord L a b ++ splitWord L (a + b) e
    let upper := splitWord (L ++ [a]) b (e + d) ++ splitWord L a (b + e + d) ++
      mergeWord L (a + b + e) d
    placed k (mergeWord (L ++ [a, b]) e d) L (.assoc a b e) (d :: R) [] *
          whisk k [] (splitWord L a (b + e)) (squareToI k (L ++ [a]) d b e R) *
          whisk k (splitWord (L ++ [a]) b (e + d)) [] (squareToI k L d a (b + e) R) -
        placed k [] L (.interchangeInv (.split a b) [] (.merge e d)) R (splitWord L (a + b) e) *
          whisk k (splitWord L a b) [] (squareToI k L d (a + b) e R) *
          placed k [] L (.assoc a b (e + d)) R (mergeWord L (a + b + e) d) ∈
      foamCells k n (some (eraseZeros (L ++ [a + b + e, d] ++ R))) lower upper ∧
    whisk k (splitWord (L ++ [a]) b (e + d)) [] (squareToN k L d a (b + e) R) *
          whisk k [] (splitWord L a (b + e)) (squareToN k (L ++ [a]) d b e R) *
          placed k (mergeWord (L ++ [a, b]) e d) L (.coassoc a b e) (d :: R) [] -
        placed k [] L (.coassoc a b (e + d)) R (mergeWord L (a + b + e) d) *
          whisk k (splitWord L a b) [] (squareToN k L d (a + b) e R) *
          placed k [] L (.interchange (.split a b) [] (.merge e d)) R (splitWord L (a + b) e) ∈
      foamCells k n (some (eraseZeros (L ++ [a + b + e, d] ++ R))) upper lower := by
  intro lower upper
  have h₁ : wordAct (webAct n) (splitWord L a (b + e))
      (some (eraseZeros (L ++ [a + b + e, d] ++ R))) =
        some (eraseZeros (L ++ [a] ++ [b + e, d] ++ R)) := by
    rw [wordAct_splitWord' L a (b + e) (d :: R) (by simp [Nat.add_assoc])]
    simp
  have h₂ : wordAct (webAct n) (splitWord L (a + b) e)
      (some (eraseZeros (L ++ [a + b + e, d] ++ R))) =
        some (eraseZeros (L ++ [a + b, e, d] ++ R)) := by
    rw [wordAct_splitWord' L (a + b) e (d :: R) (by simp)]
    simp
  have h₃ : wordAct (webAct n) (mergeWord L (a + b + e) d)
      (some (eraseZeros (L ++ [a + b + e, d] ++ R))) =
        some (eraseZeros (L ++ [a + b + (e + d)] ++ R)) := by
    rw [wordAct_mergeWord' L (a + b + e) d R (by simp) (by omega), Nat.add_assoc (a + b)]
  have hi := pieceCell_interchange_mem (k := k) (n := n) L (.split a b) [] (.merge e d) R trivial
    (show e + d ≤ n by omega)
  constructor
  · refine sub_mem (mul_mem_cells (mul_mem_cells
      (placed_mem (Y := mergeWord (L ++ [a, b]) e d ++ splitRight L a b e) _ []
        (pieceCell_assoc_mem L a b e (d :: R)) (by simp) (by simp [lower, splitLeft]) (by simp))
      (whisk_mem (Y := splitWord (L ++ [a]) b (e + d) ++ mergeWord (L ++ [a]) (b + e) d ++
          splitWord L a (b + e)) [] _ (squareToI_mem (L ++ [a]) d b e R (by omega)) h₁
        (by simp [squareN, splitRight]) (by simp [squareI, Nat.add_comm])))
      (whisk_mem _ [] (squareToI_mem L d a (b + e) R (by omega)) (by simp [Nat.add_assoc])
        (by simp [squareN])
        (by simp [squareI, upper, Nat.add_comm, Nat.add_left_comm]))) (mul_mem_cells (mul_mem_cells
      (placed_mem (Y := splitWord L a b ++ mergeWord (L ++ [a + b]) e d ++ splitWord L (a + b) e)
        [] _ hi.2 (h₂.trans (by simp [Vertex.input])) (by simp [Vertex.word, Vertex.output, lower])
        (by simp [Vertex.word, Vertex.input]))
      (whisk_mem (Y := splitLeft L a b (e + d) ++ mergeWord L (a + b + e) d) _ []
        (squareToI_mem L d (a + b) e R (by omega)) (by simp) (by simp [squareN])
        (by simp [squareI, splitLeft, Nat.add_comm])))
      (placed_mem [] _ (pieceCell_assoc_mem L a b (e + d) R) h₃ (by simp)
        (by simp [upper, splitRight, Nat.add_assoc])))
  · refine sub_mem (mul_mem_cells (mul_mem_cells
      (whisk_mem (Y := splitWord (L ++ [a]) b (e + d) ++ mergeWord (L ++ [a]) (b + e) d ++
          splitWord L a (b + e)) _ [] (squareToN_mem L d a (b + e) R (by omega))
        (by simp [Nat.add_assoc]) (by simp [squareI, upper, Nat.add_comm, Nat.add_left_comm])
        (by simp [squareN]))
      (whisk_mem (Y := mergeWord (L ++ [a, b]) e d ++ splitRight L a b e) [] _
        (squareToN_mem (L ++ [a]) d b e R (by omega)) h₁ (by simp [squareI, Nat.add_comm])
        (by simp [squareN, splitRight])))
      (placed_mem _ [] (pieceCell_coassoc_mem L a b e (d :: R)) (by simp) (by simp)
        (by simp [lower, splitLeft]))) (mul_mem_cells (mul_mem_cells
      (placed_mem (Y := splitLeft L a b (e + d) ++ mergeWord L (a + b + e) d) [] _
        (pieceCell_coassoc_mem L a b (e + d) R) h₃ (by simp [upper, splitRight, Nat.add_assoc])
        (by simp))
      (whisk_mem (Y := splitWord L a b ++ mergeWord (L ++ [a + b]) e d ++ splitWord L (a + b) e)
        _ [] (squareToN_mem L d (a + b) e R (by omega)) (by simp)
        (by simp [squareI, splitLeft, Nat.add_comm]) (by simp [squareN])))
      (placed_mem [] _ hi.1 (h₂.trans (by simp [Vertex.input]))
        (by simp [Vertex.word, Vertex.input]) (by simp [Vertex.word, Vertex.output, lower])))

/-- The pitchfork relations are relations between foams. -/
theorem pitchforkRel_subset (hs : ∀ a ∈ s, a ≤ n) (hx : wordAct (webAct n) x (some s) ≠ none)
    (hy : wordAct (webAct n) y (some s) ≠ none) :
    pitchforkRel k (some s) x y ⊆ foamCells k n (some s) x y := by
  rintro ρ (⟨L, a, b, d, e, R, ho, h⟩ | ⟨L, a, b, e, d, R, ho, h⟩)
  · have ha : a ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
    have hb : b ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
    have hde : d + e ≤ n := le_of_mem_of_eraseZeros hs ho (by simp)
    have key : wordAct (webAct n) (splitWord L d (a + b + e) ++ mergeWord L (d + e + b) a ++
        mergeWord L (d + e) b) (some s) ≠ none → a + b + d + e ≤ n := fun h => by
      have h₁ := wordAct_ne_none_of_merge L (a :: R) (by simpa using ho) hde hb h
      have h₂ := wordAct_ne_none_of_merge L R (by simp) h₁.1 ha h₁.2
      omega
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ho ▸ (pitchforkMerge_mem L a b d e R (key hy)).1
    · exact ho ▸ (pitchforkMerge_mem L a b d e R (key hx)).2
  · have key : wordAct (webAct n) (splitWord (L ++ [a]) b (e + d) ++ splitWord L a (b + e + d) ++
        mergeWord L (a + b + e) d) (some s) ≠ none → a + b + e + d ≤ n := fun h =>
      (wordAct_ne_none_of_merge L R ho (le_of_mem_of_eraseZeros hs ho (by simp))
        (le_of_mem_of_eraseZeros hs ho (by simp)) h).1
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ho ▸ (pitchforkSplit_mem L a b d e R (key hy)).1
    · exact ho ▸ (pitchforkSplit_mem L a b d e R (key hx)).2

end KLR

/-- The relations of `sl_n` foams are relations between foams: out of a sequence with labels at
most `n` no relation between two webs that do not lead to the zero object is left out. -/
theorem foamRel_subset {s : List ℕ} (hs : ∀ a ∈ s, a ≤ n) {x y : List WebStep}
    (hx : wordAct (webAct n) x (some s) ≠ none) (hy : wordAct (webAct n) y (some s) ≠ none) :
    foamRel k n (some s) x y ⊆ foamCells k n (some s) x y := by
  rintro ρ (((((⟨h, -⟩ | h) | h) | h | h) | h) | h)
  · exact absurd h hx
  · exact isotopyRel_subset hs hx hy h
  · exact seamRel_subset hs hx h
  · exact decorationRel_subset hs h
  · exact nilHeckeFoamRel_subset hs hx h
  · exact klrFoamRel_subset hs h
  · exact pitchforkRel_subset hs hx hy h

end FoamCat
