/-
Heights for the levels with brackets of a word of slabs.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.BracketLevels
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.WindowCount
import Canon.Lemmas.Kontsevich.Combinatorial.WordMarks
import Canon.Lemmas.Tangle.MorseWordPieces
import Canon.Lemmas.Tangle.MorseWordStatics

/-!
# Heights for levels with brackets

A closed tangle whose diagram reads as a word has, for levels with brackets that draw the slabs
of the word from the top down, regular heights between which it reads the slab of each level; a
move of brackets gets a window without node.

* `Kontsevich.exists_bracketed_heights`: these heights.
-/

open Set Filter Topology Autonomous.WordCat TangleB

namespace TangleB

variable {a c : ℕ} {T : TangleB a c} {x₀ x₁ lo hi : ℝ}

/-- Just below the upper end of a window there is a regular level above all its nodes. -/
theorem IsWordIn.exists_cut_top {w : List (Slab RibbonCat.sig)}
    (h : T.IsWordIn x₀ x₁ lo hi [] w) (hlt : lo < hi) :
    ∃ ζ, lo < ζ ∧ ζ < hi ∧ T.IsWordIn x₀ x₁ lo ζ [] w ∧ T.IsWordIn x₀ x₁ ζ hi [] [] := by
  obtain ⟨zs, ws, hs, hr, hf, hw, ho⟩ := id h
  obtain ⟨ζ, ⟨h1, h2⟩, h3⟩ : ∃ ζ, (lo < ζ ∧ ζ < hi) ∧ ∀ y ∈ zs.toFinset, y < ζ := by
    have e1 : ∀ᶠ y in 𝓝[<] hi, lo < y := (eventually_gt_nhds hlt).filter_mono nhdsWithin_le_nhds
    have e2 : ∀ᶠ y in 𝓝[<] hi, y < hi := self_mem_nhdsWithin
    have e3 : ∀ᶠ y in 𝓝[<] hi, ∀ x ∈ zs.toFinset, x < y :=
      (eventually_all_finset _).2 fun x hx =>
        (eventually_gt_nhds (hr x (List.mem_toFinset.1 hx)).2).filter_mono nhdsWithin_le_nhds
    exact ((e1.and e2).and e3).exists
  simp only [List.mem_toFinset] at h3
  refine ⟨ζ, h1, h2, ⟨zs, ws, hs, fun y hy => ⟨(hr y hy).1, h3 y hy⟩, hf, hw,
    fun y hy hn => ho y ⟨hy.1, hy.2.trans h2.le⟩ hn⟩,
    ⟨[], [], List.Pairwise.nil, fun y hy => absurd hy List.not_mem_nil, .nil, rfl,
      fun y hy _ => ho y ⟨h1.le.trans hy.1, hy.2⟩ fun hm => (h3 y hm).not_ge hy.1⟩⟩

end TangleB

namespace Kontsevich

open Level.Shape

variable {a c : ℕ} {T : TangleB a c} {x₀ x₁ : ℝ}

/-- Heights between `lo` and `hi` for levels that draw the slabs of the word of this window. -/
theorem exists_heights_of_isWordIn {lo : ℝ} (hlo : 0 ≤ lo) {X : List Bool}
    (hX : T.IsLevelWord x₀ x₁ lo X) :
    ∀ (st : List (Level.Shape × Option (Slab RibbonCat.sig) × List Bool)) (hi : ℝ)
      (w : List (Slab RibbonCat.sig)), lo < hi → hi ≤ T.height →
      T.IsWordIn x₀ x₁ lo hi [] w → (st.filterMap fun x => x.2.1) = w.reverse →
      (∀ j (hj : j < st.length), (st[j].1).Draws₁ st[j].2.1 st[j].2.2
        (((st.map fun x => x.2.2) ++ [X]).getD (j + 1) [])) →
      T.IsLevelWord x₀ x₁ hi (((st.map fun x => x.2.2) ++ [X]).getD 0 []) →
      ∃ z : ℕ → ℝ, z 0 = hi ∧ (st ≠ [] → z st.length = lo) ∧
        (∀ j < st.length, z (j + 1) < z j) ∧
        (∀ j ≤ st.length, T.IsLevelWord x₀ x₁ (z j)
          (((st.map fun x => x.2.2) ++ [X]).getD j [])) ∧
        ∀ j (hj : j < st.length),
          T.IsWordIn x₀ x₁ (z (j + 1)) (z j) [] st[j].2.1.toList
  | [], hi, w, _, _, _, _, _, hY => by
    refine ⟨fun _ => hi, rfl, fun h => absurd rfl h, fun j hj => absurd hj (Nat.not_lt_zero j),
      fun j hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    exact hY
  | x :: st, hi, w, hlt, hh, hW, hslab, hd, hY => by
    obtain ⟨l, o, Y⟩ := x
    have h0 := hd 0 (Nat.succ_pos _)
    simp only [List.getElem_cons_zero, List.map_cons, List.cons_append,
      List.getD_cons_succ] at h0
    simp only [List.map_cons, List.cons_append, List.getD_cons_zero] at hY
    have hd' : ∀ j (hj : j < st.length), (st[j].1).Draws₁ st[j].2.1 st[j].2.2
        (((st.map fun x => x.2.2) ++ [X]).getD (j + 1) []) :=
      fun j hj => hd (j + 1) (Nat.succ_lt_succ hj)
    rcases st with _ | ⟨x', st'⟩
    · -- the last level takes the rest of the window
      refine ⟨fun j => if j = 0 then hi else lo, rfl, fun _ => rfl, fun j hj => ?_,
        fun j hj => ?_, fun j hj => ?_⟩
      · obtain rfl : j = 0 := by simpa using hj
        simpa using hlt
      · rcases j with _ | j
        · simpa using hY
        · obtain rfl : j = 0 := by simpa using hj
          simpa using hX
      · obtain rfl : j = 0 := by simpa using hj
        have e : o.toList = w := by
          cases o with
          | none =>
            have := congrArg List.reverse hslab
            simpa using this
          | some s =>
            have := congrArg List.reverse hslab
            simpa using this
        simpa [e] using hW
    · obtain ⟨ζ, w', h1, h2, hlow, hupp, hslab'⟩ : ∃ ζ w', lo < ζ ∧ ζ < hi ∧
          T.IsWordIn x₀ x₁ lo ζ [] w' ∧ T.IsWordIn x₀ x₁ ζ hi [] o.toList ∧
          ((x' :: st').filterMap fun x => x.2.1) = w'.reverse := by
        cases o with
        | none =>
          obtain ⟨ζ, h1, h2, hlow, hupp⟩ := hW.exists_cut_top hlt
          exact ⟨ζ, w, h1, h2, hlow, hupp, by simpa using hslab⟩
        | some s =>
          have hw : w = (((x' :: st').filterMap fun x => x.2.1)).reverse ++ [s] := by
            have := congrArg List.reverse hslab
            simpa using this.symm
          obtain ⟨ζ, h1, h2, hlow, hupp⟩ := (hw ▸ hW).exists_cut_snoc
          exact ⟨ζ, _, h1, h2, hlow, hupp, (List.reverse_reverse _).symm⟩
      obtain ⟨Z, hZ⟩ := hupp.exists_isLevelWord_left h2.le
      have hnext : Z = ((((x' :: st').map fun x => x.2.2) ++ [X]).getD 0 []) := by
        have hp := hupp.isPath h2.le (hlo.trans h1.le) hh hZ hY
        have he := h0.ends
        cases o with
        | none =>
          have hp' : Z = Y := hp
          exact hp'.trans he
        | some s => exact hp.1.trans he.2
      obtain ⟨z, hz0, hzn, hzlt, hzlev, hzwin⟩ := exists_heights_of_isWordIn hlo hX (x' :: st') ζ
        w' h1 (h2.le.trans hh) hlow hslab' hd' (hnext ▸ hZ)
      refine ⟨fun j => Nat.casesOn j hi z, rfl, fun _ => hzn (List.cons_ne_nil _ _),
        fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rcases j with _ | j
        · show z 0 < hi
          rwa [hz0]
        · exact hzlt j (Nat.lt_of_succ_lt_succ hj)
      · rcases j with _ | j
        · exact hY
        · exact hzlev j (Nat.le_of_succ_le_succ hj)
      · rcases j with _ | j
        · show T.IsWordIn x₀ x₁ (z 0) hi [] o.toList
          rwa [hz0]
        · exact hzwin j (Nat.lt_of_succ_lt_succ hj)

/-- **Heights for levels with brackets.** For levels that draw the slabs of the word of a closed
tangle from the top down between the words of their cuts, there are heights, decreasing, with the
tangle strictly between the outer ones, at which the tangle reads the words of the cuts and
between which it reads the slabs. -/
theorem exists_bracketed_heights {k : ℕ} {T : TangleB 0 k} {w : List (Slab RibbonCat.sig)}
    (hW : T.IsMorseWord w) (st : List (Level.Shape × Option (Slab RibbonCat.sig) × List Bool))
    (hne : st ≠ []) (hslabs : (st.filterMap fun x => x.2.1) = w.reverse)
    (hfirst : ((st.map fun x => x.2.2) ++ [([] : List Bool)]).getD 0 [] = [])
    (hd : ∀ j (hj : j < st.length), (st[j].1).Draws₁ st[j].2.1 st[j].2.2
      (((st.map fun x => x.2.2) ++ [([] : List Bool)]).getD (j + 1) [])) :
    ∃ z : ℕ → ℝ, (∀ j < st.length, z (j + 1) < z j) ∧
      (∀ p ∈ T.carrier, z st.length < p.2.2 ∧ p.2.2 < z 0) ∧
      (∀ j ≤ st.length, T.IsLevelWord 0 T.width (z j)
        (((st.map fun x => x.2.2) ++ [([] : List Bool)]).getD j [])) ∧
      ∀ j (hj : j < st.length), T.IsWordIn 0 T.width (z (j + 1)) (z j) [] st[j].2.1.toList := by
  have hnil : T.botWord = [] ∧ T.topWord = [] :=
    ⟨TangleB.faceWord_of_no_arcs _ false, TangleB.faceWord_of_no_arcs _ true⟩
  have hX : T.IsLevelWord 0 T.width 0 [] := hnil.1 ▸ hW.isLevelWord_botWord
  have hY : T.IsLevelWord 0 T.width T.height [] := hnil.2 ▸ hW.isLevelWord_topWord
  obtain ⟨z, hz0, hzn, hlt, hlev, hwin⟩ := exists_heights_of_isWordIn le_rfl hX st T.height w
    T.height_pos le_rfl hW hslabs hd (hfirst.symm ▸ hY)
  refine ⟨z, hlt, fun p hp => ?_, hlev, hwin⟩
  rw [hz0, hzn hne]
  rcases hp with hp | hp
  · obtain ⟨i, -⟩ := mem_iUnion.1 hp
    exact i.elim0
  · obtain ⟨κ, t, rfl⟩ := by simpa [mem_iUnion] using hp
    exact TangleB.height_circle_mem_Ioo T κ t

end Kontsevich
