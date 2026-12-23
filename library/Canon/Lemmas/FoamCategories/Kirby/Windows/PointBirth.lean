/-
A circle born at one point of a junction.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WindowChains
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleRetraction
import Canon.Lemmas.FoamCategories.Kirby.Windows.Exchange
import Canon.Lemmas.FoamCategories.Kirby.Windows.SplitMoves

/-!
# Births at a point

A small circle put into the word at one point of a level is born in one stage with a retraction,
in either degree.  So one map is a split move in the window of each layer next to that level, and
its retraction, for the birth with a dot the death, is seen there with it.

## Main results

* `FoamCat.IsLift.isWindowRetract`: a stage seen in the windows next to it.
* `FoamCat.CirclesIn.sideWord`: circles in one of the words side by side.
* `FoamCat.exists_pointBirth`: the birth.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

/-- A retraction of windows of three stages is a split move. -/
theorem IsWindowRetract.isSplitMove {k : Type} [CommRing k] {n b pos : ℕ}
    {S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    {r : towerArrow k n S' hS' ⟶ towerArrow k n S hS} (h : IsWindowRetract pos 3 3 f r) :
    IsSplitMove pos f := by
  obtain ⟨_, _, B, B', hB, hB', g, R, l, l', hR, hf, -⟩ := h
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 l
  obtain ⟨x', y', z', rfl⟩ := List.length_eq_three.1 l'
  exact ⟨_, _, _, _, _, _, _, _, hB, hB', g, R, hR, hf⟩

section Windows

variable {k : Type} [CommRing k] {n b m c pos : ℕ} {z z' : TowerStage} {S S' : List TowerStage}
  {hz : towerAfter m [z] = c} {hz' : towerAfter m [z'] = c} {hS : towerAfter n S = b}
  {hS' : towerAfter n S' = b} {g : towerArrow k m [z] hz ⟶ towerArrow k m [z'] hz'}
  {R : towerArrow k m [z'] hz' ⟶ towerArrow k m [z] hz}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
  {r : towerArrow k n S' hS' ⟶ towerArrow k n S hS}

/-- **A retractable map of one stage and its retraction are a retraction of
windows** with two stages above,
and with two below. -/
theorem IsLift.isWindowRetract (h : IsLift pos g f) (h' : IsLift pos R r) (hR : g ≫ R = 𝟙 _) :
    (pos + 3 ≤ S.length → IsWindowRetract pos 3 3 f r) ∧
      ∀ p, p + 2 = pos → IsWindowRetract p 3 3 f r := by
  obtain ⟨pre, post, hpre, hpost, eS, eS', hl, -⟩ := id h
  constructor
  · intro hlen
    obtain ⟨x, y, post', rfl⟩ : ∃ x y post', post = [x, y] ++ post' := by
      rcases post with _ | ⟨x, _ | ⟨y, post'⟩⟩
      · simp [eS, hl] at hlen
      · simp [eS, hl] at hlen
      · exact ⟨x, y, post', rfl⟩
    have hU : towerAfter c [x, y] = towerAfter c [x, y] := rfl
    have hB := towerAfter_window (B := [z]) hz hU
    have hB' := towerAfter_window (B := [z']) hz' hU
    let G := extendAbove (k := k) [x, y] hz hz' hU hB hB' g
    let G' := extendAbove (k := k) [x, y] hz' hz hU hB' hB R
    have hpost' : towerAfter (towerAfter c [x, y]) post' = b := by
      rwa [towerAfter_append] at hpost
    obtain ⟨f', hf'⟩ := exists_isLift (hS := hS) (hS' := hS') G (pre := pre) (post := post')
      (by simpa using eS) (by simpa using eS') hpre hpost'
    obtain ⟨r', hr'⟩ := exists_isLift (hS := hS') (hS' := hS) G' (pre := pre) (post := post')
      (by simpa using eS') (by simpa using eS) hpre hpost'
    rw [hl] at hf' hr'
    refine ⟨_, _, [z, x, y], [z', x, y], hB, hB', G, G', rfl, rfl, ?_, ?_, ?_⟩
    · simp only [G, G']
      rw [extendAbove_comp, hR, extendAbove_id]
      rfl
    · rw [h.eq (hf'.of_extendAbove (B := [z]) (B' := [z']) (hB := hz) (hB' := hz') (g := g) hU
        rfl rfl (by simp [G]))]
      exact hf'
    · rw [h'.eq (hr'.of_extendAbove (B := [z']) (B' := [z]) (hB := hz') (hB' := hz) (g := R) hU
        rfl rfl (by simp [G']))]
      exact hr'
  · rintro p rfl
    obtain ⟨pre', x, y, rfl⟩ : ∃ pre' x y, pre = pre' ++ [x, y] := by
      refine ⟨pre.take p, pre[p]'(by omega), pre[p + 1]'(by omega), ?_⟩
      conv_lhs => rw [← List.take_append_drop p pre]
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
        List.drop_of_length_le (by omega)]
    have hl' : pre'.length = p := by simpa using hl
    have hP : towerAfter (towerAfter n pre') [x, y] = m := by
      rwa [← towerAfter_append]
    have hB := towerAfter_window (B := [x, y]) hP hz
    have hB' := towerAfter_window (B := [x, y]) hP hz'
    let G := extendBelow (k := k) [x, y] hP hz hz' hB hB' g
    let G' := extendBelow (k := k) [x, y] hP hz' hz hB' hB R
    obtain ⟨f', hf'⟩ := exists_isLift (hS := hS) (hS' := hS') G (pre := pre') (post := post)
      (by simpa using eS) (by simpa using eS') rfl hpost
    obtain ⟨r', hr'⟩ := exists_isLift (hS := hS') (hS' := hS) G' (pre := pre') (post := post)
      (by simpa using eS') (by simpa using eS) rfl hpost
    rw [hl'] at hf' hr'
    refine ⟨_, _, [x, y, z], [x, y, z'], hB, hB', G, G', rfl, rfl, ?_, ?_, ?_⟩
    · simp only [G, G']
      rw [extendBelow_comp, hR, extendBelow_id]
      rfl
    · rw [h.eq (hf'.of_extendBelow (P := [x, y]) hP (B := [z]) (B' := [z']) (hB := hz)
        (hB' := hz') (g := g) rfl rfl (by simp [G]))]
      exact hf'
    · rw [h'.eq (hr'.of_extendBelow (P := [x, y]) hP (B := [z']) (B' := [z]) (hB := hz')
        (hB' := hz) (g := R) rfl rfl (by simp [G']))]
      exact hr'

end Windows

/-- Circles put into one of the words side by side. -/
theorem CirclesIn.sideWord {a d : ℕ} {w w' : List PlanarPiece}
    {T₁ T₃ : List (ℕ × List PlanarPiece)} (h : CirclesIn a w w' d)
    (hS : IsSide (T₁ ++ (a, w) :: T₃)) :
    CirclesIn (sideBottoms (T₁ ++ (a, w) :: T₃)).sum (FoamCat.sideWord (T₁ ++ (a, w) :: T₃))
      (FoamCat.sideWord (T₁ ++ (a, w') :: T₃)) d := by
  obtain ⟨hT₁, hT₃⟩ := IsSide.append_iff.1 hS
  have fw : Fits a w := hT₃ (a, w) List.mem_cons_self
  obtain ⟨f₁, f₁'⟩ := fits_sideWord hT₁
  simp only [sideWord_append, FoamCat.sideWord, List.map_append, (h.spec fw).2.1,
    ← List.append_assoc]
  simp only [sideBottoms, List.map_cons, List.sum_append, List.sum_cons]
    at f₁ f₁' ⊢
  exact h.context (m := (T₃.map Prod.fst).sum) fw (by rw [f₁.wordAfter_pad, f₁'])

variable {k : Type} [CommRing k] [Nontrivial k] {r : ℕ} {u : List Bool}
  {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ} {ν : ℕ × ℕ → ℕ}
  {W W' : ℕ × ℕ → List PlanarPiece}

/-- **The birth of a circle at one point**, a retraction in the windows on both sides.  One degree
is the birth; in the other the retraction is the death. -/
theorem exists_pointBirth (hb : base none = 1) (h : IsConfig u ls base ν W)
    (h' : IsConfig u ls base ν W') {J P : ℕ} (hJ : J ≤ ls.length)
    (hP : P < (levelWord u ls J).length) (hoff : ∀ Q, Q ≠ (J, P) → W Q = W' Q)
    (hc : ∀ up A B, IsPointWord up A B (W' (J, P)) →
      CirclesIn (if up then A else B) (W (J, P)) (W' (J, P)) 1)
    {q q' : ℕ → ℤ} (hq : ∀ i, i ≠ J → q i = q' i) (hqJ : q J = q' J + 1 ∨ q J + 1 = q' J) {c : ℕ}
    (hS : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) q) = c)
    (hS' : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W') q') = c) :
    ∃ (f : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS')
      (r : towerArrow k u.length _ hS' ⟶ towerArrow k u.length _ hS),
      (J < ls.length → IsWindowRetract (2 * J) 3 3 f r) ∧
        ∀ j, j + 1 = J → IsWindowRetract (2 * j) 3 3 f r := by
  obtain ⟨x, A, B, hx, hA, hB, eP, hwP⟩ := (h J hJ).getElem hP
  obtain ⟨x', A', B', hx', hA', hB', eP', hwP'⟩ := (h' J hJ).getElem hP
  obtain rfl : x = x' := Option.some_injective _ (hx.symm.trans hx')
  obtain rfl : A = A' := Option.some_injective _ (hA.symm.trans hA')
  obtain rfl : B = B' := Option.some_injective _ (hB.symm.trans hB')
  -- the circle at the point as it lies in the junction
  have hcp : CirclesIn A (pointPiece x.2 A B (W (J, P))).2
      (pointPiece x.2 A B (W' (J, P))).2 1 := by
    have hc' := hc x.2 A B hwP'
    obtain ⟨f, f', -⟩ := hwP
    cases hu : x.2
    · rw [hu] at hc' f f'
      simp only [Bool.false_eq_true, if_false] at hc' f f'
      simpa [pointPiece, f'] using hc'.turn f
    · simpa [pointPiece, hu] using hc'
  have hP' : ∀ i, i ≠ J → configPieces u ls base ν W i = configPieces u ls base ν W' i :=
    fun i hi => configPieces_congr (fun p => hoff (i, p) fun e => hi (congrArg Prod.fst e))
      fun _ _ _ => rfl
  obtain ⟨pre, post, hlen, epre, eS, eS'⟩ := stateTower_surgery_junction (base := base) (μ := ν)
    (P := configPieces u ls base ν W) (P' := configPieces u ls base ν W') hJ hP' hq
  have hm := towerAfter_stateLevels (q := q) h.isState hb (j := J) hJ
  rw [← epre, h.isState.bottoms_eq J hJ] at hm
  obtain ⟨T₁, T₃, e, eset⟩ := exists_cut_getElem? eP
  have e' : configPieces u ls base ν W' J =
      (configPieces u ls base ν W J).set P (pointPiece x.2 A B (W' (J, P))) := by
    refine List.ext_getElem? fun i => ?_
    simp only [configPieces]
    rcases eq_or_ne i P with rfl | hi
    · rw [eP', List.getElem?_set_self]
      rw [(h J hJ).length_levelPieces]
      exact hP
    · rw [List.getElem?_set_ne (Ne.symm hi), getElem?_levelPieces, getElem?_levelPieces,
        hoff (J, i) fun e => hi (congrArg Prod.snd e)]
  simp only [configPieces] at eset e'
  rw [eset] at e'
  obtain ⟨sd, sb, st, cr⟩ := (h J hJ).spec
  obtain ⟨sd', sb', st', cr'⟩ := (h' J hJ).spec
  obtain ⟨fs, fs'⟩ := fits_sideWord sd
  obtain ⟨-, gs'⟩ := fits_sideWord sd'
  have w₀ := wordCrossings_sideWord cr
  have w₁ := wordCrossings_sideWord cr'
  rw [sb, st] at fs'
  rw [sb', st'] at gs'
  have hcs := CirclesIn.sideWord (T₁ := T₁) (T₃ := T₃) (show CirclesIn A
    (pointPiece x.2 A B (W (J, P))).2 (pointPiece x.2 A B (W' (J, P))).2 1 from hcp) (by
      have := sd
      rwa [e] at this)
  change CirclesIn (sideBottoms (T₁ ++ pointPiece x.2 A B (W (J, P)) :: T₃)).sum
    (FoamCat.sideWord (T₁ ++ pointPiece x.2 A B (W (J, P)) :: T₃))
    (FoamCat.sideWord (T₁ ++ pointPiece x.2 A B (W' (J, P)) :: T₃)) 1 at hcs
  rw [← e, ← e', sb] at hcs
  let z : TowerStage := stateStage ls base (configPieces u ls base ν W) q J
  let z' : TowerStage := stateStage ls base (configPieces u ls base ν W') q' J
  have hz : towerAfter (belowMultiplicities u ls base ν J).sum [z] =
      (aboveMultiplicities u ls base ν J).sum := fs'
  have hz' : towerAfter (belowMultiplicities u ls base ν J).sum [z'] =
      (aboveMultiplicities u ls base ν J).sum := gs'
  obtain ⟨g, R, hR⟩ := exists_retraction_circles (k := k) (C := []) le_rfl hcs
    (S := [z]) (S' := [z'])
    (IsotopyMove.of_wordMove (.of_eq (by simp [stagesWord, z, stateStage, TowerStage.word,
      configPieces])))
    (IsotopyMove.of_wordMove (.of_eq (by simp [stagesWord, z', stateStage, TowerStage.word,
      configPieces]))) hz hz'
    (by simp [stagesHShift, stagesWord, TowerStage.word, TowerStage.hShift, z, z', stateStage,
      configPieces, w₀, w₁])
    (by simp [stagesQShift, stagesHShift, TowerStage.qShift, TowerStage.hShift, z, z',
      stateStage]; omega)
  have hpost : towerAfter (aboveMultiplicities u ls base ν J).sum post = c := by
    have := hS
    rwa [eS, towerAfter_append, hm, show ∀ y, y :: post = [y] ++ post from fun _ => rfl,
      towerAfter_append, hz] at this
  obtain ⟨f, hf⟩ := exists_isLift (hS := hS) (hS' := hS') g (pre := pre) (post := post)
    (by simpa [z] using eS) (by simpa [z'] using eS') hm hpost
  obtain ⟨f', hf'⟩ := exists_isLift (hS := hS') (hS' := hS) R (pre := pre) (post := post)
    (by simpa [z'] using eS') (by simpa [z] using eS) hm hpost
  rw [hlen] at hf hf'
  refine ⟨f, f', fun hlt => (hf.isWindowRetract hf' hR).1 ?_,
    fun j hj => (hf.isWindowRetract hf' hR).2 _ (by omega)⟩
  rw [stateTower, List.range_succ, List.flatMap_append, List.length_append,
    length_flatMap_stateLevel le_rfl]
  simp [stateLevel]
  omega

end FoamCat

end
