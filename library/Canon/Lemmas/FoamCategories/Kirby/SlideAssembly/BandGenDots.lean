/-
Dots at the components off a band, through the levels of the band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandSetup
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherLevels
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TopEnds

/-!
# Dots at the other components

The mark of a component that is neither slid nor slid over stands in the band sum at the end of a
block, on the parallel of its mark in the diagram, and the cable has there the same strand.  A dot
there is, through the refinement of the top level and the sharing of its shifts, exactly the dot
at the same strand of a junction; it passes the saddle and is at the straight level the dot of the
diagram, with no scalar.

## Main results

* `FoamCat.BandFrame.exists_point_pushedMarking`: the level of a mark off the band.
* `FoamCat.BandFrame.markedStrand_pushedMarking_of_ne`: its strand.
* `FoamCat.TangleMarking.IsBandSite.exists_markDot_share`: dots of marks through sharings.
* `FoamCat.BandFrame.markDot_square`: **the square of a dot at another component**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ k, J = some k → M.point k = (j₀, posZ))

include F hi hJ

/-- **A mark off the band stands at an end of a block**: below the band at a level up to the cut,
or above it at a level from the cut on. -/
theorem exists_point_pushedMarking {c : Fin r} (hc : c ≠ i) :
    0 < (M.point c).1 ∧ (M.point c).1 < T.layers.length ∧
      (((M.point c).1 ≤ j₀ ∧ ((F.pushedMarking M hi hJ).point c).1 =
          blockBottom (pushOffStrands i J side flip) T.layers (M.point c).1) ∨
        (j₀ ≤ (M.point c).1 ∧ ((F.pushedMarking M hi hJ).point c).1 =
          blockBottom (pushOffStrands i J side flip) T.layers (M.point c).1 + 2)) ∧
      ((F.pushedMarking M hi hJ).point c).2 =
        lanePlace (pushOffStrands i J side flip) (levelWord u T.layers (M.point c).1)
          (M.point c).2 0 := by
  obtain ⟨y, hy, hyc, -⟩ := M.exists_markStrand c
  obtain ⟨hpos, hlt⟩ := levelWord_name_inner T hy hyc
  have h₀ : 0 < (M.path c).length := Nat.lt_of_succ_lt (M.one_lt_length_path c)
  obtain ⟨-, hlevel⟩ := M.path_layer c h₀
  rw [F.point_pushedMarking M hi hJ c, originalLane, if_neg hc]
  refine ⟨hpos, hlt, ?_, rfl⟩
  simp only [lanePoint]
  rcases hlevel (Or.inl rfl) with e | e <;> split_ifs with hk
  · exact Or.inl ⟨by omega, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩
  · exact Or.inl ⟨by omega, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

/-- **The strand of a parallel off the band** is that of the diagram, if the bundles have the
widths of the parallels in them. -/
theorem markedStrand_pushedMarking_of_ne {c : Fin r} (hc : c ≠ i) {m m' : Fin r → ℕ}
    (hcol : ∀ y : TangleStrand r,
      cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y)) (a : ℕ) :
    (F.pushedMarking M hi hJ).markedStrand m' c a = M.markedStrand m c a := by
  obtain ⟨y, hy, hyc, hup⟩ := M.exists_markStrand c
  obtain ⟨-, hlt, hlev, hpl⟩ := F.exists_point_pushedMarking M hi hJ hc
  have hy' : y.1 ≠ some i := fun e => hc (Option.some.inj (hyc.symm.trans e))
  have hD : pushOffStrands i J side flip y = [y] := by simp [pushOffStrands, hy']
  obtain ⟨mid, hmid, -, hlayers⟩ := F.layers
  have hj₀ : j₀ < T.layers.length := (levelWord_name_inner T F.w_at F.w_eq).2
  obtain ⟨hlow, hupp⟩ := levelWord_pushedLevels (isDoubling_pushOffStrands i J side flip)
    (fun b => by simp [pushOffStrands]) hlayers hj₀ (l := (M.point c).1)
  have hw : levelWord u T'.layers ((F.pushedMarking M hi hJ).point c).1 =
      (levelWord u T.layers (M.point c).1).flatMap (pushOffStrands i J side flip) := by
    rcases hlev with ⟨hl, e⟩ | ⟨hl, e⟩ <;> rw [e]
    · exact hlow hl
    · exact hmid ▸ hupp hl hlt.le
  have hm : m' c = m c := by
    have := hcol y
    simpa [hD, hyc, cableBase] using this.symm
  rw [(F.pushedMarking M hi hJ).markedStrand_of_lanePlace m' hw hpl hy (a₀ := 0)
    (x := y) (up := y.2) (by simp [hD]) (by simp [hD, laneIndex, ← hyc]) a]
  simp only [TangleMarking.markedStrand, hy, Option.elim_some, ← hcol]
  simp [hD, laneIndex, hm]

/-- **A dot at a mark off the band, in the cut state**: exactly the dot at the same point of the
junction below or above the band. -/
theorem exists_pointDot_pushedMarking {c : Fin r} (hc : c ≠ i) {τ τ' : Fin r → ℤ}
    (hne : ∀ l, l ≠ c → τ' l = τ l) {mid : List (TangleLayer r)} (hmid : mid.length = 2)
    {base base' : Option (Fin r) → ℕ} {μ' : ℕ × ℕ → ℕ} {a : ℕ} {f : ℕ × ℕ → ℕ → ℕ}
    {ν : ℕ × ℕ → ℕ} {q q' s s' : ℕ → ℤ} {Ml Mu : List (List ℕ)}
    (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ base base' μ' a
      ((F.pushedMarking M hi hJ).levelShift fun l => -τ l) f ν q q' Ml Mu)
    (hs' : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ base base' μ' a
      ((F.pushedMarking M hi hJ).levelShift fun l => -τ' l) f ν s s' Ml Mu)
    {γ : TowerStage} (hγ : IsStageBlock (sideTops (hs.lowerBundles j₀)).sum
      (sideBottoms (hs.upperBundles j₀)).sum [γ] hs.middle)
    {k : Type} [CommRing k] {S S₁ R R₁ : List TowerStage}
    {hS : towerAfter u.length S = v.length} {hR : towerAfter u.length R = v.length}
    {hS₁ : towerAfter u.length S₁ = v.length} {hR₁ : towerAfter u.length R₁ = v.length}
    {θ : towerArrow k u.length S hS ⟶ towerArrow k u.length R hR}
    {θ₁ : towerArrow k u.length S₁ hS₁ ⟶ towerArrow k u.length R₁ hR₁}
    (hθ : IsRefinement u.length (stateStage T.layers base hs.lowerBundles q 0) [] (hs.items γ) θ)
    (hθ₁ : IsRefinement u.length (stateStage T.layers base hs'.lowerBundles s 0) []
      (hs'.items γ) θ₁)
    {P : ℕ ⊕ ℕ} {f₁ : towerArrow k u.length R hR ⟶ towerArrow k u.length R₁ hR₁}
    (hf₁ : IsPointDot (2 * ((F.pushedMarking M hi hJ).point c).1) P f₁) :
    ∃ (pos : ℕ) (g : towerArrow k u.length S hS ⟶ towerArrow k u.length S₁ hS₁),
      ((M.point c).1 ≤ j₀ ∧ pos = 2 * (M.point c).1 ∨
        j₀ ≤ (M.point c).1 ∧ pos = 2 * (M.point c).1 + 2) ∧
      IsPointDot pos P g ∧ g ≫ θ₁ = θ ≫ f₁ := by
  obtain ⟨hpos, hlt, hlev, -⟩ := F.exists_point_pushedMarking M hi hJ hc
  have hqf : ∀ x, x ≠ ((F.pushedMarking M hi hJ).point c).1 →
      (F.pushedMarking M hi hJ).levelShift (fun l => -τ' l) x =
        (F.pushedMarking M hi hJ).levelShift (fun l => -τ l) x := fun x hx => by
    simp only [TangleMarking.levelShift]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l = c
    · subst hl
      simp [Ne.symm hx]
    · simp [hne l hl]
  rcases hlev with ⟨hle, e⟩ | ⟨hle, e⟩ <;> rw [e] at hqf hf₁
  · obtain ⟨g, hg, he⟩ := hs.exists_pointDot_lower hs' hγ hpos hle hqf hθ hθ₁ hf₁
    exact ⟨_, g, Or.inl ⟨hle, rfl⟩, hg, he⟩
  · replace hf₁ : IsPointDot (2 * (blockBottom (pushOffStrands i J side flip) T.layers
        (M.point c).1 + mid.length)) P f₁ := by rwa [hmid]
    rw [← hmid] at hqf
    obtain ⟨g, hg, he⟩ := hs.exists_pointDot_upper hs' hγ hle hlt.le hqf hθ hθ₁ hf₁
    exact ⟨_, g, Or.inr ⟨hle, rfl⟩, hg, he⟩

end BandFrame

namespace TangleMarking.IsBandSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T} {m : Fin r → ℕ}
  {i : Fin r} {a P₀ w : ℕ} (h : M.IsBandSite m i a P₀)
  (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w) {k : Type} [Field k]

/-- **A point dot off the band passes the saddle that takes off all caps**, with no scalar. -/
theorem pointDot_bandSaddle {N j : ℕ} (hN : j ≤ N) (hjw : j ≤ w) {q q' p p' : ℕ → ℤ}
    {g g₁ : ℤ} (hg : g - g₁ = -(j : ℤ)) {pos : ℕ} (hpos : pos ≠ 2 * (M.point i).1 + 1) {P : ℕ ⊕ ℕ}
    {D : h.bandArrow hw k q q' N j g ⟶ h.bandArrow hw k p p' N j g}
    {D₀ : h.bandArrow hw k q q' N 0 g₁ ⟶ h.bandArrow hw k p p' N 0 g₁}
    (hD : IsPointDot pos P D) (hD₀ : IsPointDot pos P D₀) :
    D ≫ h.bandSaddle hw k p p' (rfl : N = N) j 0 g g₁ =
      h.bandSaddle hw k q q' (rfl : N = N) j 0 g g₁ ≫ D₀ := by
  obtain ⟨D', hD', e⟩ := h.exists_otherDot hw hN hjw hg (Or.inl ⟨hpos, rfl, rfl⟩) hD₀
  rw [hD.eq hD']
  exact e

omit [Field k] in
include h hw in
/-- **A parallel off the two bundles runs straight past the band.** -/
theorem strandAfter_levelBand_markedStrand {N j : ℕ} {c : Fin r}
    (hlev : (M.point c).1 = (M.point i).1)
    (hplace : (M.point c).2 < P₀ ∨ P₀ + 1 < (M.point c).2) {x : ℕ}
    (hx : x < Function.update m i N c) :
    strandAfter ((M.levelBand i P₀ N w j).map
        (PlanarPiece.move (M.siteOffset (Function.update m i N) i P₀)))
      (M.markedStrand (Function.update m i N) c x) =
      some (M.markedStrand (Function.update m i N) c x) := by
  set m' := Function.update m i N with hm'
  obtain ⟨z, hz, hzc, -⟩ := M.exists_markStrand c
  rw [hlev] at hz
  have hb := (h.bundles_colour hw N).2
  rw [← hm'] at hb
  have mono : ∀ {A B : ℕ}, A ≤ B → M.siteOffset m' i A ≤ M.siteOffset m' i B := fun {A B} hAB => by
    simp only [TangleMarking.siteOffset]
    exact ((List.take_sublist_take_left hAB).map _).sum_le_sum fun _ _ => Nat.zero_le _
  have hnext : M.siteOffset m' i ((M.point c).2 + 1) =
      M.siteOffset m' i (M.point c).2 + m' c := by
    simp [TangleMarking.siteOffset, List.take_add_one, hz, hzc, cableBase]
  have hlo : M.siteOffset m' i (M.point c).2 ≤ M.markedStrand m' c x ∧
      M.markedStrand m' c x < M.siteOffset m' i ((M.point c).2 + 1) := by
    rw [hnext]
    simp only [TangleMarking.markedStrand, TangleMarking.siteOffset, hlev, hz, Option.elim_some]
    refine ⟨Nat.le_add_right _ _, ?_⟩
    split_ifs <;> omega
  by_cases hj : j ≤ N ∧ j ≤ w
  · have hc₀ : M.bandStart i P₀ N w j + 2 * j ≤ N + w := by
      simp only [bandStart]
      split_ifs <;> omega
    have hmap : (M.levelBand i P₀ N w j).map (PlanarPiece.move (M.siteOffset m' i P₀)) =
        bandWord (M.siteOffset m' i P₀ + M.bandStart i P₀ N w j) j := by
      rw [levelBand, if_pos hj, map_move_bandWord]
    rw [hmap]
    refine strandAfter_bandWord ?_
    rcases hplace with hlt | hlt
    · have := mono (show (M.point c).2 + 1 ≤ P₀ from hlt)
      omega
    · have := mono (show P₀ + 2 ≤ (M.point c).2 from hlt)
      omega
  · rw [levelBand, if_neg hj]
    rfl

omit hw in
/-- **A dot of a mark passes a sharing**: at another stage it stays, and at the lower or the upper
stage of the site, on a strand straight past the word, it becomes the dot at the lower stage. -/
theorem exists_markDot_share {β : List PlanarPiece} {hβ : M.IsSiteWord m i P₀ β}
    {q q' p p' s s' t t' : ℕ → ℤ} {g g' : ℤ}
    {Φ : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ}
    {Ψ : h.siteArrow k s s' g hβ ⟶ h.siteArrow k t t' g' hβ} (hΦ : h.IsSiteShare Φ)
    (hΨ : h.IsSiteShare Ψ) {pos x : ℕ}
    {G : h.siteArrow k q q' g hβ ⟶ h.siteArrow k s s' g hβ}
    (hG : IsPointDot pos (Sum.inl x) G) {pos' : ℕ}
    (hpos : (pos < 2 * (M.point i).1 ∨ 2 * (M.point i).1 + 2 < pos) ∧ pos' = pos ∧
        t (M.point i).1 = p (M.point i).1 ∧ t' (M.point i).1 = p' (M.point i).1 ∨
      (pos = 2 * (M.point i).1 ∨ pos = 2 * (M.point i).1 + 2) ∧
        pos' = 2 * (M.point i).1 ∧ x < M.siteStrands m i ∧
        strandAfter (β.map (PlanarPiece.move (M.siteOffset m i P₀))) x = some x ∧
        t (M.point i).1 = p (M.point i).1 + 2 ∧ t' (M.point i).1 = p' (M.point i).1) :
    ∃ D : h.siteArrow k p p' g' hβ ⟶ h.siteArrow k t t' g' hβ,
      IsPointDot pos' (Sum.inl x) D ∧ G ≫ Ψ = Φ ≫ D := by
  obtain ⟨e, lΦ⟩ := id hΦ
  obtain ⟨e', lΨ⟩ := id hΨ
  obtain ⟨pre, post, hpre, hpost, eq, ep, hl, -⟩ := id lΦ
  obtain ⟨pre', post', hpre', hpost', es, et, hl', -⟩ := id lΨ
  rcases hpos with ⟨hout, rfl, et₁, et₂⟩ | ⟨hwin, rfl, hx, hs, et₁, et₂⟩
  · obtain ⟨m₀, c₀, h₀, q₀, w₀, hw₀, y, hy, lG⟩ := id hG
    obtain ⟨A, R, hA, hR, eA, eA', hlA, -⟩ := id lG
    rw [et₁, et₂] at et
    have key := eA.symm.trans eq
    have key' := eA'.symm.trans es
    suffices hT : ∃ A' R', A'.length = A.length ∧ towerAfter u.length A' = m₀ ∧
        M.siteTower m i P₀ p p' g' β = A' ++ ([(h₀, q₀, w₀)] ++ R') ∧
        M.siteTower m i P₀ t t' g' β = A' ++ ([(h₀, q₀ + 2, w₀)] ++ R') ∧
        s (M.point i).1 = q (M.point i).1 ∧ s' (M.point i).1 = q' (M.point i).1 by
      obtain ⟨A', R', hlA', hA', eT, eT', es₁, es₂⟩ := hT
      have hR' : towerAfter c₀ R' = v.length := by
        have := h.towerAfter_siteTower p p' g' hβ
        rw [eT, towerAfter_append, hA', towerAfter_append] at this
        exact (congrArg (fun z => towerAfter z R') hw₀.symm).trans this
      obtain ⟨D, hD⟩ := exists_isPointDot (k := k) (P := Sum.inl x)
        (hS := h.towerAfter_siteTower p p' g' hβ) (hS' := h.towerAfter_siteTower t t' g' hβ)
        hw₀ hA' hR' eT eT' y hy
      rw [hlA', hlA] at hD
      exact ⟨D, hD, hΦ.comm_dot hΨ es₁ es₂ et₁ et₂ hout hG hD⟩
    rcases hout with hlt | hgt
    · obtain ⟨mid, rfl, rfl⟩ : ∃ mid, pre = A ++ ([(h₀, q₀, w₀)] ++ mid) ∧
          R = mid ++ ([(0, q (M.point i).1, []), (0, g, β.map (PlanarPiece.move
            (M.siteOffset m i P₀))), (0, q' (M.point i).1, [])] ++ post) := by
        rcases List.append_eq_append_iff.1 key with ⟨d, h₁, h₂⟩ | ⟨d, h₁, h₂⟩
        · obtain ⟨z, d, rfl⟩ := List.exists_cons_of_ne_nil (l := d) fun hd => by
            rw [hd, List.append_nil] at h₁
            rw [h₁] at hl
            omega
          obtain ⟨rfl, rfl⟩ : (h₀, q₀, w₀) = z ∧ R = d ++ _ := by simpa using h₂
          exact ⟨d, h₁, rfl⟩
        · have := congrArg List.length h₁
          simp only [List.length_append] at this
          omega
      obtain ⟨rfl, k₁⟩ := List.append_inj
        (show (A ++ ([(h₀, q₀ + 2, w₀)] ++ mid)) ++ _ = pre' ++ _ by simpa using key')
        (by simp at hl ⊢; omega)
      simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at k₁
      obtain ⟨e₁, e₂, rfl⟩ := k₁
      refine ⟨A, mid ++ ([(0, p (M.point i).1, []), (0, g', β.map (PlanarPiece.move
        (M.siteOffset m i P₀))), (0, p' (M.point i).1, [])] ++ post), rfl, hA, ?_, ?_,
        e₁.symm, e₂.symm⟩
      · rw [ep]
        simp
      · rw [et]
        simp
    · obtain ⟨mid, rfl, rfl⟩ : ∃ mid, A = pre ++ ([(0, q (M.point i).1, []), (0, g, β.map
          (PlanarPiece.move (M.siteOffset m i P₀))), (0, q' (M.point i).1, [])] ++ mid) ∧
          post = mid ++ ([(h₀, q₀, w₀)] ++ R) := by
        rcases List.append_eq_append_iff.1
          (show A ++ ([(h₀, q₀, w₀)] ++ R) = (pre ++ [(0, q (M.point i).1, []), (0, g, β.map
            (PlanarPiece.move (M.siteOffset m i P₀))), (0, q' (M.point i).1, [])]) ++ post by
            simpa using key) with ⟨d, h₁, h₂⟩ | ⟨d, h₁, h₂⟩
        · have := congrArg List.length h₁
          simp only [List.length_append, List.length_cons, List.length_nil] at this
          obtain rfl : d = [] := List.length_eq_zero_iff.1 (by omega)
          exact ⟨[], by simpa using h₁.symm, by simpa using h₂.symm⟩
        · exact ⟨d, by simpa using h₁, h₂⟩
      obtain ⟨rfl, k₁⟩ := List.append_inj
        (show pre ++ _ = pre' ++ _ by simpa using key') (hl.trans hl'.symm)
      simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at k₁
      obtain ⟨e₁, e₂, rfl⟩ := k₁
      refine ⟨pre ++ ([(0, p (M.point i).1, []), (0, g', β.map (PlanarPiece.move
        (M.siteOffset m i P₀))), (0, p' (M.point i).1, [])] ++ mid), R, by simp, ?_, ?_, ?_,
        e₁.symm, e₂.symm⟩
      · rw [← hA]
        simp [towerAfter_append, towerAfter_stage_cons, towerAfter, wordAfter, hpre, hβ.after]
      · rw [ep]
        simp
      · rw [et]
        simp
  · obtain ⟨pre₀, post₀, hl₀, -, -, eq₀, es₀, -⟩ :=
      h.exists_changedWindow hG (by omega)
    obtain ⟨rfl, k₁⟩ := List.append_inj (eq₀.symm.trans eq) (hl₀.trans hl.symm)
    obtain ⟨rfl, k₂⟩ := List.append_inj (es₀.symm.trans es) (hl₀.trans hl'.symm)
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at k₁ k₂
    subst k₁ k₂
    rw [et₁, et₂] at et
    obtain ⟨D, hD⟩ := exists_isPointDot (k := k) (P := Sum.inl x)
      (hS := h.towerAfter_siteTower p p' g' hβ) (hS' := h.towerAfter_siteTower t t' g' hβ)
      (wordAfter_straight _) hpre (post := [(0, g', β.map (PlanarPiece.move
        (M.siteOffset m i P₀))), (0, p' (M.point i).1, [])] ++ post₀)
      (by simp [towerAfter_stage_cons, towerAfter, hβ.after]; exact hpost)
      (by simpa using ep) (by simpa using et) _ (isPointAt_below hx)
    rw [hl₀] at hD
    refine ⟨D, hD, IsSiteDot.comm ?_ (h.isSiteDot_below hx hD) hΦ hΨ⟩
    rcases hwin with rfl | rfl
    · exact h.isSiteDot_below hx hG
    · exact (h.isSiteDot_iff_of_strand hx hx hs).2 (h.isSiteDot_above hx (Or.inl rfl) hG)

end TangleMarking.IsBandSite

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)

/-- **A step of the shift of another mark** on the shifts of the ladder at the level of the cut. -/
theorem ladderShift_dotStep {i c : Fin r} (hc : c ≠ i) {τ τ' : Fin r → ℤ}
    (hne : ∀ l, l ≠ c → τ' l = τ l) (hstep : τ c = τ' c + 2) :
    M.ladderShift i τ' (M.point i).1 = M.ladderShift i τ (M.point i).1 +
        (if (M.point c).1 = (M.point i).1 then 2 else 0) ∧
      M.ladderShift' i τ' (M.point i).1 = M.ladderShift' i τ (M.point i).1 := by
  refine ⟨?_, by simp [ladderShift']⟩
  simp only [ladderShift, levelShift]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  rw [Finset.sum_congr rfl fun l hl => by rw [hne l (Finset.mem_erase.1 hl).1]]
  simp only [if_neg hc]
  split_ifs <;> omega

end TangleMarking

namespace BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ k, J = some k → M.point k = (j₀, posZ))

include F hi hJ

/-- **A dot at a mark off the band, at the top level**: through a refinement and a sharing of the
shifts it is exactly the dot at the same parallel of the junction at its mark, the lower one at
the level of the band. -/
theorem exists_markDot_top {c : Fin r} (hc : c ≠ i) (hcJ : some c ≠ J) {m : Fin r → ℕ}
    {a₀ N W : ℕ} (h : M.IsBandSite m i a₀ (min posZ posW))
    (hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W) {m' : Fin r → ℕ}
    (hcol : ∀ y : TangleStrand r, cableBase (Function.update m i N) y.1 =
      cabledWidth (cableBase m') (pushOffStrands i J side flip y))
    {τ τ' : Fin r → ℤ} (hne : ∀ l, l ≠ c → τ' l = τ l) (hstep : τ c = τ' c + 2) {x : ℕ}
    (hx : x < Function.update m i N c) {mid : List (TangleLayer r)} (hmid : mid.length = 2)
    {μ' : ℕ × ℕ → ℕ} {a : ℕ} {φ : ℕ × ℕ → ℕ → ℕ} {ν : ℕ × ℕ → ℕ} {q q' s s' : ℕ → ℤ}
    {Ml Mu : List (List ℕ)}
    (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
      (cableBase (Function.update m i N)) (cableBase m') μ' a
      ((F.pushedMarking M hi hJ).levelShift fun l => -τ l) φ ν q q' Ml Mu)
    (hs' : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
      (cableBase (Function.update m i N)) (cableBase m') μ' a
      ((F.pushedMarking M hi hJ).levelShift fun l => -τ' l) φ ν s s' Ml Mu)
    {γ : TowerStage} (hγ : IsStageBlock (sideTops (hs.lowerBundles j₀)).sum
      (sideBottoms (hs.upperBundles j₀)).sum [γ] hs.middle)
    {k : Type} [Field k] {g g' : ℤ}
    {θA : h.bandArrow hw k q q' N W g ⟶ (F.pushedMarking M hi hJ).colourArrow k τ m'}
    {θA₁ : h.bandArrow hw k s s' N W g ⟶ (F.pushedMarking M hi hJ).colourArrow k τ' m'}
    (hθ : IsRefinement u.length (stateStage T.layers (cableBase (Function.update m i N))
      hs.lowerBundles q 0) [] (hs.items γ) θA)
    (hθ₁ : IsRefinement u.length (stateStage T.layers (cableBase (Function.update m i N))
      hs'.lowerBundles s 0) [] (hs'.items γ) θA₁) [IsIso θA]
    {θ : (F.pushedMarking M hi hJ).colourArrow k τ m' ⟶
      h.bandArrow hw k (M.ladderShift i τ) (M.ladderShift' i τ) N W g'}
    {θ₁ : (F.pushedMarking M hi hJ).colourArrow k τ' m' ⟶
      h.bandArrow hw k (M.ladderShift i τ') (M.ladderShift' i τ') N W g'}
    (hΦ : (h.colour N).IsSiteShare (θA ≫ θ)) (hΨ : (h.colour N).IsSiteShare (θA₁ ≫ θ₁))
    {f : (F.pushedMarking M hi hJ).colourArrow k τ m' ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ' m'}
    (hf : IsPointDot (2 * ((F.pushedMarking M hi hJ).point c).1)
      (Sum.inl ((F.pushedMarking M hi hJ).markedStrand m' c x)) f) :
    ∃ D : h.bandArrow hw k (M.ladderShift i τ) (M.ladderShift' i τ) N W g' ⟶
        h.bandArrow hw k (M.ladderShift i τ') (M.ladderShift' i τ') N W g',
      IsPointDot (if (M.point c).1 ≤ j₀ then 2 * (M.point c).1 else 2 * (M.point c).1 + 2)
          (Sum.inl (M.markedStrand (Function.update m i N) c x)) D ∧
        f ≫ θ₁ = θ ≫ D := by
  have hij : (M.point i).1 = j₀ := by rw [hi]
  rw [F.markedStrand_pushedMarking_of_ne M hi hJ hc hcol x] at hf
  obtain ⟨pos, G, hpos, hG, eG⟩ :=
    F.exists_pointDot_pushedMarking M hi hJ hc hne hmid hs hs' hγ hθ hθ₁ hf
  obtain ⟨e₁, e₂⟩ := M.ladderShift_dotStep hc hne hstep
  obtain ⟨D, hD, eD⟩ := (h.colour N).exists_markDot_share hΦ hΨ hG
    (pos' := if (M.point c).1 ≤ j₀ then 2 * (M.point c).1 else 2 * (M.point c).1 + 2) (by
    by_cases hl : (M.point c).1 = j₀
    · refine Or.inr ⟨?_, by rw [if_pos hl.le, hij, hl], ?_, ?_,
        by rw [e₁, if_pos (hl.trans hij.symm)],
        e₂⟩
      · rcases hpos with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
      · have := M.markedStrand_lt (Function.update m i N) c hx
        rw [hl, ← hij] at this
        exact this
      · refine h.strandAfter_levelBand_markedStrand hw (hl.trans hij.symm) ?_ hx
        have := F.point_not_mem_site M hi hc hcJ
        have := hl.trans hij.symm
        omega
    · refine Or.inl ⟨?_, ?_, by rw [e₁, if_neg (fun e => hl (e.trans hij)), add_zero], e₂⟩
      · rcases hpos with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ <;> omega
      · rcases hpos with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ <;> split_ifs <;> omega)
  refine ⟨D, hD, ?_⟩
  rw [← cancel_epi θA, ← Category.assoc, ← eG, Category.assoc, eD, Category.assoc]

/-- **The square of a dot at a mark off the band**, exactly: through the top level, the saddle
and the level without a band it is the dot of the diagram. -/
theorem markDot_square {c : Fin r} (hc : c ≠ i) (hcJ : some c ≠ J) {m : Fin r → ℕ}
    {a₀ N W : ℕ} (h : M.IsBandSite m i a₀ (min posZ posW))
    (hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W) (hWN : W ≤ N)
    {m' : Fin r → ℕ}
    (hcol : ∀ y : TangleStrand r, cableBase (Function.update m i N) y.1 =
      cabledWidth (cableBase m') (pushOffStrands i J side flip y))
    {τ τ' : Fin r → ℤ} (hne : ∀ l, l ≠ c → τ' l = τ l) (hstep : τ c = τ' c + 2) {x : ℕ}
    (hx : x < Function.update m i N c) {mid : List (TangleLayer r)} (hmid : mid.length = 2)
    {μ' : ℕ × ℕ → ℕ} {a : ℕ} {φ : ℕ × ℕ → ℕ → ℕ} {ν : ℕ × ℕ → ℕ} {q q' s s' : ℕ → ℤ}
    {Ml Mu : List (List ℕ)}
    (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
      (cableBase (Function.update m i N)) (cableBase m') μ' a
      ((F.pushedMarking M hi hJ).levelShift fun l => -τ l) φ ν q q' Ml Mu)
    (hs' : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
      (cableBase (Function.update m i N)) (cableBase m') μ' a
      ((F.pushedMarking M hi hJ).levelShift fun l => -τ' l) φ ν s s' Ml Mu)
    {γ : TowerStage} (hγ : IsStageBlock (sideTops (hs.lowerBundles j₀)).sum
      (sideBottoms (hs.upperBundles j₀)).sum [γ] hs.middle)
    {k : Type} [Field k] {g g' g₁ : ℤ} (hg : g' - g₁ = -(W : ℤ))
    {θA : h.bandArrow hw k q q' N W g ⟶ (F.pushedMarking M hi hJ).colourArrow k τ m'}
    {θA₁ : h.bandArrow hw k s s' N W g ⟶ (F.pushedMarking M hi hJ).colourArrow k τ' m'}
    (hθ : IsRefinement u.length (stateStage T.layers (cableBase (Function.update m i N))
      hs.lowerBundles q 0) [] (hs.items γ) θA)
    (hθ₁ : IsRefinement u.length (stateStage T.layers (cableBase (Function.update m i N))
      hs'.lowerBundles s 0) [] (hs'.items γ) θA₁) [IsIso θA]
    {θ : (F.pushedMarking M hi hJ).colourArrow k τ m' ⟶
      h.bandArrow hw k (M.ladderShift i τ) (M.ladderShift' i τ) N W g'}
    {θ₁ : (F.pushedMarking M hi hJ).colourArrow k τ' m' ⟶
      h.bandArrow hw k (M.ladderShift i τ') (M.ladderShift' i τ') N W g'}
    (hΦ : (h.colour N).IsSiteShare (θA ≫ θ)) (hΨ : (h.colour N).IsSiteShare (θA₁ ≫ θ₁))
    (Θ : ∀ (t : Fin r → ℤ) (p p' : ℕ → ℤ) (g : ℤ), M.IsCutShift i t p p' g →
      (M.colourArrow k t (Function.update m i N) ⟶ h.bandArrow hw k p p' N 0 g))
    (hΘ : ∀ {t t₁ : Fin r → ℤ} {p p' p₁ p₁' : ℕ → ℤ} {g : ℤ} (hp : M.IsCutShift i t p p' g)
      (hp₁ : M.IsCutShift i t₁ p₁ p₁' g) {pos pos' : ℕ} {P : ℕ ⊕ ℕ},
      (pos < 2 * (M.point i).1 ∧ pos' = pos ∨ 2 * (M.point i).1 < pos ∧ pos' = pos + 2) ∧
          p₁ (M.point i).1 = p (M.point i).1 ∧ p₁' (M.point i).1 = p' (M.point i).1 ∨
        pos = 2 * (M.point i).1 ∧ pos' = pos ∧ (∃ x, P = Sum.inl x) ∧
          p₁ (M.point i).1 = p (M.point i).1 + 2 ∧ p₁' (M.point i).1 = p' (M.point i).1 →
      ∀ {f : M.colourArrow k t (Function.update m i N) ⟶
          M.colourArrow k t₁ (Function.update m i N)}
        {D : h.bandArrow hw k p p' N 0 g ⟶ h.bandArrow hw k p₁ p₁' N 0 g},
        IsPointDot pos P f → IsPointDot pos' P D → f ≫ Θ t₁ p₁ p₁' g hp₁ = Θ t p p' g hp ≫ D)
    {τ₀ τ₀' : Fin r → ℤ}
    (hc₀ : M.IsCutShift i τ₀ (M.ladderShift i τ) (M.ladderShift' i τ) g₁)
    (hc₀' : M.IsCutShift i τ₀' (M.ladderShift i τ') (M.ladderShift' i τ') g₁)
    [IsIso (Θ _ _ _ _ hc₀)] [IsIso (Θ _ _ _ _ hc₀')]
    {f' : (F.pushedMarking M hi hJ).colourArrow k τ m' ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ' m'}
    (hf' : IsPointDot (2 * ((F.pushedMarking M hi hJ).point c).1)
      (Sum.inl ((F.pushedMarking M hi hJ).markedStrand m' c x)) f')
    {f : M.colourArrow k τ₀ (Function.update m i N) ⟶
      M.colourArrow k τ₀' (Function.update m i N)}
    (hf : IsPointDot (2 * (M.point c).1)
      (Sum.inl (M.markedStrand (Function.update m i N) c x)) f) :
    f' ≫ θ₁ ≫ h.bandSaddle hw k (M.ladderShift i τ') (M.ladderShift' i τ') (rfl : N = N) W 0 g' g₁ ≫
        inv (Θ _ _ _ _ hc₀') =
      θ ≫ h.bandSaddle hw k (M.ladderShift i τ) (M.ladderShift' i τ) (rfl : N = N) W 0 g' g₁ ≫
        inv (Θ _ _ _ _ hc₀) ≫ f := by
  have hij : (M.point i).1 = j₀ := by rw [hi]
  obtain ⟨D, hD, eD⟩ := F.exists_markDot_top M hi hJ hc hcJ h hw hcol hne hstep hx hmid hs hs' hγ
    hθ hθ₁ hΦ hΨ hf'
  have hpos : (if (M.point c).1 ≤ j₀ then 2 * (M.point c).1 else 2 * (M.point c).1 + 2) ≠
      2 * (M.point i).1 + 1 := by
    split_ifs <;> omega
  obtain ⟨U, V, hl, hU, -, e⟩ :=
    (h.colour N).exists_middleCut (M.ladderShift i τ) (M.ladderShift' i τ)
  obtain ⟨U', V', hl', -, -, e'⟩ :=
    (h.colour N).exists_middleCut (M.ladderShift i τ') (M.ladderShift' i τ')
  obtain ⟨D₀, hD₀⟩ :
      ∃ D₀ : h.bandArrow hw k (M.ladderShift i τ) (M.ladderShift' i τ) N 0 g₁ ⟶
          h.bandArrow hw k (M.ladderShift i τ') (M.ladderShift' i τ') N 0 g₁,
        IsPointDot (if (M.point c).1 ≤ j₀ then 2 * (M.point c).1 else 2 * (M.point c).1 + 2)
          (Sum.inl (M.markedStrand (Function.update m i N) c x)) D₀ := by
    refine hD.exists_replace (e _ _) (e' _ _) (e _ _) (e' _ _) (hl.trans hl'.symm) (by omega) ?_
    rw [hU]
    exact (h.isSiteWord_levelBand hw N 0).after.trans (h.isSiteWord_levelBand hw N W).after.symm
  obtain ⟨e₁, e₂⟩ := M.ladderShift_dotStep hc hne hstep
  have eΘ := hΘ hc₀ hc₀' (P := Sum.inl (M.markedStrand (Function.update m i N) c x))
    (pos := 2 * (M.point c).1)
    (pos' := if (M.point c).1 ≤ j₀ then 2 * (M.point c).1 else 2 * (M.point c).1 + 2) (by
      by_cases hl : (M.point c).1 = j₀
      · exact Or.inr ⟨by omega, if_pos hl.le, ⟨_, rfl⟩,
          by rw [e₁, if_pos (hl.trans hij.symm)], e₂⟩
      · refine Or.inl ⟨?_, by rw [e₁, if_neg (fun e => hl (e.trans hij)), add_zero], e₂⟩
        split_ifs <;> omega) hf hD₀
  have eΘ' : inv (Θ _ _ _ _ hc₀) ≫ f = D₀ ≫ inv (Θ _ _ _ _ hc₀') := by
    rw [IsIso.inv_comp_eq, ← reassoc_of% eΘ]
    simp
  rw [reassoc_of% eD, reassoc_of% h.pointDot_bandSaddle hw hWN le_rfl hg hpos hD hD₀, eΘ']

end BandFrame

end FoamCat

end
