/-
The dots of marks at the level of a band site, read in the middle stage there.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteWindows

/-!
# Marks at the level of the site

The cable is the tower of the site with straight strands between straight stages, if the shift of
the level of the mark is the sum of the three shifts.  The isomorphisms of their windows can be
chosen at all shifts at once so that they pass every dot exactly: a dot at the level becomes the
dot at the same strand of the middle stage, and dots at other places stay.

## Main definitions

* `FoamCat.TangleMarking.IsSiteShift`: the shifts of a tower of the site that match those of the
  cable.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_siteIso`: the isomorphisms and the dots.
* `FoamCat.stageDot_eq_of_arc`: dots at the two ends of an arc.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

section Straight

variable (k : Type) [Field k] (n : ℕ)

/-- **One straight stage is three**, at all shifts and exactly on the dots. -/
theorem exists_straightFamily :
    ∃ G : ∀ qx qy qz Q : ℤ, qz + qy + qx = Q →
        (towerArrow k n [((0 : ℤ), Q, [])] (b := n) rfl ⟶
          towerArrow k n [((0 : ℤ), qx, []), (0, qy, []), (0, qz, [])] (b := n) rfl),
      (∀ qx qy qz Q e, IsIso (G qx qy qz Q e)) ∧
      (∀ (x : Fin (n + n)) (qx qy qz Q : ℤ) (e : qz + qy + qx = Q),
        stageDot 0 Q [] rfl x ≫ G qx (qy + 2) qz (Q + 2) (by omega) =
          G qx qy qz Q e ≫
            innerDot (n := n) (m₁ := n) (m₂ := n) (c := n) (0 : ℤ) 0 0 rfl rfl rfl qx qy qz x) ∧
      ∀ (x : Fin n) (qx qy qz Q : ℤ) (e : qz + qy + qx = Q),
        stageDot 0 Q [] rfl (boundaryEquiv n n (Sum.inl x)) ≫
            G (qx + 2) qy qz (Q + 2) (by omega) =
          G qx qy qz Q e ≫ extendAbove (b := n) (c := n) (B := [((0 : ℤ), qx, [])])
            (B' := [((0 : ℤ), qx + 2, [])]) [(0, qy, []), (0, qz, [])] rfl rfl rfl rfl rfl
            (stageDot 0 qx [] rfl (boundaryEquiv n n (Sum.inl x))) := by
  obtain ⟨i⟩ := nonempty_iso_stages (k := k) (n := n) (c := n) (S := [((0 : ℤ), (0 : ℤ), [])])
    (S' := [((0 : ℤ), (0 : ℤ), []), (0, 0, []), (0, 0, [])])
    (.of_wordMove (WordMove.refl _ _)) rfl rfl rfl rfl
  let G₀ : towerArrow k n [((0 : ℤ), (0 : ℤ), [])] (b := n) rfl ≅
      towerArrow k n [((0 : ℤ), (0 : ℤ), []), (0, 0, []), (0, 0, [])] (b := n) rfl :=
    tangleKomIso i
  obtain ⟨G, hG, hdot, hlow⟩ := exists_stackFamily (k := k) (n := n) (m₁ := n) (m₂ := n) (c := n)
    0 0 0 (u := []) (w := []) (v := []) rfl rfl rfl (W := []) rfl (qx₀ := 0) (qy₀ := 0)
    (qz₀ := 0) G₀.hom
  refine ⟨G, hG, fun x qx qy qz Q e => hdot ?_ qx qy qz Q e, hlow⟩
  obtain ⟨y, rfl⟩ := (boundaryEquiv n n).surjective x
  rcases y with ⟨p, hp⟩ | ⟨p, hp⟩
  · exact leavesAt_strandAfter_below _ _ _ _ _ _ (show Fits n [] from trivial) hp hp
      rfl
  · exact leavesAt_strandAfter_above _ _ _ _ _ _ (show Fits n [] from trivial) hp hp
      rfl

end Straight

/-- **The two ends of an arc of a planar stage carry one dot.** -/
theorem stageDot_eq_of_arc {k : Type} [CommRing k] [Nontrivial k] {n b l : ℕ}
    {w : List PlanarPiece} (hp : IsPlanarWord n b w) {D : TemperleyLiebB.Diagram n b}
    (hs : HasSmoothing k n w D l) (h q : ℤ) (u : Fin n ⊕ Fin b) :
    stageDot (k := k) h q w hp.after (boundaryEquiv n b u) =
      stageDot h q w hp.after (boundaryEquiv n b (D.1 u)) := by
  rw [stageDot_eq_stageClass hp, stageDot_eq_stageClass hp,
    ← pair_boundaryEquiv (toDiagram_planarSmoothing (hp := hp) hs) u]
  exact congrArg (stageClass hp hp h) (WideSubcategory.hom_ext _ (congrArg (Cob3Dotl.homMk k)
    (addDots_congr _ ((Cobordism.id (planarSmoothing k hp)).rel_pair _) 1)))

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) {m : Fin r → ℕ}
  {i : Fin r} {a P₀ : ℕ}

/-- The shifts of a tower of the site that match the cable: the same at the other levels and the
same sum at the level of the mark. -/
def IsSiteShift (i : Fin r) (s : Fin r → ℤ) (q q' : ℕ → ℤ) (g : ℤ) : Prop :=
  let Q := M.levelShift fun c => -s c
  (∀ l < (M.point i).1, q l = Q l) ∧ (∀ l, (M.point i).1 < l → q' l = Q l) ∧
    q' (M.point i).1 + g + q (M.point i).1 = Q (M.point i).1

variable {M} (h : M.IsBandSite m i a P₀)

include h

/-- **The cable at the level of the site**: one straight stage for the three of the site. -/
theorem IsBandSite.exists_colourWindow {s : Fin r → ℤ} {q q' : ℕ → ℤ} {g : ℤ}
    (hs : M.IsSiteShift i s q q' g) :
    let j := (M.point i).1
    let N := (M.siteLevel m i).sum
    ∃ pre post : List TowerStage, pre.length = 2 * j ∧
      towerAfter u.length pre = N ∧ towerAfter N post = v.length ∧
      M.colourTower s m =
        pre ++ ([((0 : ℤ), M.levelShift (fun c => -s c) j, [])] ++ post) ∧
      M.siteTower m i P₀ q q' g [] =
        pre ++ ([((0 : ℤ), q j, []), (0, g, []), (0, q' j, [])] ++ post) := by
  intro j N
  set Q := M.levelShift fun c => -s c with hQ
  set base := cableBase m
  set μ := segmentBase T.layers m
  set cfg := configPieces u T.layers base μ fun _ => []
  have hj : j < T.layers.length := h.lt
  have hpos : j ≠ 0 := h.pos.ne'
  have hcfg : IsConfig u T.layers base μ fun _ => [] := M.isConfig_straight m i
  have hc := M.isCutConfig_straight (m := m) h.pos h.lt
  have ecol : M.colourTower s m = stateTower T.layers base μ cfg Q := by
    rw [← M.turnTower_colour (α := ⟨i, 0, 0, 0⟩) (β := ⟨i, 0, 0, 0⟩) rfl rfl, turnTower]
    have e : M.turnMultiplicity m (⟨i, 0, 0, 0⟩ : Turn r) ⟨i, 0, 0, 0⟩ = μ := by
      funext x
      simp [turnMultiplicity, turnExtra, μ]
    have e' : M.turnWords (⟨i, 0, 0, 0⟩ : Turn r) ⟨i, 0, 0, 0⟩ = fun _ => [] := by
      funext x
      simp [turnWords, turnCap, turnCup]
    rw [e, e']
  obtain ⟨pre, post, hl, hpre, e₁, e₂⟩ := middleTower_surgery_middle
    (γ := ((0 : ℤ), g, ([] : List PlanarPiece))) (γ₁ := ((0 : ℤ), g, ([] : List PlanarPiece)))
    (μ := μ) (base := base) (P := cfg) (q := Q) (P' := cfg) (q' := Q)
    (Q := lowerPieces u T.layers base μ (fun _ => []) (M.siteLevel m i) j) (s := q)
    (Q' := upperPieces u T.layers base μ (fun _ => []) (M.siteLevel m i) j) (s' := q') hj
    (fun l hl => by simp [cfg, configPieces, lowerPieces, if_neg hl.ne])
    (fun l hl => (hs.1 l hl).symm)
    (fun l hl => by simp [cfg, configPieces, upperPieces, if_neg hl.ne'])
    fun l hl => (hs.2.1 l hl).symm
  have hp : (M.point i).2 < (levelWord u T.layers j).length := by
    have hr : P₀ + 1 < (levelWord u T.layers j).length := h.inRange
    rcases h.mark with e | e <;> omega
  have straight : ∀ {A B : List ℕ}, IsLevel (levelWord u T.layers j) A B (fun _ => []) j →
      sideWord (levelPieces (levelWord u T.layers j) A B (fun _ => []) j) = [] := by
    intro A B hL
    obtain ⟨x, _, _, -, -, -, -, e⟩ := sideWord_levelPieces_single hL hp fun _ _ _ => rfl
    refine e.trans ?_
    cases x.2 <;> simp [pointPiece, turnWord]
  have stg : ∀ {P : ℕ → List (ℕ × List PlanarPiece)} (p : ℕ → ℤ), sideWord (P j) = [] →
      stateStage T.layers base P p j = ((0 : ℤ), p j, []) := fun p hP => by
    simp [stateStage, junctionBalance, hpos, hP]
  have wY : stateStage T.layers base cfg Q j = ((0 : ℤ), Q j, []) := stg Q (straight (hcfg j hj.le))
  have ewin : M.colourTower s m = pre ++ ([((0 : ℤ), Q j, [])] ++ post) := by
    rw [ecol, ← wY]
    have e := e₁
    simp only [middleTower, take_stateTower hj.le, drop_stateTower hj.le] at e
    have el : (List.range j).flatMap (stateLevel T.layers base μ cfg Q) = pre := hpre.symm
    rw [el, List.append_assoc] at e
    simp only [List.append_cancel_left_eq, List.cons_append, List.nil_append,
      List.cons.injEq, true_and] at e
    rw [stateTower, show List.range (T.layers.length + 1) =
      List.range j ++ List.range' j (T.layers.length + 1 - j) by
        rw [List.range_eq_range', List.range_eq_range',
          show T.layers.length + 1 = j + (T.layers.length + 1 - j) by omega,
          ← List.range'_append_1, Nat.zero_add, Nat.add_sub_cancel_left],
      List.flatMap_append, el, e]
    rfl
  have hN : towerAfter u.length pre = N := by
    rw [hpre, towerAfter_stateLevels hcfg.isState rfl hj.le]
    show (sideBottoms (configPieces u T.layers base μ (fun _ => []) j)).sum = N
    rw [hcfg.isState.bottoms_eq j hj.le, (M.multiplicities_siteLevel (m := m) h.pos hj).1]
  have hS : towerAfter u.length (M.colourTower s m) = v.length :=
    (congrArg (towerAfter u.length) ecol).trans (hcfg.towerAfter_stateTower T.isPath rfl _)
  rw [ewin, towerAfter_append, hN] at hS
  rw [List.singleton_append, towerAfter_stage_cons] at hS
  refine ⟨pre, post, hl, hN, hS, ewin, ?_⟩
  rw [siteTower, List.map_nil]
  refine e₂.trans ?_
  rw [stg (P := lowerPieces u T.layers base μ (fun _ => []) (M.siteLevel m i) j) q
      (straight (hc.lower j le_rfl)),
    stg (P := upperPieces u T.layers base μ (fun _ => []) (M.siteLevel m i) j) q'
      (straight (hc.upper j le_rfl hj.le))]

/-- **The cable and the tower of the site agree on dots**: isomorphisms lifted from one family of
isomorphisms of the windows at the cut.  A dot at the level of the site becomes the dot at the
same point of the middle stage, a dot at another place stays. -/
theorem IsBandSite.exists_siteIso (k : Type) [Field k] :
    let j := (M.point i).1
    let N := (M.siteLevel m i).sum
    let Q := fun s : Fin r → ℤ => M.levelShift (fun c => -s c) j
    ∃ (G : ∀ qx qy qz R : ℤ, qz + qy + qx = R →
        (towerArrow k N [((0 : ℤ), R, [])] (b := N) rfl ⟶
          towerArrow k N [((0 : ℤ), qx, []), (0, qy, []), (0, qz, [])] (b := N) rfl))
      (θ : ∀ (s : Fin r → ℤ) (q q' : ℕ → ℤ) (g : ℤ), M.IsSiteShift i s q q' g →
        ∀ (hX : towerAfter u.length (M.colourTower s m) = v.length)
          (hY : towerAfter u.length (M.siteTower m i P₀ q q' g []) = v.length),
          towerArrow k u.length _ hX ⟶ towerArrow k u.length _ hY),
      (∀ qx qy qz R e, IsIso (G qx qy qz R e)) ∧
      (∀ s q q' g (hs : M.IsSiteShift i s q q' g) hX hY, IsIso (θ s q q' g hs hX hY) ∧
        IsLift (2 * j) (G (q j) g (q' j) (Q s) hs.2.2) (θ s q q' g hs hX hY)) ∧
      (∀ {s t : Fin r → ℤ} {q q' : ℕ → ℤ} {g : ℤ} (hs : M.IsSiteShift i s q q' g)
        (ht : M.IsSiteShift i t q q' (g + 2)) {hX hY hX' hY'} {P : ℕ ⊕ ℕ}
        {f : towerArrow k u.length (M.colourTower s m) hX ⟶
          towerArrow k u.length (M.colourTower t m) hX'}
        {D : towerArrow k u.length (M.siteTower m i P₀ q q' g []) hY ⟶
          towerArrow k u.length (M.siteTower m i P₀ q q' (g + 2) []) hY'},
        IsPointDot (2 * j) P f → IsPointDot (2 * j + 1) P D →
          f ≫ θ t q q' (g + 2) ht hX' hY' = θ s q q' g hs hX hY ≫ D) ∧
      (∀ {s t : Fin r → ℤ} {q q' p p' : ℕ → ℤ} {g : ℤ} (hs : M.IsSiteShift i s q q' g)
        (ht : M.IsSiteShift i t p p' g), p j = q j → p' j = q' j →
        ∀ {hX hY hX' hY'} {pos pos' : ℕ} {P : ℕ ⊕ ℕ}
        {f : towerArrow k u.length (M.colourTower s m) hX ⟶
          towerArrow k u.length (M.colourTower t m) hX'}
        {D : towerArrow k u.length (M.siteTower m i P₀ q q' g []) hY ⟶
          towerArrow k u.length (M.siteTower m i P₀ p p' g []) hY'},
        pos < 2 * j ∧ pos' = pos ∨ 2 * j < pos ∧ pos' = pos + 2 →
        IsPointDot pos P f → IsPointDot pos' P D →
          f ≫ θ t p p' g ht hX' hY' = θ s q q' g hs hX hY ≫ D) ∧
      ∀ {s t : Fin r → ℤ} {q q' p p' : ℕ → ℤ} {g : ℤ} (hs : M.IsSiteShift i s q q' g)
        (ht : M.IsSiteShift i t p p' g), p j = q j + 2 → p' j = q' j →
        ∀ {hX hY hX' hY'} {x : ℕ}
        {f : towerArrow k u.length (M.colourTower s m) hX ⟶
          towerArrow k u.length (M.colourTower t m) hX'}
        {D : towerArrow k u.length (M.siteTower m i P₀ q q' g []) hY ⟶
          towerArrow k u.length (M.siteTower m i P₀ p p' g []) hY'},
        IsPointDot (2 * j) (Sum.inl x) f → IsPointDot (2 * j) (Sum.inl x) D →
          f ≫ θ t p p' g ht hX' hY' = θ s q q' g hs hX hY ≫ D := by
  intro j N Q
  obtain ⟨G, hG, hdot, hlow⟩ := exists_straightFamily k N
  have mk : ∀ (s : Fin r → ℤ) (q q' : ℕ → ℤ) (g : ℤ) (hs : M.IsSiteShift i s q q' g)
      (hX : towerAfter u.length (M.colourTower s m) = v.length)
      (hY : towerAfter u.length (M.siteTower m i P₀ q q' g []) = v.length),
      ∃ θ : towerArrow k u.length _ hX ⟶ towerArrow k u.length _ hY,
        IsLift (2 * j) (G (q j) g (q' j) (Q s) hs.2.2) θ := by
    intro s q q' g hs hX hY
    obtain ⟨pre, post, hl, hpre, hpost, eX, eY⟩ := h.exists_colourWindow hs
    obtain ⟨θ, hθ⟩ := exists_isLift (G (q j) g (q' j) (Q s) hs.2.2) (hS := hX) (hS' := hY)
      eX eY hpre hpost
    exact ⟨θ, hl ▸ hθ⟩
  choose θ hθ using mk
  have renamed : ∀ {qx qy qz R R' : ℤ} (e : qz + qy + qx = R) (e' : qz + qy + qx = R')
      {S S' : List TowerStage} {hS : towerAfter u.length S = v.length}
      {hS' : towerAfter u.length S' = v.length}
      {F : towerArrow k u.length S hS ⟶ towerArrow k u.length S' hS'} {b : ℕ},
      IsLift b (G qx qy qz R e) F → IsLift b (G qx qy qz R' e') F := by
    rintro qx qy qz R R' rfl rfl S S' hS hS' F b hF
    exact hF
  refine ⟨G, θ, hG, fun s q q' g hs hX hY => ?_, ?_, ?_, ?_⟩
  · have := hG (q j) g (q' j) (Q s) hs.2.2
    exact ⟨(hθ s q q' g hs hX hY).isIso, hθ s q q' g hs hX hY⟩
  · intro s t q q' g hs ht hX hY hX' hY' P f D hf hD
    obtain ⟨pre, post, hl, hpre, hpost, eX, eY⟩ := h.exists_colourWindow (m := m) hs
    obtain ⟨pre', post', hl', -, -, eX', eY'⟩ := h.exists_colourWindow (m := m) ht
    obtain ⟨-, all⟩ := middleTower_replace h.lt
      (show middleTower _ _ _ _ _ _ _ _ _ = _ from eY) hl
    obtain ⟨rfl, hh⟩ := List.append_inj
      ((all (0, g + 2, [])).symm.trans (show middleTower _ _ _ _ _ _ _ _ _ = _ from eY'))
      (hl.trans hl'.symm)
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hh
    subst hh
    have eQ : Q t = Q s + 2 := by
      have h₁ : q' j + g + q j = Q s := hs.2.2
      have h₂ : q' j + (g + 2) + q j = Q t := ht.2.2
      omega
    obtain ⟨n₁, c₁, h₁, q₁, w₁, hw₁, x, hx, lf⟩ := hf
    obtain ⟨A, R, hA, hR, eS, eS', hlA, -⟩ := id lf
    obtain ⟨rfl, e₁, rfl⟩ := cut_stage (eS.symm.trans eX) (hlA.trans hl.symm)
    simp only [Prod.mk.injEq] at e₁
    obtain ⟨rfl, rfl, rfl⟩ := e₁
    obtain rfl : n₁ = N := hA.symm.trans hpre
    obtain rfl : c₁ = N := hw₁.symm
    have hD₁ : IsPointDot (A.length + 1) P D := hlA.symm ▸ hD
    have lD := hD₁.isLift_innerDot (m₁ := N) (m₂ := N) (n := N) (c := N) (pre := A) (post := R)
      (P := P) (p := x) 0 0 0 (u := []) (w := []) (v := []) rfl rfl rfl hx eY
      (all (0, g + 2, [])) hpre hpost
    rw [hlA] at lD
    have lt' := renamed ht.2.2 (eQ ▸ ht.2.2 : q' j + (g + 2) + q j = Q s + 2)
      (hθ t q q' (g + 2) ht hX' hY')
    have l₁ := lf.comp lt'
    erw [hdot x (q j) g (q' j) (Q s) hs.2.2] at l₁
    exact l₁.eq ((hθ s q q' g hs hX hY).comp lD)
  · intro s t q q' p p' g hs ht ep ep' hX hY hX' hY' pos pos' P f D hpos hf hD
    obtain ⟨pre, post, hl, hpre, hpost, eX, eY⟩ := h.exists_colourWindow (m := m) hs
    have eQ : Q t = Q s := by
      have h₁ : q' j + g + q j = Q s := hs.2.2
      have h₂ : p' j + g + p j = Q t := ht.2.2
      omega
    have lθ := hθ s q q' g hs hX hY
    have lθ' : IsLift (2 * j) (G (q j) g (q' j) (Q s) hs.2.2) (θ t p p' g ht hX' hY') := by
      have key : ∀ {a a' b b' R R' : ℤ} (_ : a = b) (_ : a' = b') (_ : R = R') (e : a' + g + a = R)
          (e' : b' + g + b = R') {F : towerArrow k u.length (M.colourTower t m) hX' ⟶
            towerArrow k u.length (M.siteTower m i P₀ p p' g []) hY'},
          IsLift (2 * j) (G a g a' R e) F → IsLift (2 * j) (G b g b' R' e') F := by
        rintro a a' b b' R R' rfl rfl rfl e e' F hF
        exact hF
      exact key ep ep' eQ _ _ (hθ t p p' g ht hX' hY')
    -- one stage carries both dots
    obtain ⟨n₁, c₁, h₁, q₁, w₁, hw₁, x, hx, lf⟩ := hf
    obtain ⟨n₂, c₂, h₂, q₂, w₂, hw₂, y, hy, lD⟩ := hD
    obtain ⟨A, R, hA, -, eS, -, hlA, -⟩ := id lf
    obtain ⟨B, S, hB, -, eT, -, hlB, -⟩ := id lD
    have same : (h₁, q₁, w₁) = (h₂, q₂, w₂) ∧ n₁ = n₂ := by
      have e₁ : (M.colourTower s m)[pos]? = some (h₁, q₁, w₁) := by
        simp [eS, ← hlA]
      have e₂ : (M.siteTower m i P₀ q q' g [])[pos']? = some (h₂, q₂, w₂) := by
        simp [eT, ← hlB]
      have a₁ : A = (M.colourTower s m).take pos := by simp [eS, ← hlA]
      have a₂ : B = (M.siteTower m i P₀ q q' g []).take pos' := by simp [eT, ← hlB]
      rw [a₁] at hA
      rw [a₂] at hB
      rw [eX] at e₁ hA
      rw [eY] at e₂ hB
      rcases hpos with ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
      · have hlt' : pos' < pre.length := hl.symm ▸ hlt
        rw [List.getElem?_append_left hlt'] at e₁ e₂
        rw [List.take_append_of_le_length hlt'.le] at hA hB
        exact ⟨Option.some.inj (e₁.symm.trans e₂), hA.symm.trans hB⟩
      · obtain ⟨d, rfl⟩ : ∃ d, pos = pre.length + 1 + d := ⟨pos - (2 * j + 1), by omega⟩
        have d₁ : pre.length + 1 + d - pre.length = 1 + d := by omega
        have d₂ : pre.length + 1 + d + 2 - pre.length = 3 + d := by omega
        rw [List.getElem?_append_right (by omega), d₁] at e₁
        rw [List.getElem?_append_right (by omega), d₂] at e₂
        rw [List.take_append, List.take_of_length_le (by omega), d₁] at hA
        rw [List.take_append, List.take_of_length_le (by omega), d₂] at hB
        simp [Nat.add_comm 1, Nat.add_comm 3, towerAfter_append, towerAfter_stage_cons, hpre,
          towerAfter, wordAfter] at e₁ e₂ hA hB
        exact ⟨Option.some.inj (e₁.symm.trans e₂), hA.symm.trans hB⟩
    obtain ⟨es, rfl⟩ := same
    simp only [Prod.mk.injEq] at es
    obtain ⟨rfl, rfl, rfl⟩ := es
    obtain rfl : c₁ = c₂ := hw₁.symm.trans hw₂
    obtain rfl := hx.unique hy
    rcases hpos with ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
    · exact lf.comm_shift lθ' lθ lD rfl (by simp only [List.length_singleton]; omega)
    · exact (lθ.comm_shift lD lf lθ' (by simp) (by simp; omega)).symm
  · intro s t q q' p p' g hs ht ep ep' hX hY hX' hY' x f D hf hD
    obtain ⟨pre, post, hl, hpre, hpost, eX, eY⟩ := h.exists_colourWindow (m := m) hs
    obtain ⟨pre', post', hl', -, -, eX', eY'⟩ := h.exists_colourWindow (m := m) ht
    have eQ : Q t = Q s + 2 := by
      have h₁ : q' j + g + q j = Q s := hs.2.2
      have h₂ : p' j + g + p j = Q t := ht.2.2
      omega
    obtain ⟨n₁, c₁, h₁, q₁, w₁, hw₁, y, hy, lf⟩ := hf
    obtain ⟨A, R, hA, -, eS, eS', hlA, -⟩ := id lf
    obtain ⟨rfl, e₁, rfl⟩ := cut_stage (eS.symm.trans eX) (hlA.trans hl.symm)
    obtain ⟨rfl, -, rfl⟩ := cut_stage (eS'.symm.trans eX') (hlA.trans hl'.symm)
    simp only [Prod.mk.injEq] at e₁
    obtain ⟨rfl, rfl, rfl⟩ := e₁
    obtain rfl : n₁ = N := hA.symm.trans hpre
    obtain rfl : c₁ = N := hw₁.symm
    rw [ep, ep'] at eY'
    obtain ⟨n₂, c₂, h₂, q₂, w₂, hw₂, y', hy', lD⟩ := hD
    obtain ⟨B, S, hB, -, eT, -, hlB, -⟩ := id lD
    obtain ⟨rfl, e₂, rfl⟩ := cut_stage (eT.symm.trans eY) (hlB.trans hlA.symm)
    simp only [Prod.mk.injEq] at e₂
    obtain ⟨rfl, rfl, rfl⟩ := e₂
    obtain rfl : n₂ = N := hB.symm.trans hpre
    obtain rfl : c₂ = N := hw₂.symm
    obtain rfl := hy.unique hy'
    obtain ⟨z, rfl⟩ := (boundaryEquiv N N).surjective y
    obtain ⟨z', hz', rfl⟩ : ∃ z' : Fin N, (z' : ℕ) = x ∧ z = Sum.inl z' := by
      simp only [IsPointAt, Equiv.symm_apply_apply] at hy
      rcases z with z' | z' <;> simp at hy
      exact ⟨z', hy, rfl⟩
    obtain ⟨F, hF⟩ := exists_isLift (k := k)
      (extendAbove (b := N) (c := N) (B := [((0 : ℤ), q j, [])]) (B' := [((0 : ℤ), q j + 2, [])])
        [((0 : ℤ), g, []), (0, q' j, [])] rfl rfl rfl rfl rfl
        (stageDot 0 (q j) [] rfl (boundaryEquiv N N (Sum.inl z')))) (hS := hY) (hS' := hY')
      eY eY' hpre hpost
    obtain rfl : F = D := (hF.of_extendAbove (B := [((0 : ℤ), q j, [])])
      (B' := [((0 : ℤ), q j + 2, [])]) (hB := rfl) (hB' := rfl) (c := N)
      (g := stageDot 0 (q j) [] rfl (boundaryEquiv N N (Sum.inl z'))) rfl rfl rfl
      (by simp)).eq (hlB ▸ lD)
    have lt' := renamed ht.2.2 (eQ ▸ ht.2.2 : p' j + g + p j = Q s + 2)
      (hθ t p p' g ht hX' hY')
    have key : ∀ {a a' R : ℤ} (_ : a = q j + 2) (_ : a' = q' j) (e : a' + g + a = R)
        (e' : q' j + g + (q j + 2) = R) {F : towerArrow k u.length (M.colourTower t m) hX' ⟶
          towerArrow k u.length (M.siteTower m i P₀ p p' g []) hY'},
        IsLift (2 * j) (G a g a' R e) F → IsLift (2 * j) (G (q j + 2) g (q' j) R e') F := by
      rintro a a' R rfl rfl e e' F hF
      exact hF
    have eR : q' j + g + (q j + 2) = Q s + 2 := by
      have h₁ : q' j + g + q j = Q s := hs.2.2
      omega
    have l₁ := lf.comp (key ep ep' _ eR lt')
    erw [hlow z' (q j) g (q' j) (Q s) hs.2.2] at l₁
    exact l₁.eq ((hθ s q q' g hs hX hY).comp (hlB ▸ hF))

end TangleMarking

end FoamCat

end
