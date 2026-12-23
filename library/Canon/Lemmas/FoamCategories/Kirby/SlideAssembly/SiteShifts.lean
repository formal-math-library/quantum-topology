/-
Shifts of the towers of a site, and isomorphisms of straight windows.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandPairs
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteJunctions
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WindowSaddles

/-!
# Shifts of the towers of a site

Windows of straight stages have one isomorphism up to a unit.  So the towers of a word on the two
bundles of a site whose shifts agree off the level and add up to the same there are isomorphic by
lifts of windows, and these isomorphisms commute up to units with the classes of the words that
close no circle and are apart.  The classes from bands to straight strands are composed of
saddles.

## Main results

* `FoamCat.IsWindowIso.eqUpToUnit_straight`: isomorphisms of straight windows.
* `FoamCat.TangleMarking.IsBandSite.exists_siteShift`: the isomorphisms between towers of a site.
* `FoamCat.exists_bandClasses`: classes from a band to straight strands.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [Field k]

/-- **A plain window is not zero.** -/
theorem IsPlainWindow.id_ne_zero {n c : ℕ} {S : List TowerStage} {D : Diagram n c} {H Q : ℤ}
    (h : IsPlainWindow k n c S D H Q) : 𝟙 (towerArrow k n S h.after) ≠ 0 := by
  obtain ⟨i⟩ := h.exists_iso
  have ht : IsTopPair (planarObj k h.planar Q) (planarObj k h.planar Q) :=
    isTopPair_planarObj h.smoothing h.smoothing (isApart_birth D 0 0) (by simp)
  intro H0
  refine topClass_ne_zero H ht ?_
  rw [topClass_self H h.smoothing ht]
  exact i.inv_hom_id.symm.trans (by rw [← Category.id_comp i.hom, H0]; simp)

/-- **Isomorphisms of straight windows agree up to units.** -/
theorem IsWindowIso.eqUpToUnit_straight {n b pos l l' : ℕ} {S S' : List TowerStage}
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {θ θ' : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (hθ : IsWindowIso pos l l' θ)
    (hθ' : IsWindowIso pos l l' θ')
    (hw : ∀ pre B post, S' = pre ++ (B ++ post) → pre.length = pos → B.length = l' →
      stagesWord B = []) : EqUpToUnit k θ θ' := by
  have := hθ'.isIso
  have key : EqUpToUnit k (CategoryTheory.inv θ' ≫ θ) (𝟙 _) := by
    obtain ⟨m, c, B, B', hB, hB', G, hl, hl', hG, hlift⟩ := hθ'.inv.comp hθ
    obtain ⟨pre, post, hpre, hpost, eS, eS', hlp, -⟩ := id hlift
    obtain ⟨rfl, -⟩ := List.append_inj (List.append_cancel_left (eS.symm.trans eS'))
      (hl.trans hl'.symm)
    have e := hw pre B post eS hlp hl
    obtain rfl : m = c := by
      rw [← hB, ← wordAfter_stagesWord, e]
      rfl
    have W : IsPlainWindow k m m B _ (stagesHShift B) (stagesQShift B) :=
      ⟨e.symm ▸ ⟨trivial, rfl, rfl⟩, e.symm ▸ HasSmoothing.nil m, rfl, rfl⟩
    have hG0 : G ≠ 0 := fun h0 => W.id_ne_zero
      (show 𝟙 (towerArrow k m B hB) = 0 by
        have e₀ := IsIso.hom_inv_id G
        generalize CategoryTheory.inv G = G' at e₀
        rw [h0, Limits.zero_comp] at e₀
        exact e₀.symm)
    exact hlift.eqUpToUnit (hlp ▸ IsLift.id_lift eS hpre hpost) (W.eqUpToUnit_id hG0)
  simpa using key.comp_left θ'

/-- A band among straight strands, with its diagram. -/
theorem exists_movedBand {n off c l : ℕ} (hc : off + c + 2 * l ≤ n) :
    IsPlanarWord n n ((bandWord c l).map (PlanarPiece.move off)) ∧
      ∃ D : Diagram n n, HasSmoothing k n ((bandWord c l).map (PlanarPiece.move off)) D 0 ∧
        IsBandDiagram (off + c) l D := by
  rw [map_move_bandWord]
  exact ⟨isPlanarWord_bandWord hc, exists_hasSmoothing_bandWord k hc⟩

/-- **A nonzero class from a band to straight strands** is a saddle followed by one from the band
of one cap and cup less, up to a unit. -/
theorem exists_bandClasses {n off c l : ℕ} (hc : off + c + 2 * (l + 1) ≤ n) {h q q₁ q₂ : ℤ}
    (e : q - q₁ = -1) (e₂ : q₁ - q₂ = -(l : ℤ))
    {p₀ : IsPlanarWord n n ((bandWord c (l + 1)).map (PlanarPiece.move off))}
    {p₁ : IsPlanarWord n n ((bandWord (c + 1) l).map (PlanarPiece.move off))}
    {p₂ : IsPlanarWord n n ([] : List PlanarPiece)}
    {V : towerArrow k n [(h, q, (bandWord c (l + 1)).map (PlanarPiece.move off))] p₀.after ⟶
      towerArrow k n [(h, q₂, ([] : List PlanarPiece))] p₂.after} (hV : V ≠ 0) :
    ∃ (U : towerArrow k n [(h, q, (bandWord c (l + 1)).map (PlanarPiece.move off))] p₀.after ⟶
        towerArrow k n [(h, q₁, (bandWord (c + 1) l).map (PlanarPiece.move off))] p₁.after)
      (U₂ : towerArrow k n [(h, q₁, (bandWord (c + 1) l).map (PlanarPiece.move off))] p₁.after ⟶
        towerArrow k n [(h, q₂, ([] : List PlanarPiece))] p₂.after),
      U ≠ 0 ∧ U₂ ≠ 0 ∧ EqUpToUnit k V (U ≫ U₂) := by
  revert p₀ p₁ V
  rw [map_move_bandWord, map_move_bandWord]
  intro p₀ p₁ V hV
  have t₁ : IsTopPair (planarObj k p₀ q) (planarObj k p₁ q₁) :=
    isTopPair_bandWord (by omega) hc (by omega) (by omega)
  have t₂ : IsTopPair (planarObj k p₁ q₁) (planarObj k p₂ q₂) :=
    isTopPair_bandWord (c' := off + c + (l + 1)) (m' := 0) (hp' := p₂) (by omega) (by omega)
      (by omega) (by omega)
  have t : IsTopPair (planarObj k p₀ q) (planarObj k p₂ q₂) :=
    isTopPair_bandWord (c' := off + c + (l + 1)) (m' := 0) (hp' := p₂) (by omega) hc
      (by omega) (by omega)
  obtain ⟨D₁, hD₁, -⟩ := exists_hasSmoothing_bandWord k (show off + (c + 1) + 2 * l ≤ n by omega)
  obtain ⟨s, rfl⟩ := exists_eq_smul_topClass h t V
  exact ⟨topClass h t₁, topClass h t₂, topClass_ne_zero h t₁, topClass_ne_zero h t₂,
    Units.mk0 s (fun e => hV (by rw [e, zero_smul])),
    by rw [topClass_comp_of_isTopPair h t₁ t₂ hD₁ t, Units.val_mk0]⟩

namespace TangleMarking.IsBandSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a P₀ : ℕ}

/-- **The window of the towers of a site is straight around the word.** -/
theorem exists_shiftWindow (h : M.IsBandSite m i a P₀) {q q' p p' : ℕ → ℤ}
    (hlo : ∀ l < (M.point i).1, q l = p l) (hhi : ∀ l, (M.point i).1 < l → q' l = p' l) :
    ∃ pre post : List TowerStage, pre.length = 2 * (M.point i).1 ∧
      towerAfter u.length pre = M.siteStrands m i ∧
      towerAfter (M.siteStrands m i) post = v.length ∧
      (∀ g β, M.siteTower m i P₀ q q' g β = pre ++
        ([(0, q (M.point i).1, []), (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))),
          (0, q' (M.point i).1, [])] ++ post)) ∧
      ∀ g β, M.siteTower m i P₀ p p' g β = pre ++
        ([(0, p (M.point i).1, []), (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))),
          (0, p' (M.point i).1, [])] ++ post) := by
  set j := (M.point i).1 with hj
  set ν := segmentBase T.layers m
  set P := lowerPieces u T.layers (cableBase m) ν (fun _ => []) (M.siteLevel m i) j
  set P' := upperPieces u T.layers (cableBase m) ν (fun _ => []) (M.siteLevel m i) j
  have cut := fun (s s' : ℕ → ℤ) (hs : ∀ l < j, s l = p l) (hs' : ∀ l, j < l → s' l = p' l)
      (g : ℤ) (β : List PlanarPiece) => middleTower_surgery_middle
    (ls := T.layers) (base := cableBase m) (μ := ν) (P := P) (Q := P) (P' := P') (Q' := P')
    (q := s) (s := p) (q' := s') (s' := p')
    (γ := (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀)))) (γ₁ := (0, 0, []))
    h.lt (fun _ _ => rfl) hs (fun _ _ => rfl) hs'
  obtain ⟨pre, post, hl, hpre, e₀, e₀'⟩ := cut q q' hlo hhi 0 []
  have single : ∀ (R : ℕ → ℤ) (R' : ℕ → ℤ),
      M.siteTower m i P₀ R R' 0 [] = pre ++ ([stateStage T.layers (cableBase m) P R j, (0, 0, []),
        stateStage T.layers (cableBase m) P' R' j] ++ post) →
      stateStage T.layers (cableBase m) P R j = ((0 : ℤ), R j, ([] : List PlanarPiece)) ∧
      stateStage T.layers (cableBase m) P' R' j = ((0 : ℤ), R' j, ([] : List PlanarPiece)) := by
    intro R R' e
    obtain ⟨pre', post', X, Z, hl', hX, hZ, hXh, hZh, hXq, hZq, e'⟩ := h.exists_siteWindow R R' 0 []
    obtain ⟨-, eh⟩ := List.append_inj (e.symm.trans e') (hl.trans hl'.symm)
    simp only [List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, true_and] at eh
    exact ⟨eh.1 ▸ Prod.ext hXh (Prod.ext hXq hX), eh.2.1 ▸ Prod.ext hZh (Prod.ext hZq hZ)⟩
  obtain ⟨eX, eZ⟩ := single q q' e₀
  obtain ⟨eX', eZ'⟩ := single p p' e₀'
  have hpre' : towerAfter u.length pre = M.siteStrands m i := hpre ▸ h.towerAfter_below_cut q
  have same : ∀ (s s' : ℕ → ℤ), (∀ l < j, s l = p l) → (∀ l, j < l → s' l = p' l) → ∀ g β,
      M.siteTower m i P₀ s s' g β = pre ++
        ([stateStage T.layers (cableBase m) P s j,
          (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))),
          stateStage T.layers (cableBase m) P' s' j] ++ post) := fun s s' hs hs' g β => by
    obtain ⟨pre', post', hl', -, e, e'⟩ := cut s s' hs hs' g β
    obtain ⟨rfl, et⟩ := List.append_inj (e₀'.symm.trans e') (hl.trans hl'.symm)
    obtain rfl : post = post' := List.append_cancel_left et
    exact e
  have all : ∀ g β, M.siteTower m i P₀ q q' g β = pre ++
        ([(0, q j, []), (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))),
          (0, q' j, [])] ++ post) ∧
      M.siteTower m i P₀ p p' g β = pre ++
        ([(0, p j, []), (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))),
          (0, p' j, [])] ++ post) := fun g β =>
    ⟨by rw [same q q' hlo hhi g β, eX, eZ],
      by rw [same p p' (fun _ _ => rfl) (fun _ _ => rfl) g β, eX', eZ']⟩
  refine ⟨pre, post, hl, hpre', ?_, fun g β => (all g β).1, fun g β => (all g β).2⟩
  have := h.towerAfter_siteTower q q' 0 (β := []) ⟨trivial, rfl, rfl⟩
  rw [(all 0 []).1, towerAfter_append, hpre', towerAfter_append] at this
  exact this

/-- **Towers of a site with shifts of the same sums are isomorphic** by lifts of windows, which
commute up to units with the lifts of nonzero classes of words without circles that are apart. -/
theorem exists_siteShift (h : M.IsBandSite m i a P₀) {q q' p p' : ℕ → ℤ} {d : ℤ}
    (hlo : ∀ l < (M.point i).1, q l = p l) (hhi : ∀ l, (M.point i).1 < l → q' l = p' l)
    (hj : q (M.point i).1 + q' (M.point i).1 = p (M.point i).1 + p' (M.point i).1 + d) :
    ∃ Φ : ∀ {g g' : ℤ}, g + d = g' → ∀ {β : List PlanarPiece} (hβ : M.IsSiteWord m i P₀ β),
        h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ,
      (∀ {g g' : ℤ} (e : g + d = g') {β : List PlanarPiece} (hβ : M.IsSiteWord m i P₀ β),
        IsWindowIso (2 * (M.point i).1) 3 3 (Φ e hβ)) ∧
      ∀ {g g₁ g' g₁' δ : ℤ} (e : g + d = g') (e₁ : g₁ + d = g₁') {β β₁ : List PlanarPiece}
        {hβ : M.IsSiteWord m i P₀ β} {hβ₁ : M.IsSiteWord m i P₀ β₁}
        {D D₁ : Diagram (M.siteStrands m i) (M.siteStrands m i)},
        HasSmoothing k _ (β.map (PlanarPiece.move (M.siteOffset m i P₀))) D 0 →
        HasSmoothing k _ (β₁.map (PlanarPiece.move (M.siteOffset m i P₀))) D₁ 0 →
        IsApart δ D 0 D₁ 0 → -1 ≤ δ → g - g₁ = δ →
      ∀ {U : siteStage k g hβ ⟶ siteStage k g₁ hβ₁} {U' : siteStage k g' hβ ⟶ siteStage k g₁' hβ₁}
        {F : h.siteArrow k q q' g hβ ⟶ h.siteArrow k q q' g₁ hβ₁}
        {F' : h.siteArrow k p p' g' hβ ⟶ h.siteArrow k p p' g₁' hβ₁},
        U ≠ 0 → U' ≠ 0 → IsLift (2 * (M.point i).1 + 1) U F →
        IsLift (2 * (M.point i).1 + 1) U' F' →
        EqUpToUnit k (Φ e hβ ≫ F') (F ≫ Φ e₁ hβ₁) := by
  obtain ⟨pre, post, hl, hpre, hpost, eS, eS'⟩ := h.exists_shiftWindow hlo hhi
  set j := (M.point i).1
  set N := M.siteStrands m i
  set o := M.siteOffset m i P₀
  have p₀ : IsPlanarWord N N ([] : List PlanarPiece) := ⟨trivial, rfl, rfl⟩
  have step : ∀ {g g' : ℤ}, g + d = g' → ∀ {β : List PlanarPiece}
      (hβ : M.IsSiteWord m i P₀ β),
      ∃ (G : towerArrow k N [((0 : ℤ), q j, ([] : List PlanarPiece)),
          (0, g, β.map (PlanarPiece.move o)), (0, q' j, [])] (towerAfter_planarWindow p₀ hβ p₀) ⟶
        towerArrow k N [((0 : ℤ), p j, ([] : List PlanarPiece)),
          (0, g', β.map (PlanarPiece.move o)), (0, p' j, [])] (towerAfter_planarWindow p₀ hβ p₀))
        (F : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ),
        IsIso G ∧ IsLift (2 * j) G F := fun {g g'} e {β} hβ => by
    obtain ⟨G, hG⟩ := exists_planarWindow (k := k) (hx := 0) (qx := q j) (hy := 0) (qy := g)
      (hz := 0) (qz := q' j) (hx' := 0) (qx' := p j) (hy' := 0) (qy' := g') (hz' := 0)
      (qz' := p' j) p₀ hβ p₀ p₀ hβ p₀ (.refl _ _) rfl (by omega)
    obtain ⟨F, hF⟩ := exists_isLift G (hS := h.towerAfter_siteTower q q' g hβ)
      (hS' := h.towerAfter_siteTower p p' g' hβ) (eS g β) (eS' g' β) hpre hpost
    exact ⟨G, F, hG, hl ▸ hF⟩
  choose G F hG hF using @step
  refine ⟨@F, fun {g g'} e {β} hβ => ⟨_, _, _, _, _, _, G e hβ, rfl, rfl, hG e hβ, hF e hβ⟩,
    fun {g g₁ g' g₁' δ} e e₁ {β β₁ hβ hβ₁ D D₁} hD hD₁ ha hδ hg {U U' A A'} hU hU' hA hA' => ?_⟩
  have := hG e hβ
  have := hG e₁ hβ₁
  have apart : ∀ A A₁ : Diagram N N, HasSmoothing k N (β.map (PlanarPiece.move o)) A 0 →
      HasSmoothing k N (β₁.map (PlanarPiece.move o)) A₁ 0 → IsApart δ A 0 A₁ 0 :=
    fun A A₁ hA hA₁ => by
      obtain ⟨rfl, -⟩ := hA.unique hD
      obtain ⟨rfl, -⟩ := hA₁.unique hD₁
      exact ha
  obtain ⟨-, f, hf, hfU⟩ := exists_middleWindow (hx := 0) (qx := q j) (hz := 0) (qz := q' j)
    p₀ hβ hβ₁ p₀ (by simpa using hD) (by simpa using hD₁) apart hδ hg hU
  obtain ⟨-, f', hf', hfU'⟩ := exists_middleWindow (hx := 0) (qx := p j) (hz := 0) (qz := p' j)
    p₀ hβ hβ₁ p₀ (by simpa using hD) (by simpa using hD₁) apart hδ (by omega) hU'
  obtain ⟨A₂, hA₂⟩ := exists_isLift f (hS := h.towerAfter_siteTower q q' g hβ)
    (hS' := h.towerAfter_siteTower q q' g₁ hβ₁) (eS g β) (eS g₁ β₁) hpre hpost
  obtain ⟨A₂', hA₂'⟩ := exists_isLift f' (hS := h.towerAfter_siteTower p p' g' hβ)
    (hS' := h.towerAfter_siteTower p p' g₁' hβ₁) (eS' g' β) (eS' g₁' β₁) hpre hpost
  rw [hl] at hA₂ hA₂'
  obtain rfl : A₂ = A := (hfU hA₂).eq hA
  obtain rfl : A₂' = A' := (hfU' hA₂').eq hA'
  refine ((hF e hβ).comp hA₂').eqUpToUnit (hA₂.comp (hF e₁ hβ₁)) ?_
  exact eqUpToUnit_planarWindow hf' hf (show IsPlanarWord N N ([] ++ _ ++ []) by simpa using hβ)
    (show IsPlanarWord N N ([] ++ _ ++ []) by simpa using hβ₁)
    (show HasSmoothing k N ([] ++ _ ++ []) D 0 by simpa using hD)
    (show HasSmoothing k N ([] ++ _ ++ []) D₁ 0 by simpa using hD₁) ha rfl
    (by simp only [TowerStage.qShift]; omega)

end TangleMarking.IsBandSite

end FoamCat

end
