/-
Natural families between towers of a site at other shifts.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OffSiteAnnuli
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OffSiteSites
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteShifts

/-!
# Shifted families on a site

A natural family off a site gives maps between the towers of the site for all choices of the
shifts there with the same sums.  They commute up to units with the lifts of nonzero classes from
a band to straight strands, as these are composed of saddles.

## Main results

* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_bandLift`: saddles are enough.
* `FoamCat.TangleMarking.IsBandSite.exists_shiftedFamily`: natural families between towers of the
  site at other shifts.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {k : Type} [Field k]

namespace TangleMarking.IsBandSite

variable {M : TangleMarking T} {m m' : Fin r → ℕ} {i : Fin r} {a a' P₀ n₁ n₂ : ℕ}
  (h : M.IsBandSite m i a P₀) (h' : M.IsBandSite m' i a' P₀)
  (H : IsOffSite u T.layers (cableBase m) (M.point i).1 P₀ n₁ n₂ (segmentBase T.layers m)
    fun _ => [])
  (H' : IsOffSite u T.layers (cableBase m') (M.point i).1 P₀ n₁ n₂ (segmentBase T.layers m')
    fun _ => [])

include h H in
/-- The two bundles lie among the strands of the level. -/
theorem bundles_le : M.siteOffset m i P₀ + (n₁ + n₂) ≤ M.siteStrands m i := by
  obtain ⟨-, ea⟩ := M.multiplicities_siteLevel (m := m) (i := i) h.pos h.lt
  have e₁ := (H.getElem?_bundle false (Or.inl ⟨rfl, rfl⟩)).2
  have e₂ := (H.getElem?_bundle false (Or.inr ⟨rfl, rfl⟩)).2
  simp only [offSiteMid, cond_false, ea] at e₁ e₂
  have key := List.sum_take_add_sum_drop (M.siteLevel m i) (P₀ + 2)
  rw [show P₀ + 2 = P₀ + 1 + 1 from rfl, List.take_add_one, List.take_add_one, e₁, e₂] at key
  simp only [List.sum_append, Option.toList_some, List.sum_cons, List.sum_nil, add_zero] at key
  simp only [siteStrands, siteOffset, siteLevel, List.map_take] at key ⊢
  omega

include h in
/-- The three stages at the level have straight words if the word at the site is straight. -/
theorem stagesWord_siteWindow_nil {Q Q' : ℕ → ℤ} {x : ℤ} {pre B post : List TowerStage}
    (eT : M.siteTower m i P₀ Q Q' x [] = pre ++ (B ++ post))
    (hl : pre.length = 2 * (M.point i).1) (hlB : B.length = 3) : stagesWord B = [] := by
  obtain ⟨pre', post', Y, Z, hl', hY, hZ, -, -, -, -, e⟩ := h.exists_siteWindow Q Q' x []
  obtain ⟨rfl, e'⟩ := List.append_inj (eT.symm.trans e) (hl.trans hl'.symm)
  obtain ⟨rfl, -⟩ := List.append_inj e' hlB
  simp [stagesWord, TowerStage.word] at hY hZ ⊢
  simp [hY, hZ]

include h H in
/-- The saddle between two bands with one centre, among the strands of the level. -/
theorem exists_saddleClass {c l : ℕ} (hc : c + 2 * (l + 1) ≤ n₁ + n₂) {g g₁ : ℤ}
    (hg : g - g₁ = -1) {p₀ : M.IsSiteWord m i P₀ (bandWord c (l + 1))}
    {p₁ : M.IsSiteWord m i P₀ (bandWord (c + 1) l)} :
    ∃ D D₁ : Diagram (M.siteStrands m i) (M.siteStrands m i),
      HasSmoothing k _ ((bandWord c (l + 1)).map (PlanarPiece.move (M.siteOffset m i P₀))) D 0 ∧
      HasSmoothing k _ ((bandWord (c + 1) l).map (PlanarPiece.move (M.siteOffset m i P₀))) D₁ 0 ∧
      IsApart (-1) D 0 D₁ 0 ∧ ∃ U : siteStage k g p₀ ⟶ siteStage k g₁ p₁, U ≠ 0 := by
  have hle := h.bundles_le H
  obtain ⟨-, D, hD, bD⟩ := exists_movedBand (k := k) (c := c) (l := l + 1)
    (off := M.siteOffset m i P₀) (n := M.siteStrands m i) (by omega)
  obtain ⟨-, D₁, hD₁, bD₁⟩ := exists_movedBand (k := k) (c := c + 1) (l := l)
    (off := M.siteOffset m i P₀) (n := M.siteStrands m i) (by omega)
  have ha : IsApart (-1) D 0 D₁ 0 := by
    have := bD.isApart bD₁ (by omega) (by omega) (by omega)
    simpa using this
  exact ⟨D, D₁, hD, hD₁, ha, _,
    topClass_ne_zero 0 (isTopPair_planarObj (hp := p₀) (hp' := p₁) hD hD₁ ha hg)⟩

variable {q q' p p' : ℕ → ℤ} {d : ℤ}
  (Φ : ∀ {g g' : ℤ}, g + d = g' → ∀ {β : List PlanarPiece}
    (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β),
    h.siteArrow k q q' g (h.isSiteWord H hβ) ⟶ h'.siteArrow k p p' g' (h'.isSiteWord H' hβ))

/-- **A family that commutes with the saddles between bands commutes with the lifts of nonzero
classes from bands to straight strands**, up to units. -/
theorem eqUpToUnit_bandLift
    (hsad : ∀ {g g₁ g' g₁' : ℤ} (e : g + d = g') (e₁ : g₁ + d = g₁') {c l : ℕ}
      (hc : c + 2 * (l + 1) ≤ n₁ + n₂) (hc₁ : c + 1 + 2 * l ≤ n₁ + n₂), g - g₁ = -1 →
      ∀ {U : siteStage k g (h.isSiteWord H (isPlanarWord_bandWord hc)) ⟶
          siteStage k g₁ (h.isSiteWord H (isPlanarWord_bandWord hc₁))}
        {U' : siteStage k g' (h'.isSiteWord H' (isPlanarWord_bandWord hc)) ⟶
          siteStage k g₁' (h'.isSiteWord H' (isPlanarWord_bandWord hc₁))}
        {F : h.siteArrow k q q' g (h.isSiteWord H (isPlanarWord_bandWord hc)) ⟶
          h.siteArrow k q q' g₁ (h.isSiteWord H (isPlanarWord_bandWord hc₁))}
        {F' : h'.siteArrow k p p' g' (h'.isSiteWord H' (isPlanarWord_bandWord hc)) ⟶
          h'.siteArrow k p p' g₁' (h'.isSiteWord H' (isPlanarWord_bandWord hc₁))},
      U ≠ 0 → U' ≠ 0 → IsLift (2 * (M.point i).1 + 1) U F →
      IsLift (2 * (M.point i).1 + 1) U' F' →
      EqUpToUnit k (Φ e (isPlanarWord_bandWord hc) ≫ F')
        (F ≫ Φ e₁ (isPlanarWord_bandWord hc₁))) :
    ∀ {l c : ℕ} (hc : c + 2 * l ≤ n₁ + n₂) {g g₁ g' g₁' : ℤ} (e : g + d = g')
      (e₁ : g₁ + d = g₁'), g - g₁ = -(l : ℤ) →
      ∀ {V : siteStage k g (h.isSiteWord H (isPlanarWord_bandWord hc)) ⟶
          siteStage k g₁ (h.isSiteWord H (IsOffSite.planar_nil (n₁ + n₂)))}
        {V' : siteStage k g' (h'.isSiteWord H' (isPlanarWord_bandWord hc)) ⟶
          siteStage k g₁' (h'.isSiteWord H' (IsOffSite.planar_nil (n₁ + n₂)))}
        {F : h.siteArrow k q q' g (h.isSiteWord H (isPlanarWord_bandWord hc)) ⟶
          h.siteArrow k q q' g₁ (h.isSiteWord H (IsOffSite.planar_nil (n₁ + n₂)))}
        {F' : h'.siteArrow k p p' g' (h'.isSiteWord H' (isPlanarWord_bandWord hc)) ⟶
          h'.siteArrow k p p' g₁' (h'.isSiteWord H' (IsOffSite.planar_nil (n₁ + n₂)))},
      V ≠ 0 → V' ≠ 0 → IsLift (2 * (M.point i).1 + 1) V F →
      IsLift (2 * (M.point i).1 + 1) V' F' →
      EqUpToUnit k (Φ e (isPlanarWord_bandWord hc) ≫ F')
        (F ≫ Φ e₁ (IsOffSite.planar_nil (n₁ + n₂))) := by
  intro l
  induction l with
  | zero =>
    intro c hc g g₁ g' g₁' e e₁ hg V V' F F' hV hV' hF hF'
    obtain rfl : g₁ = g := by omega
    obtain rfl : g₁' = g' := by omega
    have unit : ∀ {n : ℕ} {hp : IsPlanarWord n n ([] : List PlanarPiece)}
        {V : towerArrow k n [((0 : ℤ), g₁, ([] : List PlanarPiece))] hp.after ⟶
          towerArrow k n [((0 : ℤ), g₁, ([] : List PlanarPiece))] hp.after}, V ≠ 0 →
        EqUpToUnit k V (𝟙 _) := fun {n hp V} hV => by
      have W : IsPlainWindow k n n [((0 : ℤ), g₁, ([] : List PlanarPiece))] _ _ _ :=
        ⟨⟨trivial, rfl, rfl⟩, HasSmoothing.nil n, rfl, rfl⟩
      exact W.eqUpToUnit_id hV
    have unit' : ∀ {n : ℕ} {hp : IsPlanarWord n n ([] : List PlanarPiece)}
        {V : towerArrow k n [((0 : ℤ), g₁', ([] : List PlanarPiece))] hp.after ⟶
          towerArrow k n [((0 : ℤ), g₁', ([] : List PlanarPiece))] hp.after}, V ≠ 0 →
        EqUpToUnit k V (𝟙 _) := fun {n hp V} hV => by
      have W : IsPlainWindow k n n [((0 : ℤ), g₁', ([] : List PlanarPiece))] _ _ _ :=
        ⟨⟨trivial, rfl, rfl⟩, HasSmoothing.nil n, rfl, rfl⟩
      exact W.eqUpToUnit_id hV
    obtain ⟨pre, post, hpre, hpost, eS, -, hl, -⟩ := id hF
    obtain ⟨pre', post', hpre', hpost', eS', -, hl', -⟩ := id hF'
    have u := hF.eqUpToUnit (hl ▸ IsLift.id_lift eS hpre hpost)
      (unit (hp := ⟨trivial, rfl, rfl⟩) hV)
    have u' := hF'.eqUpToUnit (hl' ▸ IsLift.id_lift eS' hpre' hpost')
      (unit' (hp := ⟨trivial, rfl, rfl⟩) hV')
    refine (u'.comp_left _).trans ?_
    refine EqUpToUnit.trans ?_ (u.symm.comp_right _)
    exact .of_eq ((Category.comp_id _).trans (Category.id_comp _).symm)
  | succ l ih =>
    intro c hc g g₂ g' g₂' e e₂ hg V V' F F' hV hV' hF hF'
    have hc₁ : c + 1 + 2 * l ≤ n₁ + n₂ := by omega
    have hle := h.bundles_le H
    have hle' := h'.bundles_le H'
    obtain ⟨U, U₂, hU, hU₂, eV⟩ := exists_bandClasses (q₁ := g + 1) (by omega) (by omega)
      (by push_cast at hg ⊢; omega)
      (p₀ := h.isSiteWord H (isPlanarWord_bandWord hc))
      (p₁ := h.isSiteWord H (isPlanarWord_bandWord hc₁))
      (p₂ := h.isSiteWord H (IsOffSite.planar_nil (n₁ + n₂))) hV
    obtain ⟨U', U₂', hU', hU₂', eV'⟩ := exists_bandClasses (q₁ := g' + 1) (by omega) (by omega)
      (by push_cast at hg ⊢; omega)
      (p₀ := h'.isSiteWord H' (isPlanarWord_bandWord hc))
      (p₁ := h'.isSiteWord H' (isPlanarWord_bandWord hc₁))
      (p₂ := h'.isSiteWord H' (IsOffSite.planar_nil (n₁ + n₂))) hV'
    obtain ⟨A, hA⟩ := h.exists_siteLift (q := q) (q' := q') U
    obtain ⟨A₂, hA₂⟩ := h.exists_siteLift (q := q) (q' := q') (g := g + 1) (g₁ := g₂)
      (hβ := h.isSiteWord H (isPlanarWord_bandWord hc₁))
      (hβ₁ := h.isSiteWord H (IsOffSite.planar_nil (n₁ + n₂))) U₂
    obtain ⟨A', hA'⟩ := h'.exists_siteLift (q := p) (q' := p') U'
    obtain ⟨A₂', hA₂'⟩ := h'.exists_siteLift (q := p) (q' := p') (g := g' + 1) (g₁ := g₂')
      (hβ := h'.isSiteWord H' (isPlanarWord_bandWord hc₁))
      (hβ₁ := h'.isSiteWord H' (IsOffSite.planar_nil (n₁ + n₂))) U₂'
    have u := hF.eqUpToUnit (hA.comp hA₂) eV
    have u' := hF'.eqUpToUnit (hA'.comp hA₂') eV'
    have e₁ : g + 1 + d = g' + 1 := by omega
    have s₁ := (hsad e e₁ hc hc₁ (by omega) hU hU' hA hA').comp_right A₂'
    have s₂ := (ih hc₁ e₁ e₂ (by push_cast at hg ⊢; omega) hU₂ hU₂' hA₂ hA₂').comp_left A
    simp only [Category.assoc] at s₁ s₂
    refine (u'.comp_left _).trans ((s₁.trans s₂).trans ?_)
    simpa [Category.assoc] using (u.comp_right (Φ e₂ (IsOffSite.planar_nil (n₁ + n₂)))).symm

/-- **Natural families act on the towers of the site at all shifts of the same sums**, through
sharings, commuting up to units with the lifts of nonzero classes from bands to straight
strands. -/
theorem exists_shiftedFamily {s s' r₀ r₀' Q Q' : ℕ → ℤ} {d₁ d₂ x x' : ℤ}
    {φ : H.Family k H' false false Q Q' x x'} (hφ : IsOffSite.IsNatural φ)
    (hQ : Q = h.siteShifts s s') (hQ' : Q' = h'.siteShifts r₀ r₀') (hx : x = s' (M.point i).1)
    (hx' : x' = r₀' (M.point i).1)
    (hlo : ∀ l < (M.point i).1, q l = s l) (hhi : ∀ l, (M.point i).1 < l → q' l = s' l)
    (hj : q (M.point i).1 + q' (M.point i).1 = s (M.point i).1 + s' (M.point i).1 + d₁)
    (hlo' : ∀ l < (M.point i).1, r₀ l = p l) (hhi' : ∀ l, (M.point i).1 < l → r₀' l = p' l)
    (hj' : r₀ (M.point i).1 + r₀' (M.point i).1 = p (M.point i).1 + p' (M.point i).1 + d₂)
    (hd : d₁ + d₂ = d) :
    ∃ Φ : ∀ {g g' : ℤ}, g + d = g' → ∀ {β : List PlanarPiece}
        (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β),
        h.siteArrow k q q' g (h.isSiteWord H hβ) ⟶ h'.siteArrow k p p' g' (h'.isSiteWord H' hβ),
      (∀ {l c : ℕ} (hc : c + 2 * l ≤ n₁ + n₂) {g g₁ g' g₁' : ℤ} (e : g + d = g')
        (e₁ : g₁ + d = g₁'), g - g₁ = -(l : ℤ) →
        ∀ {V : siteStage k g (h.isSiteWord H (isPlanarWord_bandWord hc)) ⟶
            siteStage k g₁ (h.isSiteWord H (IsOffSite.planar_nil (n₁ + n₂)))}
          {V' : siteStage k g' (h'.isSiteWord H' (isPlanarWord_bandWord hc)) ⟶
            siteStage k g₁' (h'.isSiteWord H' (IsOffSite.planar_nil (n₁ + n₂)))}
          {F : h.siteArrow k q q' g (h.isSiteWord H (isPlanarWord_bandWord hc)) ⟶
            h.siteArrow k q q' g₁ (h.isSiteWord H (IsOffSite.planar_nil (n₁ + n₂)))}
          {F' : h'.siteArrow k p p' g' (h'.isSiteWord H' (isPlanarWord_bandWord hc)) ⟶
            h'.siteArrow k p p' g₁' (h'.isSiteWord H' (IsOffSite.planar_nil (n₁ + n₂)))},
        V ≠ 0 → V' ≠ 0 → IsLift (2 * (M.point i).1 + 1) V F →
        IsLift (2 * (M.point i).1 + 1) V' F' →
        EqUpToUnit k (Φ e (isPlanarWord_bandWord hc) ≫ F')
          (F ≫ Φ e₁ (IsOffSite.planar_nil (n₁ + n₂)))) ∧
      ∀ {g g₀ g' : ℤ} (_ : g + d₁ = g₀) (_ : g₀ + d₂ = g') (e : g + d = g')
        {β : List PlanarPiece} (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β),
        ∃ (A : h.siteArrow k q q' g (h.isSiteWord H hβ) ⟶
            h.siteArrow k s s' g₀ (h.isSiteWord H hβ))
          (C : h'.siteArrow k r₀ r₀' g₀ (h'.isSiteWord H' hβ) ⟶
            h'.siteArrow k p p' g' (h'.isSiteWord H' hβ))
          (e₃ : h.siteArrow k s s' g₀ (h.isSiteWord H hβ) = H.offArrow k false Q g₀ x hβ)
          (e₄ : H'.offArrow k false Q' g₀ x' hβ = h'.siteArrow k r₀ r₀' g₀ (h'.isSiteWord H' hβ)),
          IsWindowIso (2 * (M.point i).1) 3 3 A ∧ IsWindowIso (2 * (M.point i).1) 3 3 C ∧
          Φ e hβ = A ≫ eqToHom e₃ ≫ φ g₀ β hβ ≫ eqToHom e₄ ≫ C := by
  subst hQ hQ' hx hx'
  obtain ⟨A, hAw, hAn⟩ := h.exists_siteShift (k := k) hlo hhi hj
  obtain ⟨C, hCw, hCn⟩ := h'.exists_siteShift (k := k) hlo' hhi' hj'
  obtain ⟨B, hBe, hBn⟩ := h.exists_siteFamily h' H H' hφ
  let Φ : ∀ {g g' : ℤ}, g + d = g' → ∀ {β : List PlanarPiece}
      (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β),
      h.siteArrow k q q' g (h.isSiteWord H hβ) ⟶ h'.siteArrow k p p' g' (h'.isSiteWord H' hβ) :=
    fun {g g'} e {β} hβ => A (rfl : g + d₁ = g + d₁) _ ≫ B (g + d₁) β hβ ≫
      C (show g + d₁ + d₂ = g' by omega) _
  refine ⟨@Φ, h.eqUpToUnit_bandLift h' H H' @Φ ?_, fun {g g₀ g'} e₁ e₂ e {β} hβ => ?_⟩
  swap
  · subst e₁
    exact ⟨_, _, towerArrow_congr (M.siteTower_eq_offSiteTower h.pos h.lt s s' _ β) _ _,
      towerArrow_congr (M.siteTower_eq_offSiteTower h'.pos h'.lt r₀ r₀' _ β).symm _ _,
      hAw rfl (h.isSiteWord H hβ), hCw e₂ (h'.isSiteWord H' hβ), by
      simp only [Φ, hBe, Category.assoc]⟩
  intro g g₁ g' g₁' e e₁ c l hc hc₁ hg U U' F F' hU hU' hF hF'
  have hg₀ : g + d₁ - (g₁ + d₁) = -1 := by omega
  have k₁ : g + d₁ + d₂ = g' := by omega
  have k₂ : g₁ + d₁ + d₂ = g₁' := by omega
  obtain ⟨D, D₁, hD, hD₁, ha, U₁, hU₁⟩ := h.exists_saddleClass H (k := k) hc hg₀
    (p₀ := h.isSiteWord H (isPlanarWord_bandWord hc))
    (p₁ := h.isSiteWord H (isPlanarWord_bandWord hc₁))
  obtain ⟨D', D₁', hD', hD₁', ha', U'', hU''⟩ := h'.exists_saddleClass H' (k := k) hc hg₀
    (p₀ := h'.isSiteWord H' (isPlanarWord_bandWord hc))
    (p₁ := h'.isSiteWord H' (isPlanarWord_bandWord hc₁))
  obtain ⟨F₁, hF₁⟩ := h.exists_siteLift (q := s) (q' := s') U₁
  obtain ⟨F₂, hF₂⟩ := h'.exists_siteLift (q := r₀) (q' := r₀') U''
  have s₁ := ((hAn rfl rfl hD hD₁ ha le_rfl hg hU hU₁ hF hF₁).comp_right
    (B (g₁ + d₁) _ (isPlanarWord_bandWord hc₁) ≫
      C k₂ (h'.isSiteWord H' (isPlanarWord_bandWord hc₁))))
  have s₂ := ((hBn ((isApartPair_bandWord (k := k) hc).swap) hg₀ hU₁ hU'' hF₁ hF₂).comp_left
    (A rfl (h.isSiteWord H (isPlanarWord_bandWord hc)))).comp_right
    (C k₂ (h'.isSiteWord H' (isPlanarWord_bandWord hc₁)))
  have s₃ := (hCn k₁ k₂ hD' hD₁' ha' le_rfl hg₀ hU'' hU' hF₂ hF').comp_left
    (A rfl (h.isSiteWord H (isPlanarWord_bandWord hc)) ≫
      B (g + d₁) _ (isPlanarWord_bandWord hc))
  simp only [Category.assoc] at s₁ s₂ s₃
  simpa only [Φ, Category.assoc] using s₃.trans (s₂.trans s₁)

end TangleMarking.IsBandSite

end FoamCat

end
