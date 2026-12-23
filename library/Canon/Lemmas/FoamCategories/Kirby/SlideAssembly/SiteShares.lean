/-
Shifts at a site shared between the three stages of its level, exactly on dots.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteShifts
import Canon.Lemmas.FoamCategories.Kirby.Windows.OuterDots

/-!
# Sharing the shifts at a site

The towers of a word on the two bundles of a site have three stages at its level: straight ones
around the word.  These are their stacked words with the sum of their shifts, so towers with one
sum there are isomorphic without a choice.  A dot at one of the stages that is a dot of the stack
passes these isomorphisms exactly, and so does every dot at another stage.

## Main definitions

* `FoamCat.TangleMarking.IsBandSite.IsSiteShare`: the isomorphism.
* `FoamCat.TangleMarking.IsBandSite.IsSiteDot`: the dot at an end of the stack.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_isSiteShare`: it exists and is an isomorphism.
* `FoamCat.TangleMarking.IsBandSite.isSiteDot_below`,
  `FoamCat.TangleMarking.IsBandSite.isSiteDot_middle`,
  `FoamCat.TangleMarking.IsBandSite.isSiteDot_above`: the dots of the stack.
* `FoamCat.TangleMarking.IsBandSite.isSiteDot_iff_of_strand`: strands across the word.
* `FoamCat.TangleMarking.IsBandSite.IsSiteDot.comm`,
  `FoamCat.TangleMarking.IsBandSite.IsSiteShare.comm_dot`: they pass exactly.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- **Straight stages have one dot at the two ends of a strand.** -/
theorem stageDot_straight {k : Type} [CommRing k] {n : ℕ} (h q : ℤ)
    (hw : wordAfter n ([] : List PlanarPiece) = n) (p : Fin n) :
    stageDot (k := k) h q [] hw (boundaryEquiv n n (Sum.inl p)) =
      stageDot h q [] hw (boundaryEquiv n n (Sum.inr p)) :=
  stageDot_eq_of_slides h q
    (dotSlides_strandAfter (show Fits n ([] : List PlanarPiece) from trivial) p.2 rfl).2

namespace TangleMarking.IsBandSite

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {m : Fin r → ℕ} {i : Fin r} {a P₀ : ℕ} (h : M.IsBandSite m i a P₀)
  {q q' p p' s s' t t' : ℕ → ℤ} {g g' g₁ g₁' : ℤ} {β : List PlanarPiece}
  {hβ : M.IsSiteWord m i P₀ β}

/-- **The shifts at the level of the site shared anew.** -/
def IsSiteShare (Φ : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ) : Prop :=
  ∃ e : p' (M.point i).1 + g' + p (M.point i).1 = q' (M.point i).1 + g + q (M.point i).1,
    IsLift (2 * (M.point i).1)
      (windowShareIso (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight _) hβ.after
          (wordAfter_straight _) e).hom Φ

/-- **The dot at an end of the stack of the level of the site.** -/
def IsSiteDot (y : Fin (M.siteStrands m i + M.siteStrands m i))
    (D : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ) : Prop :=
  ∃ e : p' (M.point i).1 + g' + p (M.point i).1 = q' (M.point i).1 + g + q (M.point i).1 + 2,
    IsLift (2 * (M.point i).1)
      (windowEndDot (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight _) hβ.after
          (wordAfter_straight _) y e) D

variable {h}

/-- A sharing is a change of the window at the level. -/
theorem IsSiteShare.isWindowIso {Φ : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ}
    (hΦ : h.IsSiteShare Φ) : IsWindowIso (2 * (M.point i).1) 3 3 Φ := by
  obtain ⟨e, hl⟩ := hΦ
  exact ⟨_, _, _, _, _, _, _, rfl, rfl, Iso.isIso_hom _, hl⟩

/-- Sharings are isomorphisms. -/
theorem IsSiteShare.isIso {Φ : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ}
    (hΦ : h.IsSiteShare Φ) : IsIso Φ := by
  obtain ⟨e, hl⟩ := hΦ
  exact hl.isIso

/-- **Sharings compose.** -/
theorem IsSiteShare.comp {Φ : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ}
    {Ψ : h.siteArrow k p p' g' hβ ⟶ h.siteArrow k s s' g₁ hβ} (hΦ : h.IsSiteShare Φ)
    (hΨ : h.IsSiteShare Ψ) : h.IsSiteShare (Φ ≫ Ψ) := by
  obtain ⟨e, hl⟩ := hΦ
  obtain ⟨e', hl'⟩ := hΨ
  refine ⟨e'.trans e, ?_⟩
  have := hl.comp hl'
  erw [windowShareIso_trans] at this
  exact this

/-- **A dot of the stack passes sharing exactly.** -/
theorem IsSiteDot.comm {y : Fin (M.siteStrands m i + M.siteStrands m i)}
    {D : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ}
    {D' : h.siteArrow k s s' g₁ hβ ⟶ h.siteArrow k t t' g₁' hβ}
    {Φ : h.siteArrow k q q' g hβ ⟶ h.siteArrow k s s' g₁ hβ}
    {Ψ : h.siteArrow k p p' g' hβ ⟶ h.siteArrow k t t' g₁' hβ} (hD : h.IsSiteDot y D)
    (hD' : h.IsSiteDot y D') (hΦ : h.IsSiteShare Φ) (hΨ : h.IsSiteShare Ψ) :
    D ≫ Ψ = Φ ≫ D' := by
  obtain ⟨e, l⟩ := hD
  obtain ⟨e', l'⟩ := hD'
  obtain ⟨e₁, lΦ⟩ := hΦ
  obtain ⟨e₂, lΨ⟩ := hΨ
  have := l.comp lΨ
  rw [windowEndDot_share 0 0 0 (wordAfter_straight _) hβ.after (wordAfter_straight _) y e e'
    e₁ e₂] at this
  exact this.eq (lΦ.comp l')

variable (h)

/-- **Sharings exist** between shifts that agree off the level and have one sum there. -/
theorem exists_isSiteShare (hlo : ∀ l < (M.point i).1, q l = p l)
    (hhi : ∀ l, (M.point i).1 < l → q' l = p' l)
    (e : p' (M.point i).1 + g' + p (M.point i).1 = q' (M.point i).1 + g + q (M.point i).1) :
    ∃ Φ : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ, h.IsSiteShare Φ := by
  obtain ⟨pre, post, hl, hpre, hpost, eS, eS'⟩ := h.exists_shiftWindow hlo hhi
  obtain ⟨Φ, hΦ⟩ := exists_isLift
    (windowShareIso (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight _) hβ.after
          (wordAfter_straight _) e).hom
    (hS := h.towerAfter_siteTower q q' g hβ) (hS' := h.towerAfter_siteTower p p' g' hβ)
    (eS g β) (eS' g' β) hpre hpost
  exact ⟨Φ, e, hl ▸ hΦ⟩

/-- The stages around the level and the three stages there, before and after a change of one of
them. -/
theorem exists_changedWindow {pos : ℕ} {P : ℕ ⊕ ℕ}
    {D : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ} (hD : IsPointDot pos P D)
    (hpos : pos = 2 * (M.point i).1 ∨ pos = 2 * (M.point i).1 + 1 ∨
      pos = 2 * (M.point i).1 + 2) :
    ∃ pre post : List TowerStage, pre.length = 2 * (M.point i).1 ∧
      towerAfter u.length pre = M.siteStrands m i ∧
      towerAfter (M.siteStrands m i) post = v.length ∧
      M.siteTower m i P₀ q q' g β = pre ++
        ([(0, q (M.point i).1, []), (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))),
          (0, q' (M.point i).1, [])] ++ post) ∧
      M.siteTower m i P₀ p p' g' β = pre ++
        ([(0, p (M.point i).1, []), (0, g', β.map (PlanarPiece.move (M.siteOffset m i P₀))),
          (0, p' (M.point i).1, [])] ++ post) ∧
      p (M.point i).1 = q (M.point i).1 + (if pos = 2 * (M.point i).1 then 2 else 0) ∧
      g' = g + (if pos = 2 * (M.point i).1 + 1 then 2 else 0) ∧
      p' (M.point i).1 = q' (M.point i).1 + (if pos = 2 * (M.point i).1 + 2 then 2 else 0) := by
  obtain ⟨pre, post, hl, hpre, hpost, eS, -⟩ := h.exists_shiftWindow (q := q) (q' := q') (p := q)
    (p' := q') (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨pre', post', hl', -, -, eS', -⟩ := h.exists_shiftWindow (q := p) (q' := p') (p := p)
    (p' := p') (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨m₀, c₀, h₀, q₀, w₀, hw₀, x, hx, lf⟩ := hD
  obtain ⟨A, R, -, -, eA, eA', hlA, -⟩ := id lf
  have eA₁ := (eS g β).symm.trans eA
  have eA₂ := (eS' g' β).symm.trans eA'
  rcases hpos with hp | hp | hp
  · obtain ⟨rfl, f₁⟩ := List.append_inj eA₁ (by omega)
    obtain ⟨rfl, f₂⟩ := List.append_inj eA₂ (by omega)
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at f₁ f₂
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := f₁
    simp only [List.cons.injEq, Prod.mk.injEq] at f₂
    obtain ⟨⟨-, e₁, -⟩, ⟨-, e₂, -⟩, ⟨-, e₃, -⟩, rfl⟩ := f₂
    refine ⟨pre', post', hl, hpre, hpost, eS g β, eS' g' β, ?_, ?_, ?_⟩ <;>
      simp [hp, e₁, e₂, e₃]
  · obtain ⟨f₀, f₁⟩ := List.append_inj
      (show (pre ++ [((0 : ℤ), q (M.point i).1, ([] : List PlanarPiece))]) ++
        ((0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))) :: (0, q' (M.point i).1, []) ::
          post) = _ by
        simpa using eA₁) (by simp; omega)
    obtain ⟨g₀, f₂⟩ := List.append_inj
      (show (pre' ++ [((0 : ℤ), p (M.point i).1, ([] : List PlanarPiece))]) ++
        ((0, g', β.map (PlanarPiece.move (M.siteOffset m i P₀))) :: (0, p' (M.point i).1, []) ::
          post') = _ by
        simpa using eA₂) (by simp; omega)
    obtain ⟨rfl, e₁⟩ := List.append_inj' (g₀.trans f₀.symm) rfl
    simp only [List.cons.injEq, Prod.mk.injEq] at f₁ f₂ e₁
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := f₁
    simp only [List.cons.injEq, Prod.mk.injEq] at f₂
    obtain ⟨⟨-, e₂, -⟩, ⟨-, e₃, -⟩, rfl⟩ := f₂
    refine ⟨pre', post', hl, hpre, hpost, eS g β, eS' g' β, ?_, ?_, ?_⟩ <;>
      simp [hp, e₁.1.2.1, e₂, e₃]
  · obtain ⟨f₀, f₁⟩ := List.append_inj
      (show (pre ++ [((0 : ℤ), q (M.point i).1, ([] : List PlanarPiece)),
          (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀)))]) ++
        ((0, q' (M.point i).1, []) :: post) = _ by simpa using eA₁) (by simp; omega)
    obtain ⟨g₀, f₂⟩ := List.append_inj
      (show (pre' ++ [((0 : ℤ), p (M.point i).1, ([] : List PlanarPiece)),
          (0, g', β.map (PlanarPiece.move (M.siteOffset m i P₀)))]) ++
        ((0, p' (M.point i).1, []) :: post') = _ by simpa using eA₂) (by simp; omega)
    obtain ⟨rfl, e₁⟩ := List.append_inj' (g₀.trans f₀.symm) rfl
    simp only [List.cons.injEq, Prod.mk.injEq] at f₁ f₂ e₁
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := f₁
    obtain ⟨⟨-, e₂, -⟩, rfl⟩ := f₂
    refine ⟨pre', post', hl, hpre, hpost, eS g β, eS' g' β, ?_, ?_, ?_⟩ <;>
      simp [hp, e₁.1.2.1, e₁.2.1.2.1, e₂]

/-- A map of the windows that is the lift of a dot of one of their stages is that dot. -/
theorem isSiteDot_of_window {pos : ℕ} {P : ℕ ⊕ ℕ}
    {D : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ} (hD : IsPointDot pos P D)
    (hpos : pos = 2 * (M.point i).1 ∨ pos = 2 * (M.point i).1 + 1 ∨
      pos = 2 * (M.point i).1 + 2)
    {y : Fin (M.siteStrands m i + M.siteStrands m i)}
    (key : ∀ (e : p' (M.point i).1 + g' + p (M.point i).1 =
        q' (M.point i).1 + g + q (M.point i).1 + 2)
      (_ : p (M.point i).1 = q (M.point i).1 + (if pos = 2 * (M.point i).1 then 2 else 0))
      (_ : g' = g + (if pos = 2 * (M.point i).1 + 1 then 2 else 0))
      (_ : p' (M.point i).1 = q' (M.point i).1 +
        (if pos = 2 * (M.point i).1 + 2 then 2 else 0))
      {F : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ},
      IsLift (2 * (M.point i).1)
        (windowEndDot (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight _) hβ.after
          (wordAfter_straight _) y e) F →
      IsPointDot pos P F) :
    h.IsSiteDot y D := by
  obtain ⟨pre, post, hl, hpre, hpost, eS, eS', e₁, e₂, e₃⟩ := h.exists_changedWindow hD hpos
  have e : p' (M.point i).1 + g' + p (M.point i).1 =
      q' (M.point i).1 + g + q (M.point i).1 + 2 := by
    rcases hpos with hp | hp | hp <;> simp [hp] at e₁ e₂ e₃ <;> omega
  obtain ⟨F, hF⟩ := exists_isLift
    (windowEndDot (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight _) hβ.after
          (wordAfter_straight _) y e)
    (hS := h.towerAfter_siteTower q q' g hβ) (hS' := h.towerAfter_siteTower p p' g' hβ)
    eS eS' hpre hpost
  rw [hl] at hF
  exact ⟨e, hD.eq (key e e₁ e₂ e₃ hF) ▸ hF⟩

/-- **A dot below the lower straight stage is a dot of the stack.** -/
theorem isSiteDot_below {x : ℕ} (hx : x < M.siteStrands m i)
    {D : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ}
    (hD : IsPointDot (2 * (M.point i).1) (Sum.inl x) D) :
    h.IsSiteDot (boundaryEquiv _ _ (Sum.inl ⟨x, hx⟩)) D := by
  refine h.isSiteDot_of_window hD (Or.inl rfl) fun e e₁ e₂ e₃ F hF => ?_
  simp only [if_true, show ¬ (2 * (M.point i).1 = 2 * (M.point i).1 + 1) by omega,
    show ¬ (2 * (M.point i).1 = 2 * (M.point i).1 + 2) by omega, if_false, add_zero] at e₁ e₂ e₃
  subst e₂
  refine ⟨M.siteStrands m i, M.siteStrands m i, 0, q (M.point i).1, [], wordAfter_straight _, _,
    isPointAt_below hx, ?_⟩
  refine hF.of_extendAbove (g := stageDot (k := k) (0 : ℤ) (q (M.point i).1) []
    (wordAfter_straight (M.siteStrands m i))
    (boundaryEquiv _ _ (Sum.inl ⟨x, hx⟩)))
    (towerAfter_upperPair 0 0 hβ.after (wordAfter_straight _) g' (q' _)) rfl
    (by simp [e₁, e₃]) ?_
  exact (windowEndDot_congr (ry' := g') _ _ _ _ _ _ e₁ rfl e₃ e (by omega)).trans
    (by rw [windowEndDot_below])

/-- **A dot of the middle stage is the dot of the stack at the same point.** -/
theorem isSiteDot_middle {P : ℕ ⊕ ℕ} {y : Fin (M.siteStrands m i + M.siteStrands m i)}
    (hy : IsPointAt P y) {D : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ}
    (hD : IsPointDot (2 * (M.point i).1 + 1) P D) : h.IsSiteDot y D := by
  refine h.isSiteDot_of_window hD (Or.inr (Or.inl rfl)) fun e e₁ e₂ e₃ F hF => ?_
  simp only [if_true, show ¬ (2 * (M.point i).1 + 1 = 2 * (M.point i).1) by omega,
    show ¬ (2 * (M.point i).1 + 1 = 2 * (M.point i).1 + 2) by omega, if_false, add_zero]
    at e₁ e₂ e₃
  subst e₂
  have leave : LeavesAt (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight _) hβ.after
          (wordAfter_straight _) y y := by
    obtain ⟨z, rfl⟩ := (boundaryEquiv _ _).surjective y
    rcases z with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact leavesAt_strandAfter_below _ _ _ _ _ _ (show Fits _ [] from trivial) hz hz rfl
    · exact leavesAt_strandAfter_above _ _ _ _ _ _ (show Fits _ [] from trivial) hz hz rfl
  rw [windowEndDot_congr (ry' := g + 2) _ _ _ _ _ _ e₁ rfl e₃ e (by omega),
    ← leave.windowEndDot_eq] at hF
  have h₁ := hF.of_extendBelow (P := [((0 : ℤ), q (M.point i).1, ([] : List PlanarPiece))])
    (hB := towerAfter_upperPair 0 0 hβ.after (wordAfter_straight _) g (q' _))
    (hB' := towerAfter_upperPair 0 0 hβ.after (wordAfter_straight _) (g + 2) (q' _))
    (g := extendAbove (B := [((0 : ℤ), g, _)]) (B' := [((0 : ℤ), g + 2, _)])
      [((0 : ℤ), q' (M.point i).1, ([] : List PlanarPiece))] hβ.after hβ.after
        (wordAfter_straight _) _ _
      (stageDot 0 g _ hβ.after y)) rfl rfl (by simp [e₁, e₃]) (by simp [innerDot]; rfl)
  have h₂ := h₁.of_extendAbove (U := [((0 : ℤ), q' (M.point i).1, ([] : List PlanarPiece))])
    (g := stageDot (k := k) (0 : ℤ) g _ hβ.after y) rfl rfl rfl (by simp; rfl)
  exact ⟨_, _, _, _, _, hβ.after, y, hy, h₂⟩

/-- **A dot at either end of a strand of the upper straight stage is a dot above the stack.** -/
theorem isSiteDot_above {x : ℕ} (hx : x < M.siteStrands m i) {P : ℕ ⊕ ℕ}
    (hP : P = Sum.inl x ∨ P = Sum.inr x)
    {D : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ}
    (hD : IsPointDot (2 * (M.point i).1 + 2) P D) :
    h.IsSiteDot (boundaryEquiv _ _ (Sum.inr ⟨x, hx⟩)) D := by
  refine h.isSiteDot_of_window hD (Or.inr (Or.inr rfl)) fun e e₁ e₂ e₃ F hF => ?_
  simp only [if_true, show ¬ (2 * (M.point i).1 + 2 = 2 * (M.point i).1) by omega,
    show ¬ (2 * (M.point i).1 + 2 = 2 * (M.point i).1 + 1) by omega, if_false, add_zero]
    at e₁ e₂ e₃
  subst e₂
  have hxy : towerAfter (M.siteStrands m i) [((0 : ℤ), q (M.point i).1, ([] : List PlanarPiece)),
      (0, g', β.map (PlanarPiece.move (M.siteOffset m i P₀)))] = M.siteStrands m i := hβ.after
  have h₁ := hF.of_extendBelow (g := stageDot (k := k) (0 : ℤ) (q' (M.point i).1) []
    (wordAfter_straight (M.siteStrands m i))
    (boundaryEquiv (M.siteStrands m i) _ (Sum.inr ⟨x, hx⟩))) hxy rfl (by simp [e₁, e₃]) (by
      exact (windowEndDot_congr (ry' := g') _ _ _ _ _ _ e₁ rfl e₃ e (by omega)).trans
        (by rw [windowEndDot_above (hxy := hxy)]))
  rcases hP with rfl | rfl
  · rw [← stageDot_straight] at h₁
    exact ⟨M.siteStrands m i, M.siteStrands m i, 0, q' (M.point i).1, [],
      wordAfter_straight _, _,
      isPointAt_below hx, h₁⟩
  · exact ⟨M.siteStrands m i, M.siteStrands m i, 0, q' (M.point i).1, [],
      wordAfter_straight _, _,
      isPointAt_above hx, h₁⟩

/-- **A strand across the word has one dot of the stack** at its two ends. -/
theorem isSiteDot_iff_of_strand {x x' : ℕ} (hx : x < M.siteStrands m i)
    (hx' : x' < M.siteStrands m i)
    (hs : strandAfter (β.map (PlanarPiece.move (M.siteOffset m i P₀))) x = some x')
    {D : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ} :
    h.IsSiteDot (boundaryEquiv _ _ (Sum.inl ⟨x, hx⟩)) D ↔
      h.IsSiteDot (boundaryEquiv _ _ (Sum.inr ⟨x', hx'⟩)) D := by
  have hd : ∀ z, stageDot (k := k) (0 : ℤ) z (β.map (PlanarPiece.move (M.siteOffset m i P₀)))
      hβ.after (boundaryEquiv _ _ (Sum.inl ⟨x, hx⟩)) =
        stageDot 0 z _ hβ.after (boundaryEquiv _ _ (Sum.inr ⟨x', hx'⟩)) := fun z => by
    refine stageDot_eq_of_slides 0 z ?_
    have key : ∀ {n c : ℕ} {w : List PlanarPiece} (hw : wordAfter n w = c) (_ : Fits n w)
        (hx : x < n) (hx' : x' < c), strandAfter w x = some x' →
        DotSlides (castTop hw (wordComplex k n w)) (boundaryEquiv n c (Sum.inl ⟨x, hx⟩))
          (boundaryEquiv n c (Sum.inr ⟨x', hx'⟩)) 1 := by
      rintro n c w rfl hf hx hx' hs
      exact (dotSlides_strandAfter hf hx hs).2
    exact key hβ.after hβ.fits hx hx' hs
  have straight : Fits (M.siteStrands m i) ([] : List PlanarPiece) := trivial
  constructor <;> rintro ⟨e, l⟩ <;> refine ⟨e, ?_⟩
  · rwa [← windowEndDot_eq_of_leavesAt (k := k) 0 0 0 (wordAfter_straight _) hβ.after
      (wordAfter_straight _) (leavesAt_strandAfter_below _ _ _ _ _ _ straight hx hx rfl)
      (leavesAt_strandAfter_above _ _ _ _ _ _ straight hx' hx' rfl) hd e]
  · rwa [windowEndDot_eq_of_leavesAt (k := k) 0 0 0 (wordAfter_straight _) hβ.after
      (wordAfter_straight _) (leavesAt_strandAfter_below _ _ _ _ _ _ straight hx hx rfl)
      (leavesAt_strandAfter_above _ _ _ _ _ _ straight hx' hx' rfl) hd e]

variable {h}

/-- **A dot off the level passes sharing exactly.** -/
theorem IsSiteShare.comm_dot {Φ : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ}
    {Ψ : h.siteArrow k s s' g hβ ⟶ h.siteArrow k t t' g' hβ} (hΦ : h.IsSiteShare Φ)
    (hΨ : h.IsSiteShare Ψ) (es : s (M.point i).1 = q (M.point i).1)
    (es' : s' (M.point i).1 = q' (M.point i).1) (et : t (M.point i).1 = p (M.point i).1)
    (et' : t' (M.point i).1 = p' (M.point i).1) {pos : ℕ} {P : ℕ ⊕ ℕ}
    (hpos : pos < 2 * (M.point i).1 ∨ 2 * (M.point i).1 + 2 < pos)
    {D : h.siteArrow k q q' g hβ ⟶ h.siteArrow k s s' g hβ}
    {D' : h.siteArrow k p p' g' hβ ⟶ h.siteArrow k t t' g' hβ} (hD : IsPointDot pos P D)
    (hD' : IsPointDot pos P D') : D ≫ Ψ = Φ ≫ D' := by
  obtain ⟨e, lΦ⟩ := hΦ
  obtain ⟨e', lΨ⟩ := hΨ
  have lΨ' : IsLift (2 * (M.point i).1)
      (windowShareIso (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight _) hβ.after
          (wordAfter_straight _) e).hom Ψ := by
    have key : ∀ {a b c d a' b' c' d' : ℤ} (_ : a = a') (_ : b = b') (_ : c = c') (_ : d = d')
        (e : d + g' + c = b + g + a) (e' : d' + g' + c' = b' + g + a'),
        IsLift (2 * (M.point i).1)
          (windowShareIso (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight _) hβ.after
          (wordAfter_straight _) e).hom Ψ →
        IsLift (2 * (M.point i).1)
          (windowShareIso (k := k) (0 : ℤ) 0 0 (u := []) (v := []) (wordAfter_straight _) hβ.after
          (wordAfter_straight _) e').hom Ψ := by
      rintro a b c d _ _ _ _ rfl rfl rfl rfl e e' hl
      exact hl
    exact key es es' et et' e' e lΨ
  obtain ⟨m₁, c₁, h₁, q₁, w₁, hw₁, x, hx, lf⟩ := hD
  obtain ⟨m₂, c₂, h₂, q₂, w₂, hw₂, y, hy, lD⟩ := hD'
  obtain ⟨A, R, hA, -, eA, -, hlA, -⟩ := id lf
  obtain ⟨B, S, hB, -, eB, -, hlB, -⟩ := id lD
  obtain ⟨W, V, hW, -, eW, eW', hlW, -⟩ := id lΦ
  have eA' := eA.symm.trans eW
  have eB' := eB.symm.trans eW'
  have same : (h₁, q₁, w₁) = (h₂, q₂, w₂) ∧ m₁ = m₂ := by
    have e₁ := congrArg (·[pos]?) eA'
    have e₂ := congrArg (·[pos]?) eB'
    simp [← hlA] at e₁
    simp [← hlB] at e₂
    have a₁ := congrArg (List.take pos) eA'
    have a₂ := congrArg (List.take pos) eB'
    rw [List.take_left' hlA] at a₁
    rw [List.take_left' hlB] at a₂
    rw [a₁] at hA
    rw [a₂] at hB
    rcases hpos with hlt | hlt
    · have hlt' : pos < W.length := by omega
      rw [hlA, List.getElem?_append_left hlt'] at e₁
      rw [hlB, List.getElem?_append_left hlt'] at e₂
      rw [List.take_append_of_le_length hlt'.le] at hA hB
      exact ⟨Option.some.inj (e₁.trans e₂.symm), hA.symm.trans hB⟩
    · obtain ⟨d, rfl⟩ : ∃ d, pos = W.length + 3 + d := ⟨pos - (W.length + 3), by omega⟩
      rw [hlA, List.getElem?_append_right (by omega),
        show W.length + 3 + d - W.length = 3 + d by omega] at e₁
      rw [hlB, List.getElem?_append_right (by omega),
        show W.length + 3 + d - W.length = 3 + d by omega] at e₂
      rw [List.take_append, List.take_of_length_le (by omega),
        show W.length + 3 + d - W.length = 3 + d by omega] at hA hB
      simp [Nat.add_comm 3, towerAfter_append, towerAfter_stage_cons, hW, towerAfter, wordAfter,
        hβ.after] at e₁ e₂ hA hB
      exact ⟨Option.some.inj (e₁.trans e₂.symm), hA.symm.trans hB⟩
  obtain ⟨es₁, rfl⟩ := same
  simp only [Prod.mk.injEq] at es₁
  obtain ⟨rfl, rfl, rfl⟩ := es₁
  obtain rfl : c₁ = c₂ := hw₁.symm.trans hw₂
  obtain rfl := hx.unique hy
  rcases hpos with hlt | hlt
  · exact lf.comm_shift lΨ' lΦ lD rfl (by simp only [List.length_singleton]; omega)
  · exact (lΦ.comm_shift lD lf lΨ' rfl (by simp; omega)).symm

end TangleMarking.IsBandSite

end FoamCat

end
