/-
A circle through the seam of two planar stages.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.CrossingCancel
import Canon.Lemmas.FoamCategories.Kirby.Planar.SeamCircle
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleBlock

/-!
# Circles through the seam of two planar stages

If two planar stages have one circle and a set of places of their seam is closed under the slides
of both, the dot at such a place on either stage survives between any birth and any death.

## Main results

* `FoamCat.birth_lowerStageDot_death_ne_zero`, `FoamCat.birth_upperStageDot_death_ne_zero`.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

/-- A map that is not zero stays so between isomorphisms. -/
theorem inv_comp_comp_hom_ne_zero {C : Type*} [Category C] [Preadditive C] {A A' B B' : C}
    (a : A ≅ A') (b : B ≅ B') {f : A ⟶ B} (hf : f ≠ 0) : a.inv ≫ f ≫ b.hom ≠ 0 := fun h =>
  hf (by
    rw [← cancel_epi a.inv, ← cancel_mono b.hom, Category.assoc, h, Limits.comp_zero,
      Limits.zero_comp])

variable {K : Type} [Field K] {n m c : ℕ} {x p u : List PlanarPiece} (hx : IsPlanarWord n m x)
  (hp : IsPlanarWord m c p) (hu : IsPlanarWord n c u) {D : Diagram n c}
  (hD : HasSmoothing K n (x ++ p) D 1) (hu' : HasSmoothing K n u D 0) (S : Finset ℕ)
  (hS : ∀ i ∈ S,
    (∃ j ∈ S, j ≠ i ∧ ∃ e, SlidesPlaces (wordComplex K n x) (.inr i) (.inr j) e) ∧
      ∃ j ∈ S, j ≠ i ∧ ∃ e, SlidesPlaces (wordComplex K m p) (.inl i) (.inl j) e)

include hD hu' hS

/-- The two smoothings of the stages make one circle of the diagram without circles, and the set
is closed under their arcs. -/
theorem seamCircle_data (t q : ℤ) :
    IsEmpty (planarSmoothing K hu).Loop ∧
    Fintype.card (stackObj (planarObj K hp t) (planarObj K hx q)).smoothing.Loop = 1 ∧
      (stackObj (planarObj K hp t) (planarObj K hx q)).smoothing.pair =
        (planarSmoothing K hu).pair ∧
      (∀ i : Fin m, (i : ℕ) ∈ S → ∃ j : Fin m, (j : ℕ) ∈ S ∧
        (planarSmoothing K hx).pair (boundaryEquiv n m (.inr i)) = boundaryEquiv n m (.inr j)) ∧
      ∀ i : Fin m, (i : ℕ) ∈ S → ∃ j : Fin m, (j : ℕ) ∈ S ∧
        (planarSmoothing K hp).pair (boundaryEquiv m c (.inl i)) = boundaryEquiv m c (.inl j) := by
  obtain ⟨e₁, e₂⟩ :=
    ((hasSmoothing_planarSmoothing hx).append (hasSmoothing_planarSmoothing hp)).unique hD
  refine ⟨isEmpty_loop_planarSmoothing (hp := hu) hu', ?_, pair_eq_of_toDiagram_eq
    ((toDiagram_stackObj _ _).trans (e₁.trans (toDiagram_planarSmoothing (hp := hu) hu').symm)),
    fun i hi => ?_, fun i hi => ?_⟩
  · have h := loopCount_stackObj (planarObj K hp t) (planarObj K hx q)
    exact h.trans ((congrArg (· + _) (Nat.add_comm _ _)).trans e₂)
  · obtain ⟨j, hj, hne, e, hd⟩ := (hS i hi).1
    obtain ⟨_, y', -, hy', -⟩ := id hd
    rcases y' with y' | y' <;> simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq,
      Sum.inr.injEq] at hy'
    have hjm : j < m := hy' ▸ y'.isLt.trans_le (le_of_eq hx.after)
    refine ⟨⟨j, hjm⟩, hj, ?_⟩
    rw [pair_boundaryEquiv rfl, pair_of_slidesPlaces (y := .inr ⟨j, hjm⟩)
      (hasSmoothing_planarSmoothing hx) hd]
    simpa [Fin.ext_iff, eq_comm] using hne
  · obtain ⟨j, hj, hne, e, hd⟩ := (hS i hi).2
    obtain ⟨_, y', -, hy', -⟩ := id hd
    rcases y' with y' | y' <;> simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq,
      Sum.inl.injEq] at hy'
    have hjm : j < m := hy' ▸ y'.isLt
    refine ⟨⟨j, hjm⟩, hj, ?_⟩
    rw [pair_boundaryEquiv rfl, pair_of_slidesPlaces (y := .inl ⟨j, hjm⟩)
      (hasSmoothing_planarSmoothing hp) hd]
    simpa [Fin.ext_iff, eq_comm] using hne

variable {H Q hₓ qₓ hₚ qₚ : ℤ} (hH : H = hₚ + hₓ) (hQ : Q = qₚ + qₓ + 1)
  {i : Fin m} (hi : (i : ℕ) ∈ S)

include hH hQ hi

/-- **The dot at the seam on the lower stage** between a birth and a death is not zero. -/
theorem birth_lowerStageDot_death_ne_zero
    {α : towerArrow K n [(H, Q, u)] hu.after ⟶
      towerArrow K n [(hₓ, qₓ, x)] hx.after ≫ towerArrow K m [(hₚ, qₚ, p)] hp.after}
    {ε : towerArrow K n [(hₓ, qₓ + 2, x)] hx.after ≫ towerArrow K m [(hₚ, qₚ, p)] hp.after ⟶
      towerArrow K n [(H, Q, u)] hu.after} (hα : α ≠ 0) (hε : ε ≠ 0) :
    α ≫ stageDot hₓ qₓ x hx.after (boundaryEquiv n m (.inr i)) ▷
      towerArrow K m [(hₚ, qₚ, p)] hp.after ≫ ε ≠ 0 := by
  obtain ⟨hE, hB, hpair, hY, hX⟩ := seamCircle_data hx hp hu hD hu' S hS qₚ qₓ
  subst hH
  let P := planarObj K hp qₚ
  let iu := planarStageIso (k := K) hu (hₚ + hₓ) Q
  let χ := fun q : ℤ => whiskerRightIso (planarStageIso (k := K) hx hₓ q)
      (towerArrow K m [(hₚ, qₚ, p)] hp.after) ≪≫
    whiskerLeftIso (komArrow (summandKom hₓ (planarObj K hx q))) (planarStageIso (k := K) hp hₚ qₚ)
  let g := oneSummandHom (c := ComplexShape.up ℤ) hₓ
    (smoothingDot (k := K) (planarSmoothing K hx) (boundaryEquiv n m (.inr i)) qₓ)
  let g₀ : komArrow (summandKom hₓ (planarObj K hx qₓ)) ⟶
      komArrow (summandKom hₓ (planarObj K hx (qₓ + 2))) := toHtpy.map g
  have e₁ : g₀ ▷ komArrow (summandKom hₚ P) =
      toHtpy.map (stackHom (X := summandKom hₚ P) (X' := summandKom hₚ P)
        (Y := summandKom hₓ (planarObj K hx qₓ)) (Y' := summandKom hₓ (planarObj K hx (qₓ + 2)))
        (oneSummandHom hₚ (𝟙 P)) g) := by
    rw [oneSummandHom_id]
    exact (congrArg (stackClass · _) (classId_eq _)).trans (stackClass_map _ _)
  have e₂ : stageDot hₓ qₓ x hx.after (boundaryEquiv n m (.inr i)) ▷
        towerArrow K m [(hₚ, qₚ, p)] hp.after ≫ (χ (qₓ + 2)).hom =
      (χ qₓ).hom ≫ g₀ ▷ komArrow (summandKom hₚ P) := by
    simp only [χ, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
    rw [← comp_whiskerRight_assoc, stageDot_planarStageIso hx, comp_whiskerRight_assoc,
      whisker_exchange]
  intro H0
  refine birth_lowerSeamDot_death_ne_zero (O₀ := planarSmoothing K hu) (s := Q) hB hpair hQ
    {j | (j : ℕ) ∈ S} hY hX hi hₚ hₓ (α := iu.inv ≫ α ≫ (χ qₓ).hom)
    (ε := (χ (qₓ + 2)).inv ≫ ε ≫ iu.hom) ?_ ?_ ?_
  · exact inv_comp_comp_hom_ne_zero iu (χ qₓ) hα
  · exact inv_comp_comp_hom_ne_zero (χ (qₓ + 2)) iu hε
  · refine Eq.trans ?_ (show iu.inv ≫ (α ≫ stageDot hₓ qₓ x hx.after
      (boundaryEquiv n m (.inr i)) ▷ towerArrow K m [(hₚ, qₚ, p)] hp.after ≫ ε) ≫ iu.hom = 0 by
        rw [H0, Limits.zero_comp, Limits.comp_zero])
    refine Eq.trans (congrArg (fun v => (iu.inv ≫ α ≫ (χ qₓ).hom) ≫ v ≫
      ((χ (qₓ + 2)).inv ≫ ε ≫ iu.hom)) e₁.symm) ?_
    simp only [Category.assoc]
    rw [← reassoc_of% e₂, Iso.hom_inv_id_assoc]

/-- **The dot at the seam on the upper stage** between a birth and a death is not zero. -/
theorem birth_upperStageDot_death_ne_zero
    {α : towerArrow K n [(H, Q, u)] hu.after ⟶
      towerArrow K n [(hₓ, qₓ, x)] hx.after ≫ towerArrow K m [(hₚ, qₚ, p)] hp.after}
    {ε : towerArrow K n [(hₓ, qₓ, x)] hx.after ≫ towerArrow K m [(hₚ, qₚ + 2, p)] hp.after ⟶
      towerArrow K n [(H, Q, u)] hu.after} (hα : α ≠ 0) (hε : ε ≠ 0) :
    α ≫ towerArrow K n [(hₓ, qₓ, x)] hx.after ◁
      stageDot hₚ qₚ p hp.after (boundaryEquiv m c (.inl i)) ≫ ε ≠ 0 := by
  obtain ⟨hE, hB, hpair, hY, hX⟩ := seamCircle_data hx hp hu hD hu' S hS qₚ qₓ
  subst hH
  let Y := planarObj K hx qₓ
  let iu := planarStageIso (k := K) hu (hₚ + hₓ) Q
  let χ := fun q : ℤ => whiskerRightIso (planarStageIso (k := K) hx hₓ qₓ)
      (towerArrow K m [(hₚ, q, p)] hp.after) ≪≫
    whiskerLeftIso (komArrow (summandKom hₓ Y)) (planarStageIso (k := K) hp hₚ q)
  let g := oneSummandHom (c := ComplexShape.up ℤ) hₚ
    (smoothingDot (k := K) (planarSmoothing K hp) (boundaryEquiv m c (.inl i)) qₚ)
  let g₀ : komArrow (summandKom hₚ (planarObj K hp qₚ)) ⟶
      komArrow (summandKom hₚ (planarObj K hp (qₚ + 2))) := toHtpy.map g
  have e₁ : komArrow (summandKom hₓ Y) ◁ g₀ =
      toHtpy.map (stackHom (X := summandKom hₚ (planarObj K hp qₚ))
        (X' := summandKom hₚ (planarObj K hp (qₚ + 2))) (Y := summandKom hₓ Y)
        (Y' := summandKom hₓ Y) g (oneSummandHom hₓ (𝟙 Y))) := by
    rw [oneSummandHom_id]
    exact (congrArg (stackClass _ ·) (classId_eq _)).trans (stackClass_map _ _)
  have e₂ : towerArrow K n [(hₓ, qₓ, x)] hx.after ◁
        stageDot hₚ qₚ p hp.after (boundaryEquiv m c (.inl i)) ≫ (χ (qₚ + 2)).hom =
      (χ qₚ).hom ≫ komArrow (summandKom hₓ Y) ◁ g₀ := by
    simp only [χ, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
    rw [whisker_exchange_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
      stageDot_planarStageIso hp]
  intro H0
  refine birth_upperSeamDot_death_ne_zero (O₀ := planarSmoothing K hu) (s := Q) hB hpair hQ
    {j | (j : ℕ) ∈ S} hY hX hi hₚ hₓ (α := iu.inv ≫ α ≫ (χ qₚ).hom)
    (ε := (χ (qₚ + 2)).inv ≫ ε ≫ iu.hom) ?_ ?_ ?_
  · exact inv_comp_comp_hom_ne_zero iu (χ qₚ) hα
  · exact inv_comp_comp_hom_ne_zero (χ (qₚ + 2)) iu hε
  · refine Eq.trans ?_ (show iu.inv ≫ (α ≫ towerArrow K n [(hₓ, qₓ, x)] hx.after ◁
      stageDot hₚ qₚ p hp.after (boundaryEquiv m c (.inl i)) ≫ ε) ≫ iu.hom = 0 by
        rw [H0, Limits.zero_comp, Limits.comp_zero])
    refine Eq.trans (congrArg (fun v => (iu.inv ≫ α ≫ (χ qₚ).hom) ≫ v ≫
      ((χ (qₚ + 2)).inv ≫ ε ≫ iu.hom)) e₁.symm) ?_
    simp only [Category.assoc]
    rw [← reassoc_of% e₂, Iso.hom_inv_id_assoc]

end FoamCat

end
